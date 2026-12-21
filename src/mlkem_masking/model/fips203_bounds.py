# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
# http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
#
# Public-bound derivation for masked interval checks, verified exhaustively
# against the FIPS 203 Compress_d definition, plus mask-randomness quality.
#
#   Compress_d(x) = round((2^d / q) * x) mod 2^d          (FIPS 203, 4.7)
#
# For a public code c, {x in Z_q : Compress_d(x) = c} is the cyclic interval
# [lo, lo + len) mod q with
#   lo  = ceil(((2c - 1) mod 2^(d+1)) * q / 2^(d+1))
#   hi  = ceil((2c + 1) * q / 2^(d+1))
#   len = (hi - lo) mod q    (c == 0 wraps through q-1 -> 0)
#   lo is reduced into [0, q): for c == 0 and d = 11 the ceiling equals q.
# q is odd, so (2c +/- 1) q / 2^(d+1) is never an integer: no rounding ties.

from __future__ import print_function
import sys
from fractions import Fraction

Q = 3329


def compress(x, d, q=Q):
    # floor(2^d x / q + 1/2) = floor((2^(d+1) x + q) / (2q))
    return (((x << (d + 1)) + q) // (2 * q)) % (1 << d)


def decompress(y, d, q=Q):
    return ((y * q) + (1 << (d - 1))) >> d


def bounds(c, d, q=Q):
    """Integer-only form used by abr_mlkem_interval_bounds.sv."""
    den = 1 << (d + 1)
    n_lo = (den - 1) if c == 0 else (2 * c - 1)
    n_hi = 2 * c + 1
    lo = (n_lo * q + den - 1) >> (d + 1)
    hi = (n_hi * q + den - 1) >> (d + 1)
    # c == 0 with large d can give lo == q (e.g. d=11): reduce into [0, q).
    if lo >= q:
        lo -= q
    ln = (hi - lo) % q
    return lo, ln


def verify_bounds(ds=range(1, 12), q=Q):
    bad = 0
    lens = {}
    for d in ds:
        pre = {}
        for x in range(q):
            pre.setdefault(compress(x, d, q), set()).add(x)
        for c in range(1 << d):
            lo, ln = bounds(c, d, q)
            iv = set((lo + k) % q for k in range(ln))
            if not (0 <= lo < q and 1 <= ln <= q - 1) or iv != pre.get(c, set()):
                bad += 1
            lens.setdefault(d, set()).add(ln)
    return bad, lens


def mulhigh_sd(k, q=Q):
    """r = (R * q) >> k for a k-bit uniform R.  Exact statistical distance."""
    n = 1 << k
    a, b = divmod(n, q)
    return Fraction(b * (q - b), q * n)


def mulhigh_sd_bruteforce(k, q=Q):
    n = 1 << k
    cnt = [0] * q
    for r in range(n):
        cnt[(r * q) >> k] += 1
    return Fraction(1, 2) * sum(abs(Fraction(c, n) - Fraction(1, q)) for c in cnt)


def main():
    ok = True
    bad, lens = verify_bounds()
    print("bounds: d=1..11, all codes, all x: mismatches=%d" % bad)
    for d in (1, 5, 11):
        print("  d=%2d interval lengths: %s" % (d, sorted(lens[d])))
    ok &= bad == 0
    # Decapsulation constants
    print("  message decode  d=1  c=1 -> lo,len =", bounds(1, 1))
    print("  ciphertext v'   d=5  c=0 -> lo,len =", bounds(0, 5))
    print("  ciphertext u'   d=11 c=0 -> lo,len =", bounds(0, 11))
    ok &= bounds(1, 1) == (833, 1664) and bounds(0, 5) == (3277, 105)
    ok &= bounds(0, 11) == (0, 1)
    # Small moduli used by the exhaustive gadget checks
    for q in (5, 7, 13):
        b, _ = verify_bounds(ds=range(1, 3), q=q)
        print("bounds: q=%d d=1..2 mismatches=%d" % (q, b))
        ok &= b == 0
    for k in (16, 20):
        assert mulhigh_sd(k) == mulhigh_sd_bruteforce(k)
    for k in (16, 20, 24, 32):
        v = float(mulhigh_sd(k))
        import math
        print("mul-high k=%2d SD = %.3e (2^%.1f); bound q/2^(k+2) = %.3e"
              % (k, v, math.log(v, 2), Q / float(1 << (k + 2))))
    print("RESULT:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
