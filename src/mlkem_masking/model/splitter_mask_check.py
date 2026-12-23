#!/usr/bin/env python3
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
"""Distribution checks for the abr_splitter ML-KEM arithmetic mask.

In ML-KEM mode abr_splitter maps each 24-bit random slot R to the mask
r = (R * q) >> 24 in [0, q) and outputs share0 = r, share1 = (d - r) mod q.

Always checked: for K = 20 and 24, the exact statistical distance of
(R * q) >> K from uniform on [0, q), enumerated over all K-bit R, equals the
closed form b * (q - b) / (q * 2^K) with b = 2^K mod q, and max r < q.
Optional checks on tb_abr_splitter outputs:
  --hist FILE       share0 histogram over all 2^24 slot values (+EXH +HIST=);
                    must equal ceil((r+1)2^24/q) - ceil(r*2^24/q) exactly.
                    --mutate-expected corrupts one expected count (control).
  --rtl-trace FILE  trace "t lane R d share1" (+DUMP=): every row must satisfy
                    share1 == (d - r(R)) mod q, the trace must hold at least
                    --min-rows rows, and r(R) and share1 must each pass a
                    chi-square uniformity test on [0, q).
"""
import argparse
import math
import sys

import numpy as np

MLKEM_Q = 3329
SLOT_W = 24


def mulhigh_sd(q, k):
    b = (1 << k) % q
    return b * (q - b) / (q * float(1 << k))


def mulhigh_exact_sd(q, k):
    R = np.arange(1 << k, dtype=np.int64)
    r = (R * q) >> k
    h = np.bincount(r, minlength=q).astype(np.float64)
    return 0.5 * np.abs(h / h.sum() - 1.0 / q).sum(), int(r.max())


def chi2_uniform(values, q):
    n = len(values)
    if not n:
        return float("inf")
    h = np.bincount(np.asarray(values, dtype=np.int64), minlength=q).astype(np.float64)
    if len(h) != q:
        return float("inf")
    return float(((h - n / q) ** 2 / (n / q)).sum())


def check_rtl_trace(path, q):
    rows = [l.split() for l in open(path) if l.strip() and not l.startswith("#")]
    if any(len(r) != 5 for r in rows):
        raise ValueError("malformed trace line")
    n_bad = 0
    masks, s1s = [], []
    for t, lane, R, d, s1 in rows:
        R, d, s1 = int(R), int(d), int(s1)
        r = (R * q) >> SLOT_W
        if not (0 <= R < (1 << SLOT_W)) or (d - r) % q != s1:
            n_bad += 1
        masks.append(r)
        s1s.append(s1 if 0 <= s1 < q else q)
    return dict(rows=len(rows), share_formula_errors=n_bad,
                chi2_mask=chi2_uniform(masks, q), chi2_share1=chi2_uniform(s1s, q),
                chi2_limit=(q - 1) + 5.0 * math.sqrt(2.0 * (q - 1)))


def check_hist(path, q, k, mutate_expected=False):
    rows = [l.split() for l in open(path) if l.strip() and not l.startswith("#")]
    obs = {}
    for r, c in rows:
        if int(r) in obs:
            raise ValueError("duplicate bin")
        obs[int(r)] = int(c)
    exp = [-(-((r + 1) << k) // q) - (-(-(r << k) // q)) for r in range(q)]
    if mutate_expected:
        exp[q // 2] += 1
    bad = [r for r in range(q) if obs.get(r) != exp[r]]
    return dict(bins=len(obs), total=sum(obs.values()), expected_total=sum(exp),
                mismatching_bins=len(bad), first_bad=bad[:4],
                min_count=min(obs.values()) if obs else None,
                max_count=max(obs.values()) if obs else None)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rtl-trace")
    ap.add_argument("--min-rows", type=int, default=100)
    ap.add_argument("--hist")
    ap.add_argument("--mutate-expected", action="store_true")
    args = ap.parse_args()
    fail = 0
    for k in (20, 24):
        sd, rmax = mulhigh_exact_sd(MLKEM_Q, k)
        print("[mask] (R*q)>>%d: exact SD = %.3g (closed form %.3g), max r = %d"
              % (k, sd, mulhigh_sd(MLKEM_Q, k), rmax))
        if rmax >= MLKEM_Q or abs(sd - mulhigh_sd(MLKEM_Q, k)) > 1e-9:
            fail = 1
    if args.rtl_trace:
        r = check_rtl_trace(args.rtl_trace, MLKEM_Q)
        print("[rtl] %s" % r)
        if (r["rows"] < args.min_rows or r["share_formula_errors"]
                or r["chi2_mask"] > r["chi2_limit"] or r["chi2_share1"] > r["chi2_limit"]):
            fail = 1
    if args.hist:
        h = check_hist(args.hist, MLKEM_Q, SLOT_W, args.mutate_expected)
        print("[hist] %s" % h)
        if (h["bins"] != MLKEM_Q or h["total"] != (1 << SLOT_W) or h["mismatching_bins"]
                or (h["expected_total"] != (1 << SLOT_W) and not args.mutate_expected)):
            fail = 1
    print("RESULT %s" % ("FAIL" if fail else "PASS"))
    return fail


if __name__ == "__main__":
    sys.exit(main())
