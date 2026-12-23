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
"""Bit-serial Trivium reference (De Canniere & Preneel, eSTREAM spec).

Written from the specification, independently of abr_mlkem_mask_prng.sv:
  state s1..s288; key K1..K80 -> s1..s80, IV -> s94..s173, s286..s288 = 1;
  per step: t1 = s66+s93, t2 = s162+s177, t3 = s243+s288, z = t1+t2+t3,
  t1 += s91*s92 + s171, t2 += s175*s176 + s264, t3 += s286*s287 + s69,
  shift (s1..s93) <- (t3, s1..s92), (s94..s177) <- (t1, s94..s176),
  (s178..s288) <- (t2, s178..s287); 1152 warm-up steps without output.
RTL/port convention: an 80-bit key/IV integer holds K_{i+1} in bit i (spec order);
a U-bit RTL output word holds z_{base+j} in bit j.
eSTREAM test-vector convention (reference implementation): key/IV bytes are
reversed and read MSB first, K_{8i+j+1} = bit (7-j) of key byte (9-i); keystream
bit z_{8m+j} is bit j of output byte m (see estream_to_int).

Modes:
  --vectors FILE                 check every vector of an ECRYPT-format file
  --rtl-dump FILE --unroll U     check an RTL dump of tb_abr_mlkem_mask_prng
          [--mutate-expected]    (validation control: flip one expected bit)
"""
import argparse
import re
import sys

WARMUP = 1152


class Trivium:
    def __init__(self, key_int, iv_int):
        s = [0] * 289  # 1-indexed
        for i in range(80):
            s[1 + i] = (key_int >> i) & 1
            s[94 + i] = (iv_int >> i) & 1
        s[286] = s[287] = s[288] = 1
        self.s = s

    def step(self):
        s = self.s
        t1 = s[66] ^ s[93]
        t2 = s[162] ^ s[177]
        t3 = s[243] ^ s[288]
        z = t1 ^ t2 ^ t3
        t1 ^= (s[91] & s[92]) ^ s[171]
        t2 ^= (s[175] & s[176]) ^ s[264]
        t3 ^= (s[286] & s[287]) ^ s[69]
        self.s = ([0, t3] + s[1:93] + [t1] + s[94:177] + [t2] + s[178:288])
        assert len(self.s) == 289
        return z

    def bits(self, n):
        return [self.step() for _ in range(n)]


def keystream(key_int, iv_int, nbits, skip=WARMUP):
    t = Trivium(key_int, iv_int)
    t.bits(skip)
    return t.bits(nbits)


def estream_to_int(b):
    v = 0
    for i, x in enumerate(b[::-1]):
        for j in range(8):
            v |= ((x >> (7 - j)) & 1) << (8 * i + j)
    return v


def bits_to_bytes(b):
    out = bytearray(len(b) // 8)
    for i, v in enumerate(b[: 8 * len(out)]):
        out[i // 8] |= v << (i % 8)
    return bytes(out)


def check_vectors(path):
    txt = open(path).read()
    blocks = re.split(r"\n\s*Set \d+, vector#\s*\d+:", txt)[1:]
    n_vec = n_rng = bad = 0
    for blk in blocks:
        key = re.search(r"key\s*=\s*([0-9A-F]+)", blk).group(1)
        iv = re.search(r"IV\s*=\s*([0-9A-F]+)", blk).group(1)
        rngs = []
        for m in re.finditer(r"stream\[(\d+)\.\.(\d+)\]\s*=\s*((?:[0-9A-F]+\s*)+)", blk):
            lo, hi = int(m.group(1)), int(m.group(2))
            hexs = "".join(m.group(3).split())
            rngs.append((lo, hi, bytes.fromhex(hexs)))
        if not rngs:
            continue
        top = max(hi for _, hi, _ in rngs) + 1
        ks = bits_to_bytes(keystream(estream_to_int(bytes.fromhex(key)),
                                     estream_to_int(bytes.fromhex(iv)), 8 * top))
        n_vec += 1
        for lo, hi, exp in rngs:
            n_rng += 1
            if ks[lo:hi + 1] != exp:
                bad += 1
                if bad < 5:
                    print("MISMATCH key=%s iv=%s stream[%d..%d]" % (key, iv, lo, hi))
    print("vectors=%d ranges=%d mismatches=%d" % (n_vec, n_rng, bad))
    return n_vec > 0 and bad == 0


def check_rtl_dump(path, unroll, mutate_expected=False):
    """Dump format: '# key=<hex> iv=<hex> unroll=<U> warm_cycles=<W> cycles=<N>'
    followed by one '<cycle> <hex word>' line per accepted output cycle."""
    try:
        lines = open(path).read().splitlines()
        hdr = dict(kv.split("=") for kv in lines[0].lstrip("# ").split())
        key, iv = int(hdr["key"], 16), int(hdr["iv"], 16)
        U, W, N = int(hdr["unroll"]), int(hdr["warm_cycles"]), int(hdr["cycles"])
    except (OSError, IndexError, KeyError, ValueError) as e:
        print("ERROR malformed dump header: %r" % e)
        return False
    if unroll is not None and U != unroll:
        print("unroll mismatch hdr=%d arg=%d" % (U, unroll))
        return False
    rows = [l.split() for l in lines[1:] if l.strip() and not l.startswith("#")]
    errors = []
    if len(rows) != N:
        errors.append("count: expected %d words, dump has %d" % (N, len(rows)))
    skip = W * U  # the RTL keystream starts after W full warm-up cycles
    if skip < WARMUP:
        errors.append("warm-up %d steps < %d" % (skip, WARMUP))
    ks = keystream(key, iv, U * N, skip=skip)
    if mutate_expected:
        ks[U * (N // 2) + 3] ^= 1
    seen = set()
    for idx, row in enumerate(rows):
        if len(row) != 2 or not re.fullmatch(r"[0-9a-f]+", row[1]):
            errors.append("malformed line %d: %r" % (idx, row))
            continue
        c = int(row[0])
        if c in seen or c != idx:
            errors.append("cycle index %d at line %d (duplicate/out of order)" % (c, idx))
        seen.add(c)
        exp = 0
        for j in range(U):
            exp |= ks[c * U + j] << j if c * U + j < len(ks) else 0
        if int(row[1], 16) != exp:
            errors.append("word mismatch cycle %d" % c)
    for e in errors[:5]:
        print("ERROR " + e)
    print("rtl_dump words=%d/%d errors=%d skip_steps=%d" % (len(rows), N, len(errors), skip))
    return not errors and len(rows) == N


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--vectors")
    ap.add_argument("--rtl-dump")
    ap.add_argument("--unroll", type=int)
    ap.add_argument("--mutate-expected", action="store_true")
    a = ap.parse_args()
    ok = True
    if a.vectors:
        ok &= check_vectors(a.vectors)
    if a.rtl_dump:
        ok &= check_rtl_dump(a.rtl_dump, a.unroll, a.mutate_expected)
    print("RESULT %s" % ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
