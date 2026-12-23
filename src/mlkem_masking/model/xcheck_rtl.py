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
"""Cross-check RTL register traces against the structural models in gadgets.py.

The testbenches write one record per rising edge k (+DUMP=<file>):
inputs consumed at edge k and register values held before edge k (that is,
after edge k-1). For every transaction in the trace this script rebuilds the
gadget model from the traced inputs and randomness (taken from the cycle in
which the RTL consumes each random bit) and compares every model register
with the RTL register of the same name at the corresponding cycle.

A model register without an RTL mapping is an error, so the comparison covers
all registers the probing analysis reasons about.

Usage: xcheck_rtl.py <cbd|interval|eq_acc|key_select> <dump.txt[.gz]> [control]
Negative controls (one at a time; each must turn PASS into FAIL):
  --mutate             flip one bit of a traced output register (actual side)
  --mutate-internal    flip one bit of a traced internal share register
  --mutate-expected    flip one model value inside the comparator (expected side)
  --inject-x           replace one compared traced value by X
  --max-records N      keep only the first N records (missing work)
"""
import argparse
import gzip
import re
import sys

import numpy as np

import maskmodel as mm
import gadgets as g

Q = 3329
QW = 12


class Unknown(Exception):
    pass


def _val(s):
    if any(ch in s for ch in "xXzZ"):
        return None
    return int(s, 16)


def parse_dump(path):
    op = gzip.open if path.endswith(".gz") else open
    header, recs = {}, []
    with op(path, "rt") as f:
        for line in f:
            p = line.split()
            if not p:
                continue
            if p[0] == "H":
                header = dict(kv.split("=", 1) for kv in p[1:])
            elif p[0] == "D":
                d = {"cyc": int(p[1])}
                for kv in p[2:]:
                    k, v = kv.split("=", 1)
                    d[k] = [_val(x) for x in v.split(",")] if "," in v else _val(v)
                recs.append(d)
    for i, r in enumerate(recs):
        if r["cyc"] != recs[0]["cyc"] + i:
            raise SystemExit("trace not contiguous at record %d" % i)
    return header, recs


def bit(v, i):
    if v is None:
        raise Unknown()
    return (v >> i) & 1


class Cmp(object):
    def __init__(self, mutate_expected_at=None):
        self.n = 0
        self.bad = []
        self.unknown = 0
        self.txn = 0
        self.calls = 0
        self.mutate_expected_at = mutate_expected_at

    def eq(self, name, model, rtl):
        model = np.array(model).astype(np.int64)
        rtl = np.asarray(rtl).astype(np.int64)
        self.calls += 1
        if self.calls == self.mutate_expected_at:
            model[0] ^= 1
            print("control: flipped expected (model) value of %s sample 0" % name)
        self.n += model.size
        idx = np.nonzero(model != rtl)[0]
        for i in idx[:3]:
            self.bad.append("%s[sample %d]: model %d rtl %d" % (name, i, model[i], rtl[i]))
        if idx.size > 3:
            self.bad.append("%s: %d more mismatches" % (name, idx.size - 3))


def reg_names(C):
    return [nm for nm, _ in C.probes if not nm.startswith(("out:", "trans:"))]


# ---------------------------------------------------------------------------
def xcheck_cbd(header, recs, cmp):
    eta = int(header["eta"])
    nb = 2 * eta
    groups = {False: [], True: []}
    for L, r in enumerate(recs):
        if r["valid"] == 1 and L + 3 < len(recs):
            groups[bool(r["mode"])].append(L)
    for mode, Ls in groups.items():
        if not Ls:
            continue
        C = mm.Circuit(len(Ls))
        b, rr = [], []
        for k in range(nb):
            b.append((C.inp("b_s0_i[%d]" % k, np.array([bit(recs[L]["b_s0"], k) for L in Ls]), 2),
                      C.inp("b_s1_i[%d]" % k, np.array([bit(recs[L]["b_s1"], k) for L in Ls]), 2)))
            rr.append(C.inp("rnd_i[%d]" % k,
                            np.array([(recs[L]["rnd"] >> (k * QW)) & ((1 << QW) - 1) for L in Ls]), Q))
        g.cbd_lane(C, "", b, rr, Q, eta=eta, mode_msg=mode)
        for nm in reg_names(C):
            m = re.match(r"g_b2a\[(\d+)\]\.(r0_q|r_q|x_s1_q|a_s0_q|a_s1_q)$", nm)
            if m:
                off = 1 if m.group(2) in ("r0_q", "r_q", "x_s1_q") else 2
                key = "g_b2a[%s].%s" % (m.group(1), m.group(2))
            elif nm in ("coef_s0_q", "coef_s1_q"):
                off, key = 3, nm
            else:
                raise SystemExit("unmapped model register " + nm)
            rtl = [recs[L + off][key] for L in Ls]
            if any(v is None for v in rtl):
                raise Unknown()
            cmp.eq(nm, C.atoms[nm], rtl)
        cmp.txn += len(Ls)


# ---------------------------------------------------------------------------
def xcheck_interval(header, recs, cmp):
    lat = QW + 4
    groups = {}
    for L, r in enumerate(recs):
        if r["valid"] == 1 and L + lat < len(recs):
            groups.setdefault((r["lo"], r["len"], r["neg1"]), []).append(L)
    rw = g.interval_rnd_width(QW)
    # cycle offset (relative to L) at which each rnd_i bit is consumed
    roff = [0] * rw
    for i in range(QW):
        roff[2 * QW + i] = 1 + i                          # z_add[i]   -> FA i
    for i in range(1, QW):
        roff[3 * QW + i - 1] = 2 + i                      # z_cmp1[i-1] -> AND i
        roff[4 * QW - 1 + i - 1] = 2 + i                  # z_cmp2[i-1]
    roff[5 * QW - 2] = QW + 2                             # z_mux
    pats = [
        (r"x_s([01])_q\[(\d+)\]\[(\d+)\]$", lambda m: (int(m.group(2)) + 1, "x_s%s_q" % m.group(1), int(m.group(2)), int(m.group(3)))),
        (r"y_s([01])_q\[(\d+)\]\[(\d+)\]$", lambda m: (int(m.group(2)) + 1, "y_s%s_q" % m.group(1), int(m.group(2)), int(m.group(3)))),
        (r"g_fa\[(\d+)\]\.u_fa\.u_abr_masked_AND\.resharing\[(\d)\]$", lambda m: (int(m.group(1)) + 2, "fa_res", int(m.group(1)), int(m.group(2)))),
        (r"g_fa\[(\d+)\]\.u_fa\.buffered_x\[(\d)\]$", lambda m: (int(m.group(1)) + 2, "fa_bx", int(m.group(1)), int(m.group(2)))),
        (r"g_fa\[(\d+)\]\.u_fa\.buffered_sum\[(\d)\]$", lambda m: (int(m.group(1)) + 2, "fa_bs", int(m.group(1)), int(m.group(2)))),
        (r"cmp([12])_ge1_q\[(\d)\]$", lambda m: (3, "ge%s_q" % m.group(1), None, int(m.group(2)))),
        (r"g_cmp([12])\[(\d+)\]\.u_and\.resharing\[(\d)\]$", lambda m: (int(m.group(2)) + 3, "cmp%s_res" % m.group(1), int(m.group(2)), int(m.group(3)))),
        (r"c_q\[(\d)\]$", lambda m: (QW + 2, "c_q", None, int(m.group(1)))),
        (r"g1_q\[(\d)\]$", lambda m: (QW + 3, "g1_q", None, int(m.group(1)))),
        (r"u_mux_and\.resharing\[(\d)\]$", lambda m: (QW + 3, "mux_res", None, int(m.group(1)))),
        (r"match_s([01])_q$", lambda m: (QW + 4, "match_s%s_q" % m.group(1), None, 0)),
    ]
    for (lo, ln, neg1), Ls in sorted(groups.items()):
        C = mm.Circuit(len(Ls))
        s0 = C.inp("a_s0_i", np.array([recs[L]["a_s0"] for L in Ls]), Q)
        s1 = C.inp("a_s1_i", np.array([recs[L]["a_s1"] for L in Ls]), Q)
        rb = [C.inp("rnd_i[%d]" % j, np.array([bit(recs[L + roff[j]]["rnd"], j) for L in Ls]), 2)
              for j in range(rw)]
        rnd = g.split_interval_rnd(C, rb, QW)
        g.interval_lane(C, Q, QW, s0, s1, lo, ln, neg1, rnd)
        for nm in reg_names(C):
            for pat, fn in pats:
                m = re.match(pat, nm)
                if m:
                    off, key, el, b = fn(m)
                    break
            else:
                raise SystemExit("unmapped model register " + nm)
            rtl = []
            for L in Ls:
                v = recs[L + off][key]
                if el is not None:
                    v = v[el]
                rtl.append(bit(v, b))
            cmp.eq("%s (lo=%d len=%d neg1=%d)" % (nm, lo, ln, neg1), C.atoms[nm], rtl)
        cmp.txn += len(Ls)


# ---------------------------------------------------------------------------
def xcheck_eq_acc(header, recs, cmp):
    lanes = int(header["lanes"])
    lv = int(header["lv"])
    starts = [i for i, r in enumerate(recs) if r["start"] == 1]
    for S in starts:
        fin = None
        for c in range(0, len(recs) - S - 1):
            r = recs[S + 1 + c]
            if r["start"] == 1:
                break
            if r["finish"] == 1:
                fin = c
                break
        if fin is None:
            continue
        ncyc = fin + lv + 2
        if S + 1 + ncyc >= len(recs):
            continue
        R = [recs[S + 1 + c] for c in range(ncyc)]
        C = mm.Circuit(1)

        def b1(name, v):
            return C.inp(name, np.array([v]), 2)
        match = [[(b1("m_s0[%d]@%d" % (l, c), bit(R[c]["match_s0"], l)),
                   b1("m_s1[%d]@%d" % (l, c), bit(R[c]["match_s1"], l))) for c in range(ncyc)]
                 for l in range(lanes)]
        z_acc = [[b1("z_acc[%d]@%d" % (l, c), bit(R[c]["z_acc"], l)) for c in range(ncyc)]
                 for l in range(lanes)]
        z_tree = [[b1("z_tree[%d]@%d" % (t, c), bit(R[c]["z_tree"], t)) for t in range(2 * lanes - 1)]
                  for c in range(ncyc)]
        valid = [R[c]["valid"] for c in range(ncyc)]
        count_ok = sum(valid[:fin]) == R[0]["exp_count"]
        g.eq_acc(C, match, z_acc, z_tree, valid, fin, count_ok=count_ok)
        dom_bit = {"t_a0b0_q": 3, "t_a1b1_q": 2, "t0_q": 1, "t1_q": 0}
        tree_el = {"t_a0b0_q": 0, "t_a1b1_q": 1, "t0_q": 2, "t1_q": 3}
        for nm in reg_names(C):
            m = re.match(r"(.*)@(\d+)$", nm)
            if not m:
                raise SystemExit("unmapped model register " + nm)
            base, c = m.group(1), int(m.group(2))
            rec = recs[S + 2 + c]
            mm_ = re.match(r"g_lane\[(\d+)\]\.acc_s([01])_q\[(\d)\]$", base)
            if mm_:
                v = bit(rec["lane%s" % mm_.group(1)][int(mm_.group(2))], int(mm_.group(3)))
            elif re.match(r"g_lane\[(\d+)\]\.u_acc\.(\w+)$", base):
                mm_ = re.match(r"g_lane\[(\d+)\]\.u_acc\.(\w+)$", base)
                v = bit(rec["lane%s" % mm_.group(1)][2], dom_bit[mm_.group(2)])
            elif re.match(r"g_lvl\[(\d+)\]\.u_tree\[(\d+)\]\.(\w+)$", base):
                mm_ = re.match(r"g_lvl\[(\d+)\]\.u_tree\[(\d+)\]\.(\w+)$", base)
                v = bit(rec["lvl%s" % mm_.group(1)][tree_el[mm_.group(3)]], int(mm_.group(2)))
            elif base in ("eq_s0_q", "eq_s1_q"):
                v = bit(rec[base], 0)
            else:
                raise SystemExit("unmapped model register " + nm)
            cmp.eq("start@%d %s" % (S, nm), C.atoms[nm], [v])
        cmp.txn += 1


# ---------------------------------------------------------------------------
def xcheck_key_select(header, recs, cmp):
    dw = int(header["dw"])
    Ls = [L for L, r in enumerate(recs) if r["valid"] == 1 and L + 2 < len(recs)]
    if not Ls:
        return
    n = len(Ls) * dw
    C = mm.Circuit(n)

    def vec(key, off=0):
        out = np.zeros(n, dtype=np.int64)
        for t, L in enumerate(Ls):
            v = recs[L + off][key]
            if v is None:
                raise Unknown()
            for b in range(dw):
                out[t * dw + b] = (v >> b) & 1
        return out

    def rep(key):
        out = np.zeros(n, dtype=np.int64)
        for t, L in enumerate(Ls):
            out[t * dw:(t + 1) * dw] = bit(recs[L][key], 0)
        return out
    sel = (C.inp("sel_s0", rep("sel_s0"), 2), C.inp("sel_s1", rep("sel_s1"), 2))
    kp = [(C.inp("kp_s0", vec("kp_s0"), 2), C.inp("kp_s1", vec("kp_s1"), 2))]
    kr = [(C.inp("kr_s0", vec("kr_s0"), 2), C.inp("kr_s1", vec("kr_s1"), 2))]
    z = [C.inp("z", vec("z"), 2)]
    g.key_select(C, sel, kp, kr, z)
    for nm in reg_names(C):
        m = re.match(r"u_dom@0\.(t_a0b0_q|t_a1b1_q|t0_q|t1_q)$", nm)
        if m:
            off, key = 1, m.group(1)
        elif nm in ("kr_s0_q@0", "kr_s1_q@0"):
            off, key = 1, nm[:-2]
        elif nm in ("k_s0_q@0", "k_s1_q@0"):
            off, key = 2, nm[:-2]
        else:
            raise SystemExit("unmapped model register " + nm)
        cmp.eq(nm, C.atoms[nm], vec(key, off))
    cmp.txn += len(Ls)


# ---------------------------------------------------------------------------
def mutate(header, recs, kind):
    """Flip one bit of one compared register in the middle of the trace."""
    key = {"cbd": "coef_s0_q", "interval": "c_q", "eq_acc": "eq_s0_q",
           "key_select": "k_s1_q"}[kind]
    i = len(recs) // 3
    if kind == "eq_acc":
        # output register in the record after it loads: finish edge F -> F + LV + 2
        lv = int(header["lv"])
        while recs[i]["finish"] != 1:
            i += 1
        i += lv + 2
    elif kind == "interval":
        while recs[i - (QW + 2)]["valid"] != 1:
            i += 1
    elif kind == "cbd":
        while not (recs[i - 3]["valid"] == 1 and recs[i - 3]["mode"] == 0):
            i += 1
    else:
        while recs[i - 2]["valid"] != 1:
            i += 1
    recs[i][key] ^= 1
    print("control: flipped %s bit 0 in record %d" % (key, i))


def mutate_internal(header, recs, kind, as_x=False):
    """Corrupt one internal share register of a fully traced transaction."""
    i = len(recs) // 3
    if kind == "cbd":
        while not (recs[i - 2]["valid"] == 1 and i - 2 + 3 < len(recs)):
            i += 1
        key, el, b = "g_b2a[1].a_s1_q", None, 0
    elif kind == "interval":
        # x_s0_q[2] holds transaction L after edge L+2 -> record L+3. Only
        # bits >= 2 of skew stage 2 are consumed (bits 0/1 were used by full
        # adders 0/1 earlier and are don't-cares), so flip bit 2.
        while not (recs[i - 3]["valid"] == 1 and i - 3 + QW + 4 < len(recs)):
            i += 1
        key, el, b = "x_s0_q", 2, 2
    elif kind == "key_select":
        while not (recs[i - 1]["valid"] == 1 and i - 1 + 2 < len(recs)):
            i += 1
        key, el, b = "t0_q", None, 0
    else:
        # accumulator share of lane 1, model cycle c=1 of a complete trial
        lv = int(header["lv"])
        S = i
        while True:
            while recs[S]["start"] != 1:
                S += 1
            F = S + 1
            while recs[F]["finish"] != 1 and recs[F]["start"] != 1:
                F += 1
            if recs[F]["finish"] == 1 and F - S >= 3 and F + lv + 2 < len(recs):
                break
            S = F
        i, key, el, b = S + 3, "lane1", 0, 0
    if el is None:
        recs[i][key] = None if as_x else recs[i][key] ^ (1 << b)
    else:
        recs[i][key][el] = None if as_x else recs[i][key][el] ^ (1 << b)
    print("control: %s %s%s in record %d" % ("set X on" if as_x else "flipped bit %d of" % b, key,
                                             "" if el is None else "[%d]" % el, i))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("kind", choices=["cbd", "interval", "eq_acc", "key_select"])
    ap.add_argument("dump")
    ctl = ap.add_mutually_exclusive_group()
    ctl.add_argument("--mutate", action="store_true")
    ctl.add_argument("--mutate-internal", action="store_true")
    ctl.add_argument("--mutate-expected", action="store_true")
    ctl.add_argument("--inject-x", action="store_true")
    ctl.add_argument("--max-records", type=int)
    ap.add_argument("--min-txn", type=int, default=50)
    a = ap.parse_args()
    header, recs = parse_dump(a.dump)
    if header.get("tb") != a.kind:
        raise SystemExit("trace is for %s, not %s" % (header.get("tb"), a.kind))
    if a.mutate:
        mutate(header, recs, a.kind)
    if a.mutate_internal or a.inject_x:
        mutate_internal(header, recs, a.kind, as_x=a.inject_x)
    if a.max_records is not None:
        recs = recs[:a.max_records]
        print("control: truncated trace to %d records" % len(recs))
    cmp = Cmp(mutate_expected_at=7 if a.mutate_expected else None)
    try:
        {"cbd": xcheck_cbd, "interval": xcheck_interval, "eq_acc": xcheck_eq_acc,
         "key_select": xcheck_key_select}[a.kind](header, recs, cmp)
    except Unknown:
        print("XCHECK %s FAIL: unknown (X/Z) value in a compared register or input" % a.kind)
        return 1
    print("records=%d transactions=%d compared_values=%d mismatches=%d" %
          (len(recs), cmp.txn, cmp.n, len(cmp.bad)))
    for b in cmp.bad[:20]:
        print("  MISMATCH " + b)
    reasons = []
    if cmp.bad:
        reasons.append("%d mismatching registers" % len(cmp.bad))
    if cmp.txn < a.min_txn:
        reasons.append("only %d transactions compared (minimum %d)" % (cmp.txn, a.min_txn))
    if cmp.n == 0:
        reasons.append("nothing compared")
    ok = not reasons
    print("XCHECK %s %s" % (a.kind, "PASS" if ok else "FAIL: " + "; ".join(reasons)))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
