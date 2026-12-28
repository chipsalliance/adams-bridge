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
# Structural models of the ML-KEM decapsulation masking gadgets.  Each model
# mirrors the register boundaries of the RTL in ../rtl so that glitch-extended
# probe cones match.  Register names follow RTL signal names.
#
# Share convention: (s0, s1).  Arithmetic sharing: a = s0 + s1 mod q.
# Boolean sharing: x = s0 ^ s1.

import numpy as np
from maskmodel import Sig, op, XOR, AND, XORC

Q = 3329


def modq(v, q):
    return np.mod(v, q)


# ---------------------------------------------------------------------------
# Reused v2.0.3 cells: abr_masked_AND (DOM-indep, inner terms registered) and
# abr_masked_full_adder (carry = x ^ (x^y)&(x^c)).
# ---------------------------------------------------------------------------
def masked_and_v2(C, pfx, x, y, rnd):
    res0 = C.reg(pfx + "resharing[0]", AND(x[0], y[0]), 2)
    res1 = C.reg(pfx + "resharing[1]", XOR(AND(x[0], y[1]), rnd), 2)
    res2 = C.reg(pfx + "resharing[2]", XOR(AND(x[1], y[0]), rnd), 2)
    res3 = C.reg(pfx + "resharing[3]", AND(x[1], y[1]), 2)
    return (XOR(res0, res1), XOR(res2, res3))


def full_adder_v2(C, pfx, x, y, c, rnd):
    opr1 = (XOR(x[0], y[0]), XOR(x[1], y[1]))
    opr2 = (XOR(x[0], c[0]), XOR(x[1], c[1]))
    s_comb = (XOR(opr1[0], c[0]), XOR(opr1[1], c[1]))
    and_out = masked_and_v2(C, pfx + "u_abr_masked_AND.", opr1, opr2, rnd)
    bx = (C.reg(pfx + "buffered_x[0]", x[0], 2), C.reg(pfx + "buffered_x[1]", x[1], 2))
    bs = (C.reg(pfx + "buffered_sum[0]", s_comb[0], 2),
          C.reg(pfx + "buffered_sum[1]", s_comb[1], 2))
    c_out = (XOR(bx[0], and_out[0]), XOR(bx[1], and_out[1]))
    return bs, c_out


# v3 abr_prim_dom_and_2share, Pipeline=1 (same cones as masked_and_v2).
def dom_and_v3(C, pfx, a, b, z, base=None):
    def nm(s):
        return pfx + s

    def bs(s):
        return (base + s) if base else None
    tab0 = C.reg(nm("t_a0b0_q"), AND(a[0], b[0]), 2, bs("t_a0b0_q"))
    tab1 = C.reg(nm("t_a1b1_q"), AND(a[1], b[1]), 2, bs("t_a1b1_q"))
    t0 = C.reg(nm("t0_q"), XOR(AND(a[0], b[1]), z), 2, bs("t0_q"))
    t1 = C.reg(nm("t1_q"), XOR(AND(a[1], b[0]), z), 2, bs("t1_q"))
    return (XOR(tab0, t0), XOR(tab1, t1))


# ---------------------------------------------------------------------------
# abr_mlkem_masked_b2a_bit
# ---------------------------------------------------------------------------
def b2a_bit(C, pfx, x, w, r, q, merged=False):
    """Boolean bit (x0, x1) -> arithmetic shares of w*x mod q.  w is public."""
    if merged:   # negative control: stages 1 and 2 collapsed into one cone
        R0 = op(lambda x0, rr: modq(x0 * w - rr, q), x[0], r)
        a0 = C.reg(pfx + "a_s0_q", op(lambda x1, v: np.where(x1 == 1, modq(w - v, q), v), x[1], R0), q)
        a1 = C.reg(pfx + "a_s1_q", op(lambda x1, rr: np.where(x1 == 1, modq(-rr, q), rr), x[1], r), q)
        return a0, a1
    R0 = C.reg(pfx + "r0_q", op(lambda x0, rr: modq(x0 * w - rr, q), x[0], r), q)
    rq = C.reg(pfx + "r_q", r, q)
    x1q = C.reg(pfx + "x_s1_q", x[1], 2)
    a0 = C.reg(pfx + "a_s0_q", op(lambda x1, v: np.where(x1 == 1, modq(w - v, q), v), x1q, R0), q)
    a1 = C.reg(pfx + "a_s1_q", op(lambda x1, rr: np.where(x1 == 1, modq(-rr, q), rr), x1q, rq), q)
    return a0, a1


def cbd_lane(C, pfx, b, r, q, eta=2, mode_msg=False):
    """b: list of 2*eta Boolean bit sharings; r: list of 2*eta mod-q randoms."""
    if mode_msg:
        weights = [(q + 1) // 2] * (2 * eta)
    else:
        weights = [1] * eta + [q - 1] * eta
    a = [b2a_bit(C, pfx + "g_b2a[%d]." % k, b[k], weights[k], r[k], q)
         for k in range(2 * eta)]
    s0 = op(lambda *v: modq(sum(v), q), *[ak[0] for ak in a])
    s1 = op(lambda *v: modq(sum(v), q), *[ak[1] for ak in a])
    c0 = C.reg(pfx + "coef_s0_q", s0, q)
    c1 = C.reg(pfx + "coef_s1_q", s1, q)
    return a, (c0, c1)


# ---------------------------------------------------------------------------
# abr_mlkem_masked_interval_lane
#   match = [ ((a_s0 + a_s1') - lo) mod q < len ],  a_s1' = neg1 ? -a_s1 : a_s1
# ---------------------------------------------------------------------------
def interval_lane(C, q, qw, a_s0, a_s1, lo, ln, neg1, rnd, variant=None):
    M = 1 << qw
    a0r = op(lambda a: modq(a - lo, q), a_s0)
    a1n = op(lambda a: modq(-a, q) if neg1 else a, a_s1)
    y = op(lambda a: a + (M - q), a1n)
    zero = C.pub(0)
    X, Y = [], []
    for i in range(qw):
        bx = op(lambda v, i=i: ((v >> i) & 1).astype(np.int8), a0r)
        by = op(lambda v, i=i: ((v >> i) & 1).astype(np.int8), y)
        x0 = C.reg("x_s0_q[0][%d]" % i, XOR(bx, rnd["r0"][i]), 2)
        x1 = C.reg("x_s1_q[0][%d]" % i, rnd["r0"][i], 2)
        if variant == "y_unmasked":
            y0 = C.reg("y_s0_q[0][%d]" % i, zero, 2)
            y1 = C.reg("y_s1_q[0][%d]" % i, by, 2)
        else:
            ry = rnd["r0"][i] if variant == "r_reuse" else rnd["r1"][i]
            y0 = C.reg("y_s0_q[0][%d]" % i, XOR(by, ry), 2)
            y1 = C.reg("y_s1_q[0][%d]" % i, ry, 2)
        # skew pipeline: bit i is consumed at pipeline stage i
        for j in range(1, i + 1):
            x0 = C.reg("x_s0_q[%d][%d]" % (j, i), x0, 2)
            x1 = C.reg("x_s1_q[%d][%d]" % (j, i), x1, 2)
            y0 = C.reg("y_s0_q[%d][%d]" % (j, i), y0, 2)
            y1 = C.reg("y_s1_q[%d][%d]" % (j, i), y1, 2)
        X.append((x0, x1))
        Y.append((y0, y1))

    carry = (zero, zero)
    u = []
    for i in range(qw):
        s, carry = full_adder_v2(C, "g_fa[%d].u_fa." % i, X[i], Y[i], carry, rnd["z_add"][i])
        u.append(s)

    def comparator(tag, K, zs):
        k0 = K & 1
        ge = (C.reg(tag + "_ge1_q[0]", u[0][0] if k0 else C.pub(1), 2),
              C.reg(tag + "_ge1_q[1]", u[0][1] if k0 else zero, 2))
        for i in range(1, qw):
            inv = 1 - ((K >> i) & 1)
            a = (XORC(u[i][0], inv), u[i][1])
            b = (XORC(ge[0], inv), ge[1])
            qq = masked_and_v2(C, "g_%s[%d].u_and." % (tag, i), a, b, zs[i - 1])
            ge = (XORC(qq[0], inv), qq[1])
        return ge

    g1 = comparator("cmp1", ln + M - q, rnd["z_cmp1"])
    g2 = comparator("cmp2", ln, rnd["z_cmp2"])
    cq = (C.reg("c_q[0]", carry[0], 2), C.reg("c_q[1]", carry[1], 2))
    g1q = (C.reg("g1_q[0]", g1[0], 2), C.reg("g1_q[1]", g1[1], 2))
    dd = (XOR(g1[0], g2[0]), XOR(g1[1], g2[1]))
    e = masked_and_v2(C, "u_mux_and.", cq, dd, rnd["z_mux"])
    m0 = C.reg("match_s0_q", XORC(XOR(g1q[0], e[0]), 1), 2)
    m1 = C.reg("match_s1_q", XOR(g1q[1], e[1]), 2)
    return m0, m1


def interval_rnd_width(qw):
    return 5 * qw - 1


def split_interval_rnd(C, rbits, qw):
    """rbits: list of 5*qw-1 Sig bits in the RTL rnd_i order."""
    o = 0
    d = {}
    for nm, w in (("r0", qw), ("r1", qw), ("z_add", qw), ("z_cmp1", qw - 1),
                  ("z_cmp2", qw - 1), ("z_mux", 1)):
        d[nm] = rbits[o:o + w]
        o += w
    d["z_mux"] = d["z_mux"][0]
    return d


# ---------------------------------------------------------------------------
# abr_mlkem_masked_eq_acc (cycle-accurate unroll, transitions modelled)
#
# Each lane owns one free-running DOM AND and two accumulators (even/odd
# beats).  The DOM output of beat t is compressed into acc[parity] one cycle
# later, so consecutive operations of the same DOM gate always involve
# independent sharings.  Hold-enable registers are modelled as a mux whose
# glitch cone includes both the load data and the old value (conservative).
# The AND tree is modelled free-running over the drain cycles, a superset of
# the enable-gated RTL.
# ---------------------------------------------------------------------------
def _mux(sel, x, y):
    return op(lambda a, b: a if sel else b, x, y)


class DomState(object):
    """abr_prim_dom_and_2share, Pipeline=1, with z_valid_i (enable) and zeroize.

    A held register is modelled with a glitch cone covering the would-be new
    value and the old value (flop-enable mux), which is conservative.
    """

    def __init__(self, C, base):
        self.C, self.base = C, base
        zero = C.pub(0)
        self.r = {"t_a0b0_q": zero, "t_a1b1_q": zero, "t0_q": zero, "t1_q": zero}

    def out(self):
        r = self.r
        return (XOR(r["t_a0b0_q"], r["t0_q"]), XOR(r["t_a1b1_q"], r["t1_q"]))

    def clock(self, c, a, b, z, en, clear=False):
        new = {"t_a0b0_q": AND(a[0], b[0]), "t_a1b1_q": AND(a[1], b[1]),
               "t0_q": XOR(AND(a[0], b[1]), z), "t1_q": XOR(AND(a[1], b[0]), z)}
        nxt = {}
        for k in new:
            if clear:
                d = self.C.pub(0)
            elif en:
                d = new[k]
            else:
                d = _mux(False, new[k], self.r[k])
            nxt[k] = self.C.reg("%s%s@%d" % (self.base, k, c), d, 2, self.base + k)
        self.r = nxt


def eq_acc(C, match, z_acc, z_tree, valid, finish, count_ok=True,
           lane_dom_en=lambda v: True, tree_en=None):
    """Cycle-accurate model of abr_mlkem_masked_eq_acc (after start_i).

    match[l][c], z_acc[l][c]: per lane and cycle (bubble cycles carry whatever
    the lane emits).  z_tree[c][k]: per cycle.  valid[c]: public beat-valid.
    finish: cycle index of the finish_i pulse.  Returns the output register
    sharing after the final load and the cycle count simulated.
    """
    lanes = len(match)
    ncyc = len(valid)
    levels = int(np.log2(2 * lanes))
    one, zero = C.pub(1), C.pub(0)
    acc = [[(one, zero), (one, zero)] for _ in range(lanes)]
    dom = [DomState(C, "g_lane[%d].u_acc." % l) for l in range(lanes)]
    # Each tree level is one DW-wide DOM; model bits as separate states.
    tree = [[DomState(C, "g_lvl[%d].u_tree[%d]." % (k, i)) for i in range(lanes >> k)]
            for k in range(levels)]
    par = 0
    vq, pq = 0, 0
    fin = [0] * (levels + 2)            # fin[k] = finish delayed by k cycles
    out = None
    eq = (zero, zero)
    for c in range(ncyc):
        fin = [1 if c == finish else 0] + fin[:-1]
        # combinational DOM outputs and accumulator values at this cycle
        dom_out = [d.out() for d in dom]
        tree_out = [[t.out() for t in lvl] for lvl in tree]
        acc_now = [list(x) for x in acc]
        # tree level k is enabled by fin[k + 1]
        for k in range(levels):
            for i in range(lanes >> k):
                if k == 0:
                    a, b = acc_now[i][0], acc_now[i][1]
                else:
                    a, b = tree_out[k - 1][2 * i], tree_out[k - 1][2 * i + 1]
                en = bool(fin[k + 1]) if tree_en is None else tree_en(k, fin)
                tree[k][i].clock(c, a, b, z_tree[c][(2 * lanes - (2 * lanes >> k)) + i], en=en)
        if fin[levels + 1]:
            root = tree_out[levels - 1][0]
            gate = 1 if count_ok else 0
            eq = (C.reg("eq_s0_q@%d" % c, op(lambda v: v * gate, root[0]), 2, "eq_s0_q"),
                  C.reg("eq_s1_q@%d" % c, op(lambda v: v * gate, root[1]), 2, "eq_s1_q"))
            out = eq
        for l in range(lanes):
            a = (_mux(par, acc_now[l][1][0], acc_now[l][0][0]),
                 _mux(par, acc_now[l][1][1], acc_now[l][0][1]))
            # Lane DOM is free-running (z_valid_i = 1): an enable-gated DOM
            # holds t0 = a0*b1 ^ z next to the accumulator that consumed it,
            # which leaks under the glitch-extended hold-mux model.
            dom[l].clock(c, a, match[l][c], z_acc[l][c], en=lane_dom_en(valid[c]))
            for p in (0, 1):
                load = bool(vq) and pq == p
                d0 = _mux(load, dom_out[l][0], acc_now[l][p][0])
                d1 = _mux(load, dom_out[l][1], acc_now[l][p][1])
                acc[l][p] = (C.reg("g_lane[%d].acc_s0_q[%d]@%d" % (l, p, c), d0, 2,
                                   "g_lane[%d].acc_s0_q[%d]" % (l, p)),
                             C.reg("g_lane[%d].acc_s1_q[%d]@%d" % (l, p, c), d1, 2,
                                   "g_lane[%d].acc_s1_q[%d]" % (l, p)))
        pq = par
        vq = valid[c]
        if valid[c]:
            par ^= 1
    return out


def eq_acc_tree_rnd_index(lanes, level, i):
    """Bit index into z_tree_i for tree level `level`, DOM bit i (RTL order)."""
    return (2 * lanes - (2 * lanes >> level)) + i


def eq_acc_direct_feedback(C, match, z_acc):
    """Negative control: one accumulator fed straight back from the DOM output."""
    accs = []
    for l in range(len(match)):
        qv = (C.pub(1), C.pub(0))
        for t in range(len(match[l])):
            qv = dom_and_v3(C, "g_lane[%d].u_acc.@%d." % (l, t), qv, match[l][t], z_acc[l][t],
                            base="g_lane[%d].u_acc." % l)
        accs.append(qv)
    return accs


# ---------------------------------------------------------------------------
# abr_mlkem_masked_key_select (bit slice, several beats, shared select bit)
# ---------------------------------------------------------------------------
def key_select(C, sel, kp, kr, z, zero_rnd=False):
    outs = []
    for t in range(len(kp)):
        d = (XOR(kp[t][0], kr[t][0]), XOR(kp[t][1], kr[t][1]))
        zz = C.pub(0) if zero_rnd else z[t]
        e = dom_and_v3(C, "u_dom@%d." % t, sel, d, zz, base="u_dom.")
        kq = (C.reg("kr_s0_q@%d" % t, kr[t][0], 2, "kr_s0_q"),
              C.reg("kr_s1_q@%d" % t, kr[t][1], 2, "kr_s1_q"))
        k0 = C.reg("k_s0_q@%d" % t, XOR(kq[0], e[0]), 2, "k_s0_q")
        k1 = C.reg("k_s1_q@%d" % t, XOR(kq[1], e[1]), 2, "k_s1_q")
        outs.append((k0, k1))
    return outs


# ---------------------------------------------------------------------------
# Legacy v2.0.3 abr_masked_B2A_conv (Goubin, mod 2^k, single combinational
# stage from x0/x1/Gamma registers).  Modelled only as a negative reference.
# ---------------------------------------------------------------------------
def legacy_goubin_b2a(C, x0, x1, gamma, k):
    mask = (1 << k) - 1
    x0q = C.reg("x0", x0, 1 << k)
    x1q = C.reg("x1", x1, 1 << k)
    gq = C.reg("Gamma_reg", gamma, 1 << k)

    def f(a, b, g):
        t2 = (((a ^ g) - g) & mask) ^ a
        g2 = g ^ b
        return ((((a ^ g2) - g2) & mask) ^ t2)
    a0 = C.reg("x_arith[0]", op(f, x0q, x1q, gq), 1 << k)
    a1 = C.reg("x_arith[1]", x1q, 1 << k)
    return a0, a1
