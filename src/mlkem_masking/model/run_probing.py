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
# Functional and first-order probing checks for the ML-KEM masking gadgets.
#
#   python3 run_probing.py --suite quick         # small exhaustive set + controls
#   python3 run_probing.py --suite interval-full --q 7 --qw 3
#   python3 run_probing.py --suite mc --n 40000  # q = 3329 Monte Carlo
#   python3 run_probing.py --suite txn2          # two consecutive transactions
#
# Each check also verifies the functional result for every enumerated point.
# Negative controls are deliberately broken variants that must be reported as
# leaking; a control that passes invalidates the run.

from __future__ import print_function
import argparse
import json
import sys
import time

import numpy as np

import maskmodel as mm
import gadgets as g
from fips203_bounds import bounds

Q = 3329
RESULTS = []


def record(name, res, expect_secure, functional_ok, mc=False, alpha=1e-6):
    if mc:
        bad = [(p, n, pv) for (p, n, pv) in res if pv < alpha]
        minp = min(pv for (_, _, pv) in res)
    else:
        bad = [(p, n) for (p, n, ok) in res if not ok]
        minp = None
    secure = len(bad) == 0
    status = "PASS" if (secure == expect_secure and functional_ok) else "FAIL"
    entry = {"check": name, "probes": len(res), "leaking_probes": len(bad),
             "expect": "secure" if expect_secure else "leak",
             "functional": functional_ok, "status": status}
    if mc:
        entry["min_p"] = minp
    entry["examples"] = [str(b[0]) for b in bad[:4]]
    RESULTS.append(entry)
    print("%-58s probes=%4d leaking=%4d expect=%-6s func=%s %s%s" % (
        name, len(res), len(bad), entry["expect"], functional_ok, status,
        (" min_p=%.2e" % minp) if mc else ""))
    if bad and expect_secure:
        print("    leaking:", entry["examples"])
    sys.stdout.flush()
    return status == "PASS"


def rbits(idx, n, off=0):
    return [((idx >> (off + j)) & 1).astype(np.int8) for j in range(n)]


# ---------------------------------------------------------------------------
def check_b2a(q=Q, merged=False):
    ok = True
    for w in (1, q - 1, (q + 1) // 2, 0):
        x, m, r = mm.enumerate_space((2, 2, q))
        C = mm.Circuit(x.size)
        xs = (C.inp("x_s0_i", (x ^ m).astype(np.int8), 2), C.inp("x_s1_i", m.astype(np.int8), 2))
        rr = C.inp("r_i", r, q)
        a0, a1 = g.b2a_bit(C, "", xs, w, rr, q, merged=merged)
        func = bool(np.all((a0.v.astype(np.int64) + a1.v) % q == (w * x) % q))
        expect = not merged
        ok &= record("b2a_bit q=%d w=%d%s" % (q, w, " [NC merged stages]" if merged else ""),
                     mm.exhaustive_check(C, x, 2), expect, func)
    return ok


def _cbd_circuit(q, sec, msk, ridx, mode_msg, eta=2, C=None):
    C = mm.Circuit(sec.size) if C is None else C
    b, r = [], []
    for k in range(2 * eta):
        sb = ((sec >> k) & 1).astype(np.int8)
        mb = ((msk >> k) & 1).astype(np.int8)
        b.append((C.inp("b_s0_i[%d]" % k, sb ^ mb, 2), C.inp("b_s1_i[%d]" % k, mb, 2)))
        r.append(C.inp("rnd_i[%d]" % k, ridx[k], q))
    a, coef = g.cbd_lane(C, "", b, r, q, eta, mode_msg)
    return C, a, coef


def _cbd_expected(sec, q, eta=2):
    bit = [(sec >> k) & 1 for k in range(2 * eta)]
    return (sum(bit[:eta]) - sum(bit[eta:])) % q


def _cbd_func(sec, a, coef, q, mode_msg, eta=2):
    if mode_msg:
        w = (q + 1) // 2
        return all(bool(np.all((a[k][0].v.astype(np.int64) + a[k][1].v) % q ==
                               (w * ((sec >> k) & 1)) % q)) for k in range(2 * eta))
    return bool(np.all((coef[0].v.astype(np.int64) + coef[1].v) % q ==
                       _cbd_expected(sec, q, eta)))


def check_cbd_exhaustive(q=7):
    ok = True
    for mode_msg in (False, True):
        dims = (16, 16) + (q,) * 4
        grid = mm.enumerate_space(dims)
        sec, msk, ridx = grid[0], grid[1], grid[2:]
        C, a, coef = _cbd_circuit(q, sec, msk, ridx, mode_msg)
        func = _cbd_func(sec, a, coef, q, mode_msg)
        ok &= record("cbd_lane q=%d mode=%s (exhaustive)" % (q, "MSG" if mode_msg else "CBD"),
                     mm.exhaustive_check(C, sec, 16), True, func)
    return ok


def check_cbd_mc(n, q=Q, seed=1):
    rng = np.random.RandomState(seed)
    sec = np.repeat(np.arange(16), n)
    msk = rng.randint(0, 16, sec.size)
    ridx = [rng.randint(0, q, sec.size) for _ in range(4)]
    C, a, coef = _cbd_circuit(q, sec, msk, ridx, False)
    func = bool(np.all((coef[0].v.astype(np.int64) + coef[1].v) % q == _cbd_expected(sec, q)))
    return record("cbd_lane q=%d mode=CBD (MC n=%d/class)" % (q, n),
                  mm.monte_carlo_check(C, sec, 16), True, func, mc=True)


# ---------------------------------------------------------------------------
def _interval_circuit(q, qw, sec, a0, ridx_bits, lo, ln, neg1, variant, C=None):
    C = mm.Circuit(sec.size) if C is None else C
    a1 = ((a0 - sec) if neg1 else (sec - a0)) % q
    s0 = C.inp("a_s0_i", a0, q)
    s1 = C.inp("a_s1_i", a1, q)
    rb = [C.inp("rnd_i[%d]" % j, b, 2) for j, b in enumerate(ridx_bits)]
    rnd = g.split_interval_rnd(C, rb, qw)
    m0, m1 = g.interval_lane(C, q, qw, s0, s1, lo, ln, neg1, rnd, variant)
    exp = (((sec - lo) % q) < ln).astype(np.int8)
    func = bool(np.all((m0.v ^ m1.v) == exp))
    return C, func


def check_interval_exhaustive(q, qw, configs, variant=None, expect=True, tag=""):
    ok = True
    R = g.interval_rnd_width(qw)
    sec, a0, ridx = mm.enumerate_space((q, q, 1 << R))
    bits = rbits(ridx, R)
    for (lo, ln, neg1) in configs:
        C, func = _interval_circuit(q, qw, sec, a0, bits, lo, ln, neg1, variant)
        ok &= record("interval q=%d qw=%d lo=%d len=%d neg1=%d%s" % (q, qw, lo, ln, neg1, tag),
                     mm.exhaustive_check(C, sec, q), expect, func)
    return ok


def check_interval_mc(n, configs, variant=None, expect=True, tag="", seed=2):
    ok = True
    qw = 12
    R = g.interval_rnd_width(qw)
    for (lo, ln, neg1, secrets) in configs:
        rng = np.random.RandomState(seed + lo + ln)
        sec = np.repeat(np.array(secrets, dtype=np.int64), n)
        a0 = rng.randint(0, Q, sec.size).astype(np.int64)
        bits = [rng.randint(0, 2, sec.size).astype(np.int8) for _ in range(R)]
        idx = np.repeat(np.arange(len(secrets)), n)
        C, func = _interval_circuit(Q, qw, sec, a0, bits, lo, ln, neg1, variant)
        ok &= record("interval q=%d lo=%d len=%d neg1=%d (MC n=%d/class)%s" % (Q, lo, ln, neg1, n, tag),
                     mm.monte_carlo_check(C, idx, len(secrets)), expect, func, mc=True)
    return ok


# ---------------------------------------------------------------------------
# Two consecutive transactions through one gadget instance.
#
# _Txn names every atom and register per transaction but keeps the physical
# register name as the transition base, so add_transition_probes() pairs the
# value a register latches for transaction 0 with the value it latches for
# transaction 1 (glitch- and transition-extended: both D-input cones).  The
# secret class is the pair of per-transaction secrets, and the public
# parameters (weight, mode, interval bounds) may change between the two.
# The gadgets register every cycle, valid or not, so a bubble does not reset
# a register to public data: it re-processes the held input sharing with fresh
# randomness.  The "held" case models this (transaction 1 reuses the input
# sharing and public parameters of transaction 0, with independent randomness).
#
# Negative control "stuck": transaction 1 reuses the randomness of
# transaction 0 (a stalled PRNG).  It must leak with transition probes.  The
# B2A and CBD checks also run it without them, where it must stay secure,
# which shows that the transition probes detect cross-transaction reuse.
# ---------------------------------------------------------------------------
class _Txn(object):
    def __init__(self, C, t):
        self.C, self.t, self.n = C, t, C.n

    def _nm(self, name):
        return "%s@t%d" % (name, self.t)

    def inp(self, name, values, rng):
        return self.C.inp(self._nm(name), values, rng)

    def pub(self, value):
        return self.C.pub(value)

    def reg(self, name, s, rng, base=None):
        return self.C.reg(self._nm(name), s, rng, base or name)

    def output(self, name, s):
        self.C.output(self._nm(name), s)


def _txn_tag(trans, stuck, held=False):
    return "%s%s%s" % (" [held sharing, fresh randomness]" if held else "",
                       " [NC stuck randomness]" if stuck else "",
                       "" if trans else " [no transition probes]")


def _b2a_txn(V, x, m, r, w, q):
    xs = (V.inp("x_s0_i", (x ^ m).astype(np.int8), 2), V.inp("x_s1_i", m.astype(np.int8), 2))
    a0, a1 = g.b2a_bit(V, "", xs, w, V.inp("r_i", r, q), q)
    return bool(np.all((a0.v.astype(np.int64) + a1.v) % q == (w * x) % q))


def b2a_weight_pairs(q):
    h = (q + 1) // 2
    return [(w0, w1) for w0 in (1, q - 1, h) for w1 in (1, q - 1, h)]


def check_b2a_2txn(q, pairs, stuck=False, trans=True, held=False):
    ok = True
    for (w0, w1) in pairs:
        if held:
            x0, m0, r0, r1 = mm.enumerate_space((2, 2, q, q))
            x1, m1 = x0, m0
            cls, ncls = x0, 2
        elif stuck:
            x0, m0, r0, x1, m1 = mm.enumerate_space((2, 2, q, 2, 2))
            r1 = r0
        else:
            x0, m0, r0, x1, m1, r1 = mm.enumerate_space((2, 2, q, 2, 2, q))
        if not held:
            cls, ncls = x0 * 2 + x1, 4
        C = mm.Circuit(x0.size)
        func = _b2a_txn(_Txn(C, 0), x0, m0, r0, w0, q)
        func &= _b2a_txn(_Txn(C, 1), x1, m1, r1, w1, q)
        if trans:
            C.add_transition_probes()
        ok &= record("b2a_bit 2txn q=%d w=%d->%d%s" % (q, w0, w1, _txn_tag(trans, stuck, held)),
                     mm.exhaustive_check(C, cls, ncls), not (stuck and trans), func)
    return ok


def b2a_held_pairs(q):
    return [(w, w) for w in (1, q - 1, (q + 1) // 2)]


def check_b2a_2txn_mc(n, q=Q, seed=11):
    rng = np.random.RandomState(seed)
    ok = True
    for (w0, w1) in b2a_weight_pairs(q):
        cls = np.repeat(np.arange(4), n)
        x0, x1 = cls >> 1, cls & 1
        C = mm.Circuit(cls.size)
        func = _b2a_txn(_Txn(C, 0), x0, rng.randint(0, 2, cls.size), rng.randint(0, q, cls.size), w0, q)
        func &= _b2a_txn(_Txn(C, 1), x1, rng.randint(0, 2, cls.size), rng.randint(0, q, cls.size), w1, q)
        C.add_transition_probes()
        ok &= record("b2a_bit 2txn q=%d w=%d->%d (MC n=%d/class)" % (q, w0, w1, n),
                     mm.monte_carlo_check(C, cls, 4), True, func, mc=True)
    return ok


MODE_PAIRS = [(False, False), (False, True), (True, False), (True, True)]


def _mode(m):
    return "MSG" if m else "CBD"


def check_cbd_2txn_exhaustive(q=7, eta=1, stuck=False, trans=True, modes=MODE_PAIRS, held=False):
    """Exact two-transaction check with eta = 1 (two B2A per lane)."""
    ok = True
    nb = 1 << (2 * eta)
    for (md0, md1) in modes:
        if held:
            grid = mm.enumerate_space((nb, nb) + (q,) * (4 * eta))
            s0, k0, r0 = grid[0], grid[1], grid[2:2 + 2 * eta]
            s1, k1, r1 = s0, k0, grid[2 + 2 * eta:]
        elif stuck:
            grid = mm.enumerate_space((nb, nb) + (q,) * (2 * eta) + (nb, nb))
            s0, k0, r0 = grid[0], grid[1], grid[2:2 + 2 * eta]
            s1, k1, r1 = grid[-2], grid[-1], r0
        else:
            grid = mm.enumerate_space(((nb, nb) + (q,) * (2 * eta)) * 2)
            h = 2 + 2 * eta
            s0, k0, r0 = grid[0], grid[1], grid[2:h]
            s1, k1, r1 = grid[h], grid[h + 1], grid[h + 2:]
        C = mm.Circuit(s0.size)
        V0, V1 = _Txn(C, 0), _Txn(C, 1)
        _, a, coef = _cbd_circuit(q, s0, k0, r0, md0, eta, C=V0)
        func = _cbd_func(s0, a, coef, q, md0, eta)
        _, a, coef = _cbd_circuit(q, s1, k1, r1, md1, eta, C=V1)
        func &= _cbd_func(s1, a, coef, q, md1, eta)
        if trans:
            C.add_transition_probes()
        cls, ncls = (s0, nb) if held else (s0 * nb + s1, nb * nb)
        ok &= record("cbd_lane 2txn q=%d eta=%d %s->%s (exhaustive)%s" % (
                         q, eta, _mode(md0), _mode(md1), _txn_tag(trans, stuck, held)),
                     mm.exhaustive_check(C, cls, ncls), not (stuck and trans), func)
    return ok


def check_cbd_2txn_mc(n, q=Q, stuck=False, modes=MODE_PAIRS, seed=12, held=False):
    ok = True
    ncls = 16 if held else 256
    for (md0, md1) in modes:
        rng = np.random.RandomState(seed)
        cls = np.repeat(np.arange(ncls), n)
        s0, s1 = (cls, cls) if held else (cls >> 4, cls & 15)
        r0 = [rng.randint(0, q, cls.size) for _ in range(4)]
        r1 = r0 if stuck else [rng.randint(0, q, cls.size) for _ in range(4)]
        C = mm.Circuit(cls.size)
        k0 = rng.randint(0, 16, cls.size)
        _, a, coef = _cbd_circuit(q, s0, k0, r0, md0, C=_Txn(C, 0))
        func = _cbd_func(s0, a, coef, q, md0)
        k1 = k0 if held else rng.randint(0, 16, cls.size)
        _, a, coef = _cbd_circuit(q, s1, k1, r1, md1, C=_Txn(C, 1))
        func &= _cbd_func(s1, a, coef, q, md1)
        C.add_transition_probes()
        ok &= record("cbd_lane 2txn q=%d %s->%s (MC n=%d/class)%s" % (
                         q, _mode(md0), _mode(md1), n, _txn_tag(True, stuck, held)),
                     mm.monte_carlo_check(C, cls, ncls), not stuck, func, mc=True)
    return ok


def check_interval_2txn_mc(n, q, qw, cfg_pairs, stuck=False, seed=13):
    """cfg_pairs: ((lo, len, neg1, secrets) for transaction 0, same for 1)."""
    ok = True
    R = g.interval_rnd_width(qw)
    for (c0, c1) in cfg_pairs:
        rng = np.random.RandomState(seed + c0[0] + c1[0])
        n0, n1 = len(c0[3]), len(c1[3])
        cls = np.repeat(np.arange(n0 * n1), n)
        sec0 = np.array(c0[3], dtype=np.int64)[cls // n1]
        sec1 = np.array(c1[3], dtype=np.int64)[cls % n1]
        b0 = [rng.randint(0, 2, cls.size).astype(np.int8) for _ in range(R)]
        b1 = b0 if stuck else [rng.randint(0, 2, cls.size).astype(np.int8) for _ in range(R)]
        C = mm.Circuit(cls.size)
        _, func = _interval_circuit(q, qw, sec0, rng.randint(0, q, cls.size).astype(np.int64), b0,
                                    c0[0], c0[1], c0[2], None, C=_Txn(C, 0))
        _, f1 = _interval_circuit(q, qw, sec1, rng.randint(0, q, cls.size).astype(np.int64), b1,
                                  c1[0], c1[1], c1[2], None, C=_Txn(C, 1))
        C.add_transition_probes()
        ok &= record("interval 2txn q=%d (%d,%d,%d)->(%d,%d,%d) (MC n=%d/class)%s" % (
                         q, c0[0], c0[1], c0[2], c1[0], c1[1], c1[2], n, _txn_tag(True, stuck)),
                     mm.monte_carlo_check(C, cls, n0 * n1), not stuck, func and f1, mc=True)
    return ok


def interval_2txn_configs_small(q):
    s = list(range(q))
    return [((3, 3, 0, s), (3, 3, 0, s)), ((0, 6, 1, s), (0, 6, 1, s)),
            ((3, 3, 0, s), (5, 2, 0, s)), ((1, 4, 0, s), (0, 6, 1, s)),
            ((0, 6, 1, s), (3, 3, 0, s))]


def interval_2txn_configs_q():
    edge = lambda lo, ln: [lo, (lo + ln - 1) % Q, (lo + ln) % Q, (lo - 1) % Q]
    lo1, ln1 = bounds(1, 1)
    lo5, ln5 = bounds(0, 5)
    lo5b, ln5b = bounds(17, 5)
    lo11, ln11 = bounds(1500, 11)
    return [((lo1, ln1, 1, edge(lo1, ln1)), (lo1, ln1, 1, edge(lo1, ln1))),
            ((lo5, ln5, 0, edge(lo5, ln5)), (lo5b, ln5b, 0, edge(lo5b, ln5b))),
            ((lo11, ln11, 0, edge(lo11, ln11)), (lo1, ln1, 1, edge(lo1, ln1)))]


# ---------------------------------------------------------------------------
# Exact mask distribution of abr_mlkem_rand_modq, r = (R * q) >> K over all
# 2^K words R, and the exact statistical distance (SD) between secret
# classes of every glitch-extended B2A probe when r has that distribution
# (the probing checks above use exactly uniform r).
#
# Acceptance: the enumerated SD of r equals b(q-b)/(q 2^K), b = 2^K mod q,
# and is at most 2^-14; every B2A probe is within 2 * SD(r) (each class is
# within SD(r) of the secret-independent uniform-r distribution).  A probe
# whose cone holds j independent B2A outputs (the CBD coefficient sum,
# j = 2*eta) is within the sum of their per-output SDs.
# ---------------------------------------------------------------------------
def rand_modq_counts(K, q):
    out = np.zeros(q, dtype=np.int64)
    step = 1 << 22
    for lo in range(0, 1 << K, step):
        R = np.arange(lo, min(lo + step, 1 << K), dtype=np.int64)
        out += np.bincount((R * q) >> K, minlength=q)
    return out


def _weighted_sd(key, secret, weight, total):
    k = int(key.max()) + 1
    h0 = np.bincount(key[secret == 0], weights=weight[secret == 0], minlength=k)
    h1 = np.bincount(key[secret == 1], weights=weight[secret == 1], minlength=k)
    return float(np.abs(h0 - h1).sum()) / (2.0 * total)


def check_rand_modq_distribution(K=24, q=Q, expect_within=True):
    cnt = rand_modq_counts(K, q)
    two_k = 1 << K
    b = two_k % q
    num = int(np.abs(cnt * q - two_k).sum())
    sd_r = num / (2.0 * q * two_k)
    exact_ok = int(cnt.sum()) == two_k and num == 2 * b * (q - b)
    bound = 2 * sd_r
    worst, out_sd, rows = 0.0, {}, []
    for w in (1, q - 1, (q + 1) // 2):
        x, m, r = mm.enumerate_space((2, 2, q))
        C = mm.Circuit(x.size)
        xs = (C.inp("x_s0_i", (x ^ m).astype(np.int8), 2), C.inp("x_s1_i", m.astype(np.int8), 2))
        a0, a1 = g.b2a_bit(C, "", xs, w, C.inp("r_i", r, q), q)
        wt = cnt[r].astype(np.float64)
        total = 2.0 * two_k
        for name, cone in C.unique_probes():
            sd = _weighted_sd(mm._joint_key(C, cone), x, wt, total)
            rows.append(("w=%d %s" % (w, name), sd))
            worst = max(worst, sd)
        out_sd[w] = _weighted_sd(a0.v.astype(np.int64), x, wt, total)
        if w == 1:
            z = [int(wt[(x == s) & (a0.v == 0)].sum()) for s in (0, 1)]
    cbd_bound = max(2 * out_sd[1] + 2 * out_sd[q - 1], 4 * out_sd[(q + 1) // 2])
    within = sd_r <= 2.0 ** -14 and worst <= bound
    status = "PASS" if (exact_ok and within == expect_within) else "FAIL"
    name = "rand_modq K=%d q=%d exact distribution%s" % (
        K, q, "" if expect_within else " [NC weaker mapping]")
    RESULTS.append({"check": name, "sd_r": sd_r, "sd_r_formula_exact": exact_ok,
                    "b2a_probe_sd_max": worst, "b2a_probe_sd_bound": bound,
                    "b2a_a_s0_sd": {str(k): v for k, v in out_sd.items()},
                    "cbd_coef_probe_sd_bound": cbd_bound,
                    "a_s0_zero_count_w1": z, "probes": [list(r) for r in rows],
                    "expect": "within" if expect_within else "exceeds", "status": status})
    print("%-58s SD(r)=%.3e (2^%.1f) formula_exact=%s B2A probe max=%.3e bound=%.3e %s" % (
        name, sd_r, np.log2(sd_r), exact_ok, worst, bound, status))
    print("    a_s0 value SD: %s; CBD coefficient probe <= %.3e; w=1 a_s0=0 count x=0/x=1: %d/%d" % (
        ", ".join("w=%d %.3e" % (k, v) for k, v in sorted(out_sd.items())), cbd_bound, z[0], z[1]))
    sys.stdout.flush()
    return status == "PASS"


# ---------------------------------------------------------------------------
class _Rnd(object):
    """Sequential source of independent bits: enumerated or sampled."""

    def __init__(self, idx=None, rng=None, size=None):
        self.idx, self.rng, self.size, self.k = idx, rng, size, 0

    def bit(self):
        if self.idx is not None:
            v = ((self.idx >> self.k) & 1).astype(np.int8)
        else:
            v = self.rng.randint(0, 2, self.size).astype(np.int8)
        self.k += 1
        return v


def _eq_acc_nrnd(lanes, valid, bubble):
    levels = int(np.log2(2 * lanes))
    finish = max(i for i, v in enumerate(valid) if v) + 1
    ncyc = finish + levels + 2
    sched = list(valid) + [0] * (ncyc - len(valid))
    first = sched.index(1)
    n_m = sum(1 for c in range(ncyc) if sched[c] or (bubble == "reshare" and c > first))
    return lanes * n_m + lanes * ncyc + (2 * lanes - 1) * ncyc, sched, finish, ncyc


def _eq_acc_build(lanes, valid, bubble="hold", n=None, seed=3, count_ok=True, variant=None):
    """Exhaustive when n is None, otherwise Monte Carlo with n points per class."""
    beats = sum(valid)
    ns = lanes * beats
    nr, sched, finish, ncyc = _eq_acc_nrnd(lanes, valid, bubble)
    if n is None:
        sec, ridx = mm.enumerate_space((1 << ns, 1 << nr))
        R = _Rnd(idx=ridx)
    else:
        sec = np.repeat(np.arange(1 << ns), n)
        R = _Rnd(rng=np.random.RandomState(seed), size=sec.size)
    C = mm.Circuit(sec.size)
    match = []
    k = 0
    for l in range(lanes):
        row, cur, sb = [], None, None
        for c in range(ncyc):
            if sched[c]:
                sb = ((sec >> k) & 1).astype(np.int8)
                k += 1
            if sched[c] or (bubble == "reshare" and sb is not None):
                mb = R.bit()
                cur = (C.inp("m_s0[%d]@%d" % (l, c), sb ^ mb, 2), C.inp("m_s1[%d]@%d" % (l, c), mb, 2))
            row.append(cur if cur is not None else (C.pub(0), C.pub(0)))
        match.append(row)
    z_acc = [[C.inp("z_acc[%d]@%d" % (l, c), R.bit(), 2) for c in range(ncyc)] for l in range(lanes)]
    z_tree = [[C.inp("z_tree[%d]@%d" % (t, c), R.bit(), 2) for t in range(2 * lanes - 1)]
              for c in range(ncyc)]
    assert R.k == nr
    kw = {}
    if variant == "gated_lane_dom":
        kw["lane_dom_en"] = lambda v: bool(v)
    e0, e1 = g.eq_acc(C, match, z_acc, z_tree, sched, finish, count_ok=count_ok, **kw)
    exp = (sec == (1 << ns) - 1).astype(np.int8) if count_ok else np.zeros_like(sec)
    func = bool(np.all((e0.v ^ e1.v) == exp))
    C.add_transition_probes()
    return C, sec, 1 << ns, func, nr


def check_eq_acc(lanes, valid, bubble="hold", count_ok=True, n=None, variant=None):
    C, cls, ncls, func, nr = _eq_acc_build(lanes, valid, bubble, n=n, count_ok=count_ok,
                                           variant=variant)
    expect = variant is None
    name = "eq_acc lanes=%d valid=%s bubble=%s count_ok=%d rnd=%d%s%s" % (
        lanes, "".join(str(v) for v in valid), bubble, count_ok, nr,
        "" if n is None else " (MC n=%d/class)" % n,
        " [NC enable-gated lane DOM]" if variant == "gated_lane_dom" else "")
    if n is None:
        return record(name, mm.exhaustive_check(C, cls, ncls), expect, func)
    return record(name, mm.monte_carlo_check(C, cls, ncls), expect, func, mc=True)


def check_eq_acc_direct_feedback(beats=2):
    ns = beats
    sec, ridx = mm.enumerate_space((1 << ns, 1 << (2 * ns)))
    C = mm.Circuit(sec.size)
    match, z = [], []
    for t in range(beats):
        sb = ((sec >> t) & 1).astype(np.int8)
        mb = ((ridx >> t) & 1).astype(np.int8)
        match.append((C.inp("m_s0@%d" % t, sb ^ mb, 2), C.inp("m_s1@%d" % t, mb, 2)))
        z.append(C.inp("z@%d" % t, ((ridx >> (ns + t)) & 1).astype(np.int8), 2))
    acc = g.eq_acc_direct_feedback(C, [match], [z])[0]
    func = bool(np.all((acc[0].v ^ acc[1].v) == (sec == (1 << ns) - 1)))
    C.add_transition_probes()
    return record("eq_acc direct DOM feedback beats=%d [NC]" % beats,
                  mm.exhaustive_check(C, sec, 1 << ns), False, func)


def check_key_select(beats=2, zero_rnd=False, idle_hold=False):
    """idle_hold: an idle cycle between beats 0 and 1 re-presents beat-0 inputs
    (free-running pipeline, fresh z) as happens when the source holds its data."""
    ns = 1 + 2 * beats
    ncyc = beats + (1 if idle_hold else 0)
    nr = 1 + 2 * beats + ncyc
    sec, ridx = mm.enumerate_space((1 << ns, 1 << nr))
    C = mm.Circuit(sec.size)

    def sh(name, si, ri):
        sb = ((sec >> si) & 1).astype(np.int8)
        mb = ((ridx >> ri) & 1).astype(np.int8)
        return (C.inp(name + "_s0", sb ^ mb, 2), C.inp(name + "_s1", mb, 2))
    sel = sh("sel", 0, 0)
    kp = [sh("kp@%d" % t, 1 + 2 * t, 1 + 2 * t) for t in range(beats)]
    kr = [sh("kr@%d" % t, 2 + 2 * t, 2 + 2 * t) for t in range(beats)]
    z = [C.inp("z@%d" % t, ((ridx >> (1 + 2 * beats + t)) & 1).astype(np.int8), 2) for t in range(ncyc)]
    cyc = [0, 0] + list(range(1, beats)) if idle_hold else list(range(beats))
    outs = g.key_select(C, sel, [kp[t] for t in cyc], [kr[t] for t in cyc], z, zero_rnd=zero_rnd)
    func = True
    E = sec & 1
    for c, t in enumerate(cyc):
        exp = np.where(E == 1, (sec >> (1 + 2 * t)) & 1, (sec >> (2 + 2 * t)) & 1)
        func &= bool(np.all((outs[c][0].v ^ outs[c][1].v) == exp))
    C.add_transition_probes()
    return record("key_select beats=%d%s%s" % (beats, " idle-hold" if idle_hold else "",
                                               " [NC zero rnd]" if zero_rnd else ""),
                  mm.exhaustive_check(C, sec, 1 << ns), not zero_rnd, func)


def check_legacy_goubin(k=4):
    x, r, gm = mm.enumerate_space((1 << k, 1 << k, 1 << k))
    C = mm.Circuit(x.size)
    x0 = C.inp("x_boolean[0]", x ^ r, 1 << k)
    x1 = C.inp("x_boolean[1]", r, 1 << k)
    gq = C.inp("rnd", gm, 1 << k)
    a0, a1 = g.legacy_goubin_b2a(C, x0, x1, gq, k)
    func = bool(np.all((a0.v.astype(np.int64) + a1.v) % (1 << k) == x))
    return record("legacy v2.0.3 abr_masked_B2A_conv k=%d [reference]" % k,
                  mm.exhaustive_check(C, x, 1 << k), False, func)


def check_sanity_unmasked():
    x, m = mm.enumerate_space((2, 2))
    C = mm.Circuit(x.size)
    a = C.inp("s0", (x ^ m).astype(np.int8), 2)
    b = C.inp("s1", m.astype(np.int8), 2)
    C.reg("recombined", mm.XOR(a, b), 2)
    return record("sanity: register latching s0^s1 [NC]", mm.exhaustive_check(C, x, 2), False, True)


# ---------------------------------------------------------------------------
def interval_configs(q, qw, full):
    cfg = []
    for neg1 in (0, 1):
        for lo in range(q):
            for ln in range(1, q):
                if full or (lo in (0, q // 2, q - 1) and ln in (1, q // 2, q - 1)):
                    cfg.append((lo, ln, neg1))
    return cfg


def mc_interval_configs():
    lo1, ln1 = bounds(1, 1)
    lo5, ln5 = bounds(0, 5)
    lo11, ln11 = bounds(1500, 11)
    pts = lambda lo, ln: sorted(set([lo, (lo + ln - 1) % Q, (lo + ln) % Q, (lo - 1) % Q,
                                     0, Q - 1, (lo + ln // 2) % Q, 1664]))
    return [(lo1, ln1, 1, pts(lo1, ln1)), (lo1, ln1, 0, pts(lo1, ln1)),
            (lo5, ln5, 0, pts(lo5, ln5)), (lo11, ln11, 0, pts(lo11, ln11))]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--suite", default="quick",
                    choices=["quick", "interval-full", "mc", "all-small", "eq-acc-full", "txn2"])
    ap.add_argument("--q", type=int, default=7)
    ap.add_argument("--qw", type=int, default=3)
    ap.add_argument("--n", type=int, default=20000)
    ap.add_argument("--json", default=None)
    a = ap.parse_args()
    t0 = time.time()
    ok = True
    if a.suite in ("quick", "all-small"):
        ok &= check_sanity_unmasked()
        ok &= check_legacy_goubin()
        ok &= check_b2a()
        ok &= check_b2a(merged=True)
        ok &= check_cbd_exhaustive(7)
        ok &= check_eq_acc(1, [1, 1, 0, 1])
        ok &= check_eq_acc(1, [1, 0, 1], bubble="reshare")
        ok &= check_eq_acc(1, [1, 1], count_ok=False)
        ok &= check_eq_acc(1, [1, 1], variant="gated_lane_dom")
        ok &= check_eq_acc_direct_feedback(2)
        ok &= check_key_select(2)
        ok &= check_key_select(2, zero_rnd=True)
        ok &= check_key_select(2, idle_hold=True)
        ok &= check_key_select(3)
        full = a.suite == "all-small"
        ok &= check_interval_exhaustive(7, 3, interval_configs(7, 3, full))
        ok &= check_interval_exhaustive(5, 3, interval_configs(5, 3, full))
        ok &= check_interval_exhaustive(7, 3, [(3, 3, 0), (0, 6, 1)], variant="y_unmasked",
                                        expect=False, tag=" [NC y not Boolean-masked]")
        ok &= check_interval_exhaustive(7, 3, [(3, 3, 0)], variant="r_reuse",
                                        expect=False, tag=" [NC r1 = r0]")
        ok &= check_rand_modq_distribution(24)
        ok &= check_rand_modq_distribution(16, expect_within=False)
        ok &= check_b2a_2txn(7, b2a_weight_pairs(7))
        ok &= check_b2a_2txn(7, [(1, 1), (1, 4)], stuck=True)
        ok &= check_b2a_2txn(7, [(1, 1), (1, 4)], stuck=True, trans=False)
        ok &= check_cbd_2txn_exhaustive(7, 1)
        ok &= check_b2a_2txn(7, b2a_held_pairs(7), held=True)
        ok &= check_cbd_2txn_exhaustive(7, 1, held=True, modes=[(False, False), (True, True)])
    if a.suite == "txn2":
        ok &= check_b2a_2txn(13, b2a_weight_pairs(13))
        ok &= check_b2a_2txn(61, b2a_weight_pairs(61))
        ok &= check_b2a_2txn(13, b2a_held_pairs(13), held=True)
        ok &= check_b2a_2txn(61, b2a_held_pairs(61), held=True)
        ok &= check_b2a_2txn_mc(a.n)
        ok &= check_cbd_2txn_exhaustive(7, 1, stuck=True, modes=[(False, False), (False, True)])
        ok &= check_cbd_2txn_exhaustive(7, 1, stuck=True, trans=False, modes=[(False, True)])
        n_cbd = max(a.n // 20, 500)
        ok &= check_cbd_2txn_mc(n_cbd, 7)
        ok &= check_cbd_2txn_mc(n_cbd, Q)
        ok &= check_cbd_2txn_mc(n_cbd, Q, stuck=True, modes=[(False, True)])
        ok &= check_cbd_2txn_mc(n_cbd, Q, held=True, modes=[(False, False), (True, True)])
        n_int = max(a.n // 5, 1000)
        ok &= check_interval_2txn_mc(n_int, 7, 3, interval_2txn_configs_small(7))
        ok &= check_interval_2txn_mc(n_int, 7, 3, interval_2txn_configs_small(7)[:1], stuck=True)
        ok &= check_interval_2txn_mc(n_int, Q, 12, interval_2txn_configs_q())
        ok &= check_interval_2txn_mc(n_int, Q, 12, interval_2txn_configs_q()[:1], stuck=True)
    if a.suite == "eq-acc-full":
        ok &= check_eq_acc(1, [1, 0, 1, 1])
        ok &= check_eq_acc(2, [1, 1], n=a.n)
        ok &= check_eq_acc(2, [1, 0, 1], bubble="reshare", n=a.n)
        ok &= check_eq_acc(4, [1, 0, 1], n=a.n)
        ok &= check_eq_acc(4, [1, 1], bubble="reshare", n=a.n)
        ok &= check_eq_acc(2, [1, 1], n=a.n, variant="gated_lane_dom")
    if a.suite == "interval-full":
        ok &= check_interval_exhaustive(a.q, a.qw, interval_configs(a.q, a.qw, True))
    if a.suite == "mc":
        ok &= check_cbd_mc(a.n)
        ok &= check_interval_mc(a.n, mc_interval_configs())
        lo1, ln1 = bounds(1, 1)
        ok &= check_interval_mc(a.n, [(lo1, ln1, 1, [0, 1000, 2000, 3000])], variant="y_unmasked",
                                expect=False, tag=" [NC y not Boolean-masked]")
    print("elapsed %.1fs" % (time.time() - t0))
    print("OVERALL:", "PASS" if ok else "FAIL")
    if a.json:
        with open(a.json, "w") as f:
            json.dump({"suite": a.suite, "overall": "PASS" if ok else "FAIL",
                       "results": RESULTS}, f, indent=1)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
