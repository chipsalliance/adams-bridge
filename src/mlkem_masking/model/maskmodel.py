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
# Register-level structural model used to check first-order probing security
# of two-share gadgets under the glitch- and transition-extended probing model.
#
# Every signal carries its value over the whole enumeration space and the set
# of "atoms" (primary input shares, fresh randomness and registers) that its
# combinational cone reaches.  A glitch-extended probe on a register observes
# every atom in the register's D-input cone.  A transition-extended probe also
# observes the cone of the same register in the previous cycle.
#
# A probe is secure when the joint distribution of its atoms is identical for
# every value of the secret.  `exhaustive_check` enumerates all secrets and all
# randomness (exact).  `monte_carlo_check` samples and applies a chi-square
# homogeneity test on exact or hashed joint values (statistical only).

import math

import numpy as np


def _gammaincc(a, x):
    """Regularized upper incomplete gamma Q(a, x) (Numerical Recipes 6.2)."""
    if x <= 0:
        return 1.0
    gln = math.lgamma(a)
    if x < a + 1.0:
        ap, s, d = a, 1.0 / a, 1.0 / a
        for _ in range(100000):
            ap += 1.0
            d *= x / ap
            s += d
            if abs(d) < abs(s) * 1e-15:
                break
        return max(0.0, 1.0 - s * math.exp(-x + a * math.log(x) - gln))
    tiny = 1e-300
    b = x + 1.0 - a
    c, d = 1.0 / tiny, 1.0 / b
    h = d
    for i in range(1, 100000):
        an = -i * (i - a)
        b += 2.0
        d = an * d + b
        d = tiny if abs(d) < tiny else d
        c = b + an / c
        c = tiny if abs(c) < tiny else c
        d = 1.0 / d
        de = d * c
        h *= de
        if abs(de - 1.0) < 1e-15:
            break
    return math.exp(-x + a * math.log(x) - gln) * h


def chi2_contingency_p(counts):
    """Pearson chi-square homogeneity p-value for an r x c table (no scipy)."""
    counts = np.asarray(counts, dtype=np.float64)
    counts = counts[counts.sum(axis=1) > 0][:, counts.sum(axis=0) > 0]
    r, c = counts.shape
    if r < 2 or c < 2:
        return 1.0
    exp = np.outer(counts.sum(axis=1), counts.sum(axis=0)) / counts.sum()
    stat = float(((counts - exp) ** 2 / exp).sum())
    return _gammaincc((r - 1) * (c - 1) / 2.0, stat / 2.0)


class Sig(object):
    __slots__ = ("v", "cone")

    def __init__(self, v, cone):
        self.v = v
        self.cone = cone


def _cone(sigs):
    c = frozenset()
    for s in sigs:
        c = c | s.cone
    return c


def op(fn, *sigs):
    return Sig(fn(*[s.v for s in sigs]), _cone(sigs))


def XOR(a, b):
    return op(lambda x, y: x ^ y, a, b)


def AND(a, b):
    return op(lambda x, y: x & y, a, b)


def XORC(a, k):
    """XOR with a public constant."""
    return op(lambda x: x ^ k, a)


class Circuit(object):
    def __init__(self, n):
        self.n = n
        self.atoms = {}
        self.ranges = {}
        self.probes = []        # (name, frozenset(atom names))
        self.reg_cones = {}     # register name -> list of D-input cones per cycle

    def inp(self, name, values, rng):
        v = np.asarray(values)
        assert v.shape == (self.n,), name
        assert name not in self.atoms, name
        self.atoms[name] = v
        self.ranges[name] = rng
        return Sig(v, frozenset([name]))

    def pub(self, value):
        """Public value: never part of a probe's secret-dependent view."""
        return Sig(np.broadcast_to(np.asarray(value, dtype=np.int64), (self.n,)),
                   frozenset())

    def reg(self, name, s, rng, base=None):
        """Register `name` latching signal `s`.

        `base` groups several unrolled cycles of the same physical register so
        that transition probes can be generated.
        """
        assert name not in self.atoms, name
        v = s.v
        dt = np.int8 if rng <= 128 else (np.int16 if rng <= 32768 else np.int64)
        if v.dtype != dt:
            v = v.astype(dt)
        self.atoms[name] = v
        self.ranges[name] = rng
        self.probes.append((name, s.cone))
        self.reg_cones.setdefault(base or name, []).append(s.cone)
        return Sig(v, frozenset([name]))

    def output(self, name, s):
        self.probes.append(("out:" + name, s.cone))

    def add_transition_probes(self):
        for base, cones in self.reg_cones.items():
            for t in range(1, len(cones)):
                self.probes.append(("trans:%s@%d" % (base, t), cones[t - 1] | cones[t]))

    def unique_probes(self):
        seen = {}
        for name, cone in self.probes:
            seen.setdefault(cone, name)
        return [(name, cone) for cone, name in seen.items()]


def _joint_key(circ, cone):
    names = sorted(cone)
    key = np.zeros(circ.n, dtype=np.int64)
    span = 1
    for nm in names:
        r = circ.ranges[nm]
        if span * r < (1 << 62):
            key = key * r + circ.atoms[nm].astype(np.int64)
            span *= r
        else:
            _, key = np.unique(key, return_inverse=True)
            span = int(key.max()) + 1
            key = key * r + circ.atoms[nm].astype(np.int64)
            span *= r
    _, key = np.unique(key, return_inverse=True)
    return key


def exhaustive_check(circ, secret, nsec):
    """Exact check.  `secret` gives the secret class index for every point.

    Every class must contain the same number of uniformly enumerated points.
    Returns a list of (probe name, cone size, secure flag).
    """
    secret = np.asarray(secret, dtype=np.int64)
    per_class = np.bincount(secret, minlength=nsec)
    assert np.all(per_class == per_class[0]), "non-uniform enumeration"
    res = []
    for name, cone in circ.unique_probes():
        if not cone:
            res.append((name, 0, True))
            continue
        key = _joint_key(circ, cone)
        k = int(key.max()) + 1
        counts = np.bincount(secret * k + key, minlength=nsec * k).reshape(nsec, k)
        res.append((name, len(cone), bool(np.all(counts == counts[0]))))
    return res


_HASH_MUL = np.array([0x9E3779B97F4A7C15, 0xC2B2AE3D27D4EB4F, 0x165667B19E3779F9,
                      0xD6E8FEB86659FD93, 0xFF51AFD7ED558CCD, 0xC4CEB9FE1A85EC53],
                     dtype=np.uint64)


def _hash_key(circ, cone, seed, nbuckets):
    names = sorted(cone)
    h = np.full(circ.n, np.uint64(0x243F6A8885A308D3 + seed), dtype=np.uint64)
    with np.errstate(over="ignore"):
        for j, nm in enumerate(names):
            m = _HASH_MUL[(j + seed) % len(_HASH_MUL)]
            h = (h ^ circ.atoms[nm].astype(np.uint64)) * m
            h = h ^ (h >> np.uint64(29))
    return (h % np.uint64(nbuckets)).astype(np.int64)


def _chi2_p(secret, key, nsec, k):
    counts = np.bincount(secret * k + key, minlength=nsec * k).reshape(nsec, k)
    counts = counts[:, counts.sum(axis=0) > 0]
    if counts.shape[1] < 2:
        return 1.0
    # Merge sparse columns so that expected counts stay >= 5.
    exp_min = counts.sum(axis=0) * counts.sum(axis=1).min() / counts.sum()
    if np.any(exp_min < 5):
        order = np.argsort(counts.sum(axis=0))
        merged, acc = [], np.zeros(nsec, dtype=np.int64)
        for c in order:
            acc = acc + counts[:, c]
            if acc.sum() * counts.sum(axis=1).min() / counts.sum() >= 5:
                merged.append(acc)
                acc = np.zeros(nsec, dtype=np.int64)
        if acc.sum() and merged:
            merged[-1] = merged[-1] + acc
        if len(merged) < 2:
            return 1.0
        counts = np.stack(merged, axis=1)
    return chi2_contingency_p(counts)


def monte_carlo_check(circ, secret, nsec, exact_limit=4096, nbuckets=256, seeds=3):
    """Statistical check.  Returns (probe name, cone size, min p-value)."""
    secret = np.asarray(secret, dtype=np.int64)
    res = []
    for name, cone in circ.unique_probes():
        if not cone:
            res.append((name, 0, 1.0))
            continue
        span = 1
        for nm in cone:
            span *= circ.ranges[nm]
        pvals = []
        if span <= exact_limit:
            key = _joint_key(circ, cone)
            pvals.append(_chi2_p(secret, key, nsec, int(key.max()) + 1))
        for s in range(seeds):
            key = _hash_key(circ, cone, s, nbuckets)
            pvals.append(_chi2_p(secret, key, nsec, nbuckets))
        # Single-atom marginals catch leaks that hashing can dilute.
        if len(cone) > 1:
            for nm in sorted(cone):
                r = circ.ranges[nm]
                key = circ.atoms[nm].astype(np.int64)
                if r > nbuckets:
                    key = key % nbuckets
                    r = nbuckets
                pvals.append(_chi2_p(secret, key, nsec, r))
        res.append((name, len(cone), min(pvals)))
    return res


def enumerate_space(dims):
    """Cartesian product of ranges.  Returns a list of flat index arrays."""
    grids = np.indices(dims, dtype=np.int64)
    return [g.reshape(-1) for g in grids]


def bits_of(v, nbits):
    return [((v >> i) & 1).astype(np.int8) for i in range(nbits)]
