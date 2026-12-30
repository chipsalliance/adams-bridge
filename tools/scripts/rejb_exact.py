#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
#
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
# Exact underrun probability for the rej_bounded masked-Keccak PISO stall,
# using the same closed form as docs/AdamsBridge_MLDSA.md.
#   accepts in window ~ Bin( min(NS*(K-HOLD), floor(272/NS)*NS), p_accept )
#   demand in window  = 4*(K-HOLD)
# The PISO hands the lanes whole NS-sample beats, so one Keccak state supplies
# floor(272/NS)*NS candidates per beat-aligned window (260 at NS = 20); the
# remainder half bytes carry over into the next state's beats.
from math import log2
from fractions import Fraction
def comb(n,k):
    r=1
    for i in range(k): r = r*(n-i)//(i+1)
    return r
K = 109
NIB = 272          # half bytes per Keccak state (1088 bits / 4)

def beats(n, ns):
    # half bytes delivered to the lanes in whole NS-sample beats
    return (n // ns) * ns

def p_under(hold, ns, p_num, p_den):
    w = K - hold
    if w <= 0: return 0.0
    n = min(ns*w, beats(NIB, ns))
    need = 4*w
    if need > n: return 1.0
    # P[Bin(n,p) < need]
    tot = 0.0
    for k in range(need):
        tot += comb(n,k) * (p_num**k) * ((p_den-p_num)**(n-k)) / (p_den**n)
    return tot

def table(ns, p_num, p_den, holds, label):
    print(f"--- {label}: NS={ns}, p={p_num}/{p_den}")
    for h in holds:
        v = p_under(h, ns, p_num, p_den)
        print(f"  HOLD={h:3d}  Pr={v:.3e}  log2={log2(v) if v>0 else float('-inf'):.1f}")

# reproduce the published eta=2 table as a model check
table(8, 15, 16, [45,47,49,55,59,65,75], "eta=2 (published)")
# eta=4, 8 lanes (what shipped before the fix)
table(8, 9, 16, [45,55,59,65,75], "eta=4 NS=8 (pre-fix)")
for ns in (12,16,20,24):
    table(ns, 9, 16, [59,70,80,85,90,95], f"eta=4 NS={ns}")

# ---------------------------------------------------------------------------
# Whole-polynomial supply: can the resident Keccak states cover 256 accepts?
# This is the residual the ABR_SAMPLER_PAD state closes. Each SHAKE256 squeeze
# supplies NIB = 272 half bytes, delivered in whole NS-sample beats with the
# remainder carried into the next squeeze; a polynomial needs 256 accepts.
#   Pr[fail with s squeezes] = Pr[ Bin(floor(s*272/NS)*NS, p) < 256 ]
# The pad is sized to always cover a fixed number of squeezes, so the residual
# is the probability that even that many squeezes fall short.
# ---------------------------------------------------------------------------
def p_short(squeezes, ns, p_num, p_den, coeff=256):
    n = beats(squeezes * NIB, ns)
    num = 0
    for k in range(coeff):
        num += comb(n, k) * (p_num**k) * ((p_den - p_num)**(n - k))
    return Fraction(num, p_den**n)

def poly_table(ns, p_num, p_den, label, polys):
    print(f"--- whole polynomial supply, {label}: NS={ns}, p={p_num}/{p_den}")
    for s in (2, 3, 4):
        v = p_short(s, ns, p_num, p_den)
        f = float(v)
        l = log2(v.numerator) - log2(v.denominator)
        print(f"  {s} squeezes ({beats(s*NIB, ns):4d} half bytes) -> Pr={f:.3e}  log2={l:.1f}"
              f"   per keygen ({polys} polys) log2={l + log2(polys):.1f}")

poly_table(8, 15, 16, "eta=2 / category 5", 15)   # ML-DSA-87: k=8 l=7
poly_table(20, 9, 16, "eta=4 / ML-DSA-65", 11)    # ML-DSA-65: k=6 l=5
