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
"""Cycle model of the ABR rej_bounded loop under masked SHAKE.

Mirrors abr_sampler_top.sv + rej_bounded_ctrl.sv + abr_sample_buffer.sv:
  PISO  : shared abr_piso_multi, PISO_BUFFER_W=REJS_PISO_BUFFER_W=1440 b,
          input 1088 b/squeeze, output 4*NS b/cycle
          (REJB_PISO_BUFFER_W=1334 in the package is vestigial - the shared PISO is
           always instantiated at 1440)
  REJB  : NS parallel CoeffFromHalfByte units, accept prob p
  BUF   : abr_sample_buffer NUM_WR=NS NUM_RD=4 depth=NS+4
  SINK  : 4 coeff/clk, 256 coeff per polynomial
The model starts with the first squeeze already available, so RTL cycles measured
from sampler_start_i are model cycles + MODEL_TO_RTL. Validated against the RTL
measurement: eta=2 HOLD=59 -> model 124 / RTL 234; eta=4 HOLD=85 -> model 150 / RTL 260.
"""
import random, sys
from math import comb

K_MASKED   = 109       # masked squeeze permutation latency, sampler cycles
PISO_W     = 1440
MODEL_TO_RTL = 110     # constant offset from model cycles to RTL sampler cycles
PISO_IN    = 1088
COEFF      = 256
NUM_RD     = 4

def run(p, hold, ns=8, seed=0, kmask=K_MASKED):
    rng   = random.Random(seed)
    piso  = 0            # bits currently in PISO
    nxt   = 0            # cycle at which the next squeeze result is ready
    buf   = 0            # valid entries in abr_sample_buffer
    depth = ns + NUM_RD
    full_lvl = depth - (ns - NUM_RD)      # buffer_full_o = buffer_valid[depth-(NS-RD)]
    out   = 0
    hold_cnt = 0
    hold_done = False
    out_rate = 4 * ns
    t = 0
    squeezes = 0
    first_out = None
    while out < COEFF:
        # --- squeeze delivery -------------------------------------------------
        if t >= nxt and piso + PISO_IN <= PISO_W:
            piso += PISO_IN
            squeezes += 1
            nxt   = t + kmask
            if not hold_done:                     # first sha3_state_dv rise
                hold_cnt, hold_done = hold, True
        # --- rej_bounded consumes -------------------------------------------
        hold_active = hold_cnt > 0
        bfull = buf > full_lvl
        acc = 0
        if (not hold_active) and (not bfull) and piso >= out_rate:
            piso -= out_rate
            acc = sum(1 for _ in range(ns) if rng.random() < p)
        # --- sample buffer read ---------------------------------------------
        rd = NUM_RD if buf >= NUM_RD else 0
        if rd:
            if first_out is None:
                first_out = t
            out += rd
        buf = buf - rd + acc
        if hold_cnt:
            hold_cnt -= 1
        t += 1
        if t > 4000:
            return None
    return t, squeezes

def spread(p, hold, ns=8, n=400, kmask=K_MASKED):
    v = [run(p, hold, ns, s, kmask) for s in range(n)]
    if any(x is None for x in v):
        return None
    t = [x[0] for x in v]
    return min(t), max(t), max(t) - min(t)


def run_beats(beats, hold, ns, kmask=K_MASKED):
    """Same loop as run(), driven by a given accept count per consumed beat.

    beats[i] is the number of the NS lanes that accept on the i-th beat the
    lanes consume; beats past the end of the list accept on every lane.
    Returns (length, squeezes, first write, last write, write beats), all in
    model cycles.
    """
    piso, nxt, buf, out = 0, 0, 0, 0
    depth = ns + NUM_RD
    full_lvl = depth - (ns - NUM_RD)
    hold_cnt, hold_done = 0, False
    out_rate = 4 * ns
    t, squeezes, bi = 0, 0, 0
    writes = []
    while out < COEFF:
        if t >= nxt and piso + PISO_IN <= PISO_W:
            piso += PISO_IN
            squeezes += 1
            nxt = t + kmask
            if not hold_done:
                hold_cnt, hold_done = hold, True
        acc = 0
        if hold_cnt == 0 and not (buf > full_lvl) and piso >= out_rate:
            piso -= out_rate
            acc = beats[bi] if bi < len(beats) else ns
            bi += 1
        rd = NUM_RD if buf >= NUM_RD else 0
        if rd:
            out += rd
            writes.append(t)
        buf = buf - rd + acc
        if hold_cnt:
            hold_cnt -= 1
        t += 1
        if t > 4000:
            return None
    return t, squeezes, writes[0], writes[-1], len(writes)


def states_needed(beats, ns):
    """Keccak states the accepts need: the smallest n whose whole beats,
    floor(272*n/ns) of them, hold the 256th accept."""
    acc, nb = 0, 0
    while acc < COEFF:
        acc += beats[nb] if nb < len(beats) else ns
        nb += 1
    n = 1
    while nb > (PISO_IN // 4) * n // ns:
        n += 1
    return n


def worst_by_states(hold, ns, kmask=K_MASKED, climb_iters=0, seed=1, max_states=5):
    """Worst observable RTL length over accept placements, by states needed.

    This is a search over where the accepts fall, not a sample at the real
    acceptance probability, so it is what sizes REJB_ETA4_FIXED_LEN. It groups
    by the number of Keccak states the 256 accepts need rather than by the
    number of squeezes started, because the PISO loads the next state as soon
    as it has room, before the polynomial is known to need it. The base search
    rejects every half byte of the first R beats and then accepts a fixed
    number per beat, which pushes the accepts as late as possible into the last
    state they need. With climb_iters > 0 a randomized hill climb over
    arbitrary per-beat accept counts cross-checks it.
    """
    worst = {}

    def note(beats):
        r = run_beats(beats, hold, ns, kmask)
        n = states_needed(beats, ns)
        if r is not None and n <= max_states and r[0] > worst.get(n, -1):
            worst[n] = r[0]
        return r, n

    for rej in range(0, 60):
        for tail in range(1, ns + 1):
            note([0] * rej + [tail] * 200)
    if climb_iters:
        rng = random.Random(seed)
        for target in range(2, max_states + 1):
            pat = [rng.randint(0, ns) for _ in range(70)]
            r, n = note(pat)
            cur = r[0] if r and n <= target else -1
            for _ in range(climb_iters):
                q = pat[:]
                for _ in range(rng.randint(1, 4)):
                    q[rng.randrange(len(q))] = rng.choice([0, ns, rng.randint(0, ns)])
                r, n = note(q)
                v = r[0] if r and n <= target else -1
                if v >= cur:
                    pat, cur = q, v
    return {n: w + MODEL_TO_RTL for n, w in sorted(worst.items())}


def write_trace(p, hold, ns, n, seed=0, kmask=K_MASKED):
    """Monte Carlo of the write trace at the real acceptance probability.

    Returns {(first, last, beats, natural length) shift from the modal activation:
    count}. Any non-zero shift is an activation whose internal write trace
    differs from the modal one.
    """
    base = run_beats([], hold, ns, kmask)
    rng = random.Random(seed)
    hist = {}
    for _ in range(n):
        beats = [sum(1 for _ in range(ns) if rng.random() < p) for _ in range(120)]
        r = run_beats(beats, hold, ns, kmask)
        k = (r[2] - base[2], r[3] - base[3], r[4] - base[4], r[0] - base[0])
        hist[k] = hist.get(k, 0) + 1
    return dict(sorted(hist.items(), key=lambda kv: -kv[1]))


def p_first_beat_short(p, ns):
    """Pr[the first beat has fewer than NUM_RD accepts], which delays the
    first sample-memory write - and everything after it - by one cycle."""
    return sum(comb(ns, k) * p**k * (1 - p)**(ns - k) for k in range(NUM_RD))

if __name__ == "__main__":
    print("validation: eta=2 (p=15/16), NS=8")
    for h in (0, 45, 49, 55, 59, 65, 75):
        print(f"  HOLD={h:3d} -> {spread(15/16, h)}")
    print("\neta=4 (p=9/16), NS=8  <-- ML-DSA-65")
    for h in (0, 45, 59, 65, 75, 85, 95):
        print(f"  HOLD={h:3d} -> {spread(9/16, h)}")
    print("\neta=4 (p=9/16), NS=16")
    for h in (0, 59, 75, 85, 90, 95, 100):
        print(f"  HOLD={h:3d} -> {spread(9/16, h, ns=16)}")

    print("\nshipped config: eta=4 (p=9/16), NS=20, HOLD=85")
    print(f"  spread over 400 seeds -> {spread(9/16, 85, ns=20)}")
    print("  worst observable RTL length over accept placements, by Keccak states needed:")
    climb = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    for n, w in worst_by_states(85, 20, climb_iters=climb).items():
        print(f"    {n} states -> {w:4d} cycles")
    print("  REJB_ETA4_FIXED_LEN = 479 covers every activation that needs at most")
    print("  three states; the residual is Pr[Bin(800, 9/16) < 256] (rejb_exact.py).")
    print(f"  Pr[first beat < 4 accepts] = {p_first_beat_short(9/16, 20):.3e}")
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    print(f"  write trace shifts (first, last, beats, natural length) over {n} seeds:")
    for k, v in write_trace(9/16, 85, 20, n).items():
        print(f"    {k}: {v}")

    print("\ncat-5 reference: eta=2 (p=15/16), NS=8, HOLD=59")
    print(f"  spread over 400 seeds -> {spread(15/16, 59)}")
    print(f"  Pr[first beat < 4 accepts] = {p_first_beat_short(15/16, 8):.3e}")
