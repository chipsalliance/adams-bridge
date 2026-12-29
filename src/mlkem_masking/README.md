# ML-KEM decapsulation masking gadgets

First-order, two-share masking gadgets for the secret-dependent steps of ML-KEM
decapsulation (FIPS 203 Alg. 18). The masked gadgets register their share
outputs and use fresh randomness every cycle, so they are designed to be
glitch-robust. The probing model checks glitch-extended probes for every masked
gadget, and transition-extended probes for the equality accumulator, the key
selector, and two consecutive transactions of the B2A, CBD and interval lanes
(see [Verification](#verification)).

| Module | Function |
|---|---|
| `rtl/abr_mlkem_mask_prng.sv` | Mask PRNG: Trivium unrolled `OUT_W` steps per cycle, seeded per operation |
| `rtl/abr_mlkem_rand_modq.sv` | Near-uniform mask values in `[0, q)`: `(R * q) >> K` (see [Mask distribution](#mask-distribution)) |
| `rtl/abr_mlkem_masked_b2a_bit.sv` | Boolean bit to arithmetic mod q with public weight (2 stages) |
| `rtl/abr_mlkem_masked_cbd_lane.sv` | Masked SamplePolyCBD coefficient (CBD mode) and Decompress_1 (MSG mode) |
| `rtl/abr_mlkem_interval_bounds.sv` | Public preimage interval `[lo, lo+len)` of a code under Compress_d |
| `rtl/abr_mlkem_masked_interval_lane.sv` | Masked `[Compress_d(a) == c]` for message decoding and ciphertext checking |
| `rtl/abr_mlkem_masked_interval_bank.sv` | Interval lanes shared by the message decode and the ciphertext comparison |
| `rtl/abr_mlkem_masked_decode.sv` | Masked message decode `m' = ByteEncode_1(Compress_1(w))` |
| `rtl/abr_mlkem_masked_mu.sv` | Masked `mu = Decompress_1(m')`; with `EXT_B2A = 1` it uses masked CBD lane 0 |
| `rtl/abr_mlkem_masked_eq_acc.sv` | Masked equality accumulation over all lanes and beats, no early exit |
| `rtl/abr_mlkem_masked_ct_check.sv` | Masked ciphertext comparison `c == c'` on the compress pass |
| `rtl/abr_mlkem_masked_key_select.sv` | Masked selection `K = Krej ^ sel & (K' ^ Krej)` |

The interval lane reuses the v2.0.3 cells `src/abr_libs/rtl/abr_masked_full_adder.sv`
and `abr_masked_AND.sv`; the accumulator and selector use `abr_prim_dom_and_2share`.

Integration (outside this directory): `abr_top.sv` instantiates the mask PRNG,
the interval bank, the message decode, the ciphertext check and the masked mu;
`abr_sampler_top.sv` instantiates the masked CBD lanes and their
`abr_mlkem_rand_modq`; `abr_ctrl.sv` instantiates the key selector and latches
the mask PRNG seed. `abr_ctrl.sv` and `abr_seq.sv` sequence the masked passes.

Synthesis must keep every gadget register (no retiming or register merging),
and every random input must be fresh each cycle. See
[ML-KEM decapsulation masking](../../docs/AdamsBridgeIntegrationSpecification.md#ml-kem-decapsulation-masking)
in the Integration Specification.

While a masked CBD op runs, `abr_sampler_top.sv` AND-gates share 1 of the
Keccak state in front of the XOR that recombines the shares.
`cbd_s1_block_q` keeps the gate closed for one more cycle, so the state is
cleared before the gate opens, also on a zeroize or reset. The same gate is
closed while a shared digest (G -> K', r, or the decapsulation J) is valid
(`state_shared_q`), with `kr_s1_block_q` holding it closed for one more
cycle. Synthesis must keep the AND in front of the XOR (never
`g ? s0 : s0 ^ s1`), and must keep `cbd_s1_block_q`, `state_shared_q` and
`kr_s1_block_q` as their own registers (no merging or retiming).

The mask PRNG must be seeded before a masked CBD op (`MaskPrngReadyOnCbd_A`)
and stay ready while the decapsulation ciphertext check is busy
(`MaskPrngReadyOnCt_A`). An unseeded PRNG gives zero randomness, so the B2A
outputs would not be masked and the ciphertext-check gadgets would combine
unmasked shares. The ML-KEM sequences in `abr_seq.sv` seed it
(`ABR_UOP_LFSR`) before the first masked CBD op. `abr_mlkem_rand_modq`
registers its output, so the mapped mask lags the PRNG word by one cycle.

## Mask distribution

`abr_mlkem_rand_modq` maps a uniform K-bit word `R` to `r = (R * q) >> K` in
`[0, q)` at a fixed rate of one value per cycle per lane (rejection sampling
would be exactly uniform but needs a variable number of words). Every `r` is
reached by `floor(2^K / q)` or `ceil(2^K / q)` words, so `r` has statistical
distance `b(q - b) / (q * 2^K)` from uniform, `b = 2^K mod q`. With `K = 24`
(the default) this is 4.0e-5 (about 2^-14.6).

The probing checks use exactly uniform masks, so the first-order security of
the arithmetic shares is statistical. `check_rand_modq_distribution` in
`model/run_probing.py` enumerates all 2^24 words and computes, under the real
mapping, the exact statistical distance between the secret classes of every
glitch-extended B2A probe:

- The largest is 5.6e-5, for the stage-2 input of `a_s0_q` (which sees `x_s1_q`
  and `r0_q`). This is within the bound `2 * 4.0e-5`.
- The output share `a_s0` alone is within 2.8e-5 (1.4e-5 for weight 1665).
- A probe that sees several independent B2A outputs is within the sum of their
  distances. For example, the CBD coefficient sum is within 1.1e-4 per
  transaction with `eta = 2` and 1.7e-4 with `eta = 3`.

`K = 24` follows from the mask PRNG width. The CBD lanes need up to 24 B2A
conversions per cycle (four lanes of `2 * eta = 6` bits at `eta = 3`), and
24 x 24 = 576 bits, which is the PRNG width (the splitter uses the same 24-bit
mapping). At `eta = 2` two of each lane's six bits are zero padding in both
shares. Each extra bit of `K` halves these bounds, but needs 24 more PRNG bits
per cycle or fewer conversions per cycle.

## Verification

- `tb/`: self-checking VCS testbenches against FIPS 203 reference functions
  (`abr_mlkem_mask_tb_pkg.sv`). Plusargs: `+SEED=<n>`, `+DUMP=<file>`, and the
  negative controls `+MUTATE_EXPECTED`, `+MUTATE_ACTUAL`, `+DROP_OUTPUT`,
  `+INJECT_X` and `+INJECT_X +NO_ASSERT` (the injected X must then be caught
  by the scoreboard, with SVA disabled); each control must turn a pass into a
  fail. `+NO_ASSERT` on its own is not a negative control.
- `tb/tb_abr_mlkem_mask_prng.sv` is not self-checking for the keystream. It
  checks warm-up, `ready_o` and zeroize inline and ends with
  `INLINE CHECKS PASSED (keystream unchecked ...)`. The keystream is checked by
  `python3 model/trivium_ref.py --rtl-dump <dump>_a.txt --unroll <U>` (and
  `<dump>_b.txt`; `--unroll` defaults to the dump header). That model is
  checked against the eSTREAM test vectors. The
  `+MUTATE_ACTUAL` and `+DROP_OUTPUT` controls only corrupt the dump, so the
  `trivium_ref.py` step is what turns them into a fail.
- `tb/tb_abr_splitter.sv` checks every `abr_splitter` output word inline, with
  masks from the PRNG (`+SRC=prng`, default) or `$urandom` (`+SRC=fresh`), in
  ML-KEM and ML-DSA (`+MLDSA`) mode. `model/splitter_mask_check.py` checks the
  ML-KEM mask distribution: the exact statistical distance of the mask mapping,
  an exhaustive share-0 histogram (`+EXH +HIST=<file>`, `--hist`) and a trace
  (`+DUMP=<file>`, `--rtl-trace`).
- The benches end an inline failure with `$fatal`; run `simv` with
  `-exitstatus` so that it also returns a non-zero exit status. The Python
  checks exit non-zero on a failure.
- `model/`: register-level probing models (`maskmodel.py`, `gadgets.py`,
  `run_probing.py`), FIPS 203 interval/mask checks (`fips203_bounds.py`), and
  an RTL-trace-versus-model cross-check (`xcheck_rtl.py`). The cross-check
  works in one direction: it checks every modelled register against the RTL
  trace, but it does not find RTL registers or logic cones that the model
  lacks, so a structural review of the RTL against the model is still needed.
- Probing scope: every masked gadget is checked with glitch-extended probes.
  Transition-extended probes are checked for the equality accumulator
  (multi-beat unroll), the key selector, and two consecutive transactions of
  the B2A, CBD lane and interval lane (`--suite txn2`; `--suite quick` runs the
  small exact cases). A transition probe sees two consecutive values of one
  register, so two transactions cover every register of these feed-forward
  gadgets. The second transaction has independent randomness and input
  sharings, and its public parameters (B2A weight, CBD/MSG mode, interval
  bounds) may differ from the first. The B2A and the CBD lane register every
  cycle, so a bubble re-processes the held input sharing with fresh
  randomness; this held-sharing case is also checked for both. In the
  ciphertext check, a bubble instead feeds the interval lanes the public
  sharing (0, 0); this case is not modelled and relies on every lane and
  cell register being free-running, so that each bubble overwrites every
  stage with a fresh resharing. The B2A is checked exactly for q = 7, 13
  and 61, the CBD lane exactly for q = 7 with eta = 1, and all three by
  Monte Carlo, including q = 3329. A
  stuck-randomness control (the second transaction reuses the randomness of
  the first) must leak with transition probes; for the B2A and the CBD lane
  it also passes without them, so the leak comes from the transitions. The
  model checks the RTL structure with exactly uniform randomness, not a
  netlist.
- The share-1 gate in front of the recombining XOR in `abr_sampler_top.sv`
  is not part of the probing model. Its assertions
  (`MaskedCbdNoRecombine_A`, `MaskedCbdS1ClearOnExit_A`, and for shared
  digests `KrNoRecombine_A`, `KrS1ClearOnEntry_A`, `KrS1ClearOnExit_A`,
  `KrS1OutGated_A`) check it in every UVM test, and
  `ML_KEM_cbd_zeroize_test` zeroizes during masked CBD ops, including in
  cycles in which share 1 of the Keccak state is valid, so that the abort
  path is exercised (cover `MaskedCbdLiveAbort_C`). With
  `MASKING_EN = 1` and `SHA3_MASKING_EN = 1` it also zeroizes encapsulation,
  decapsulation and keygen-decapsulation while a shared digest is valid
  (cover `KrLiveAbort_C`).

```bash
export ADAMSBRIDGE_ROOT=<repo>
export ABR_PRIM_ROOT=$ADAMSBRIDGE_ROOT/src/abr_prim_generic ABR_PRIM_MODULE_PREFIX=abr_prim_generic
vcs -full64 -sverilog -assert svaext +define+ABR_ASSERT_ON -timescale=1ns/1ps \
    -f $ADAMSBRIDGE_ROOT/src/mlkem_masking/config/abr_mlkem_masking_tb.vf \
    -top tb_abr_mlkem_masked_interval
./simv -exitstatus +SEED=1
./simv -exitstatus +SEED=7 +DUMP=dump.txt && python3 model/xcheck_rtl.py interval dump.txt
# CBD lane: -top tb_abr_mlkem_masked_cbd and xcheck_rtl.py cbd; for eta = 3
#   also -pvalue+tb_abr_mlkem_masked_cbd.ETA=3, and for the padded eta = 2
#   input of the sampler's bank add -pvalue+tb_abr_mlkem_masked_cbd.PAD_ETA2=1
python3 model/run_probing.py --suite quick
python3 model/run_probing.py --suite txn2
```
