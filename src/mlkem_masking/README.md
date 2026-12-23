# Adams-Bridge mask PRNG

Mask randomness for the arithmetic-share splitters (`MASKING_EN = 1`).

| Module | Function |
|---|---|
| `rtl/abr_mlkem_mask_prng.sv` | Mask PRNG: Trivium unrolled `OUT_W` steps per cycle, seeded per operation |

Integration (outside this directory): `abr_top.sv` instantiates the mask PRNG
and drives the `abr_splitter` masks from it; `abr_ctrl.sv` latches the mask
PRNG seed. See
[Masking Seed Chain](../../docs/AdamsBridgeIntegrationSpecification.md#masking-seed-chain)
in the Integration Specification.

## Verification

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
  (`+DUMP=<file>`, `--rtl-trace`). The controls `+MUTATE_ACTUAL`,
  `+MUTATE_EXPECTED`, `+DROP_OUTPUT` and `+INJECT_X` must turn a pass into a
  fail.
- The benches end an inline failure with `$fatal`; run `simv` with
  `-exitstatus` so that it also returns a non-zero exit status. The Python
  checks exit non-zero on a failure.

```bash
export ADAMSBRIDGE_ROOT=<repo>
vcs -full64 -sverilog -assert svaext +define+ABR_ASSERT_ON -timescale=1ns/1ps \
    -f $ADAMSBRIDGE_ROOT/src/mlkem_masking/config/abr_mlkem_prng_tb.vf \
    -top tb_abr_mlkem_mask_prng
./simv -exitstatus +SEED=1 +DUMP=prng
python3 model/trivium_ref.py --rtl-dump prng_a.txt --unroll 384
python3 model/trivium_ref.py --rtl-dump prng_b.txt --unroll 384
vcs -full64 -sverilog -assert svaext +define+ABR_ASSERT_ON -timescale=1ns/1ps \
    -f $ADAMSBRIDGE_ROOT/src/mlkem_masking/config/abr_splitter_tb.vf \
    -top tb_abr_splitter
./simv -exitstatus +SEED=1 +N=4096 +DUMP=trace.txt
python3 model/splitter_mask_check.py --rtl-trace trace.txt --min-rows 16000
```
