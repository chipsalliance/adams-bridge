![OCP Logo](./images/OCP_logo.png)

<p style="text-align: center;">Adam's Bridge Hardware Specification</p>

<p style="text-align: center;">Version 3.0</p>

<div style="page-break-after: always"></div>

# Scope

This document defines technical specifications for a Adam's Bridge Post-Quantum Cryptography (PQC ML-DSA and ML-KEM) subsystem used in the Open Compute Project (OCP). This document shall comprise the Adam's Bridge technical specification.

# Overview

This document provides definitions and requirements for a Adam's Bridge Post-Quantum Cryptography (PQC ML-DSA and ML-KEM) subsystem. The document then relates these definitions to existing technologies, enabling device and platform vendors to better understand those technologies in trusted computing terms.

# Introduction

The advent of quantum computers poses a serious challenge to the security of cloud infrastructures and services, as they can potentially break the existing public-key cryptosystems, such as RSA and elliptic curve cryptography (ECC). Even though the gap between today’s quantum computers and the threats they pose to current public-key cryptography is large, the cloud landscape should act proactively and initiate the transition to the post-quantum era as early as possible. To comply with that, the U.S. government issued a National Security Memorandum in May 2022 that mandated federal agencies to migrate to PQC by 2035 \[1\]. 

The long-term security of cloud computing against quantum attacks depends on developing lattice-based cryptosystems, which are among the most promising PQC algorithms that are believed to be hard for both classical and quantum computers. The American National Institute of Standards and Technology (NIST) recognized this and selected CRYSTALS-KYBER (ML-KEM) \[2\] and CRYSTALS-Dilithium (ML-DSA) \[3\], two lattice-based algorithms, as standards for post-quantum key-establishment and digital signatures, respectively, in July 2022\. These cryptosystems are constructed on the hardness of the module learning-with-errors problem (M-LWE) in module lattices. 

To transition to PQC, we must develop hybrid cryptosystems to maintain industry or government regulations, while PQC updates will be applied thoroughly. Therefore, classical cryptosystems, e.g. ECC, cannot be eliminated even if PQC will significantly be developed.

Adam’s bridge was a mythological structure that existed to cross the formidable gulf that existed between two land masses. Asymmetric cryptography to post quantum is a similar formidable gap that exists in the world of cryptography and Adam’s bridge is the work undertaken to bridge the gap by building post quantum cryptographic accelerators.

This document shares the architectural characteristics of the proposed post-quantum Adams Bridge implementation. The proposed work divides the operations in the algorithms into multiple stages and executes them using pipelined processing architecture. An optimized cascading method is used within each stage and fine-tune each module individually to exploit multi-levels of parallelism to accelerate post-quantum Dilithium computation on hardware platforms to address performance and complexity challenges of PQC implementation. The proposed architecture uses various optimization techniques, including multi-levels of parallelism, designing reconfigurable cores, and implementing interleaved and pipelined architecture achieving significant speedup while maintaining high security and scalability. This work can facilitate the adoption and deployment of PQC in cloud computing and enhance the security and efficiency of cloud services and applications in the post-quantum era.

# Documentation

For the Adams Bridge V2.0 architecture and evaluation, see "Adams Bridge (V2.0) Accelerator: Bridging the Post-Quantum Transition" \[4\].

The project contains comprehensive documentation of all submodules for ML-DSA and ML-KEM:

- [ML-DSA Documentation](./AdamsBridge_MLDSA.md)
- [ML-KEM Documentation](./AdamsBridge_MLKEM.md)
- [Side-Channel Analysis countermeasures](./AdamsBridgeSCA.md)

# Parameter set selection

The core implements every NIST parameter set of both algorithms: ML-DSA-44, -65
and -87 (FIPS 204 Table 1) and ML-KEM-512, -768 and -1024 (FIPS 203 Table 2).
The set is selected at run time, per algorithm, through a two-bit field in the
control register.

| field | 00 | 01 | 10 | 11 |
|---|---|---|---|---|
| `MLDSA_CTRL.PARAM_SET` | ML-DSA-87 (cat 5) | ML-DSA-44 (cat 2) | ML-DSA-65 (cat 3) | reserved |
| `MLKEM_CTRL.PARAM_SET` | ML-KEM-1024 (cat 5) | ML-KEM-512 (cat 1) | ML-KEM-768 (cat 3) | reserved |

**Backward compatibility.** `PARAM_SET` occupies bits that were previously
reserved, and its reset value `2'b00` selects the category 5 sets. No other
control or status field changed, and no reset value anywhere changed. A driver
written against the category-5-only core therefore runs unmodified on this core
and gets bit-identical results and the same cycle counts. This is the reason
category 5 was given encoding `2'b00` rather than a more natural ordering such
as `44 = 00`.

Hardware latches `PARAM_SET` when a command starts and holds it for the whole
operation, so it cannot be changed mid-operation. Issuing a command with the
reserved encoding sets `<ALG>_STATUS.ERROR` and the command does not run; a
write of the reserved encoding with no command is ignored. There is no
build-time configuration: `PARAM_SET` is the only selector, and the logic for
every implemented set is always elaborated.

**Selecting the set before an aperture access.** The `MLDSA_PUBKEY`,
`MLDSA_PRIVKEY_IN`, `MLDSA_PRIVKEY_OUT`, `MLDSA_SIGNATURE`, `MLKEM_ENCAPS_KEY`,
`MLKEM_DECAPS_KEY` and `MLKEM_CIPHERTEXT` apertures are laid out by the
parameter set: the public and private key lengths, the z and h bases inside
the signature, the t-hat and rho split of the encapsulation key, the
decapsulation key layout and the c1 and c2 split of the ciphertext all depend
on it. A write of `PARAM_SET` with the
command field zero, while `<ALG>_STATUS.READY` is set, selects the set for
these apertures without starting an operation if that set is implemented; the
last accepted write wins, including a write of `2'b00` back to category 5. A
write of an encoding that is not implemented is ignored and leaves the
selection unchanged. The selection cannot change
while a generated private key is readable: `MLDSA_PRIVKEY_OUT` and
`MLKEM_DECAPS_KEY` unlock only when a keygen completes, `READY` then stays
clear until a zeroize, and the zeroize locks them again.
Before writing one of these
apertures, software selects the set it is about to run. Zeroize and reset
return the selection to category 5, so a driver that only uses category 5 needs
no extra write.

**Key vault paths.** When Adams Bridge is built with `CALIPTRA`, the key
vault paths are supported only at ML-DSA-87 and ML-KEM-1024. An ML-DSA-44 or
ML-DSA-65 command sets `MLDSA_STATUS.ERROR` and does not run if a key vault
seed was read through `kv_mldsa_seed_rd_ctrl`; PCR_SIGN is likewise limited to
ML-DSA-87. An ML-KEM-512 or ML-KEM-768 command sets `MLKEM_STATUS.ERROR` and
does not run if a key vault seed was read through `kv_mlkem_seed_rd_ctrl`, or
if an encapsulation or decapsulation routes its shared key to the key vault
through `kv_mlkem_sharedkey_wr_ctrl`. The shared key is never written to the
key vault at those sets.

## Constant-time sampling at every parameter set

Rejection sampling is the one place where a parameter change can turn a
constant-time unit into a data-dependent one, because the acceptance
probability is a function of the parameter. Every sampling unit was re-derived
at the new sets rather than reused.

| unit | what it samples | secret? | acceptance probability | constant time because |
|---|---|---|---|---|
| `rej_sampler` (ExpandA) | matrix **A** / **Â** | no - derived from public rho | ML-DSA 8380417/2^23, ML-KEM 3329/4096; identical at every set | length may vary; the input and the output are public |
| `sample_in_ball` | challenge **c** | no - derived from the public c-tilde | (i + 1)/256 for position i = 256 - tau ... 255, so at least 218/256, 208/256 and 197/256 at tau = 39/49/60 | `tau_i` is a runtime input; rejection is on public data |
| `exp_mask` (ExpandMask) | mask **y** | **yes** | no rejection at all | fixed length by construction at gamma1 = 2^17 and 2^19 |
| `cbd_sampler` | **s**, **e**, **r** | **yes** | no rejection at all | fixed length by construction at eta1 = 2 and 3 |
| `rej_bounded` (ExpandS) | **s1**, **s2** | **yes** | 15/16 at eta = 2, 9/16 at eta = 4 | sized separately per eta - see below |

The lower acceptance probability at `eta = 4` (ML-DSA-65 key generation) is
compensated by three mechanisms, each sized from that probability:

1. **Supply margin** - `REJB_NUM_SAMPLERS_ETA4 = 20` lanes instead of 8, so the
   bank delivers 11.25 accepts per clock against the fixed 4-coefficient sink.
   This keeps the drain demand-limited rather than supply-limited.
2. **Masked-Keccak hold** - `REJB_MASKED_KECCAK_HOLD_ETA4 = 85` instead of 59,
   so the second masked permutation is never waited on mid-stream.
3. **Constant observable length** - `REJB_ETA4_FIXED_LEN = 479`. The activation
   is held in `ABR_SAMPLER_PAD` until a compile-time constant number of cycles
   has elapsed, which absorbs the rare polynomial whose accepts need a third
   Keccak state (worst case 393 cycles). Only a polynomial that needs a fourth
   state can exceed the pad, with probability 2^-140.2 per ML-DSA-65 key
   generation.

The pad is gated by `mldsa_eta4_i`, so it is never entered at `eta = 2` and the
timing of the other parameter sets is unchanged. The full derivation, including
the sizing tables and why deepening the PISO does **not** close the residual, is
in `docs/AdamsBridge_MLDSA.md`.

**Scope of the claim.** The pad equalises `sampler_busy_o`, which is what the
sequencer and everything outside Adams-Bridge observe. It does not equalise the
internal activity trace. A cycle model of the drain puts the chance that an
`eta = 4` polynomial's sample-memory writes differ from the common trace at about
3.7e-4: mostly a one-cycle shift, when the first beat after the hold, or a later
sparse beat, leaves the sample buffer short of four entries, and in about 1 in
64 700 polynomials an extra masked Keccak permutation for a third state. The
unchanged `eta = 2` path has the same one-cycle cases, at about 5.9e-5 per
polynomial, and without a pad they lengthen its observable activation by one
cycle. These effects depend only on which half bytes were rejected, not on the
accepted coefficient values, and the randomized regression is too small to
contain one. They are a power and EM difference rather than an architectural
timing one on the padded path, and they are recorded here so that they stay in
scope for the side-channel review rather than being assumed away.
`docs/AdamsBridge_MLDSA.md` derives them and discusses how they could be
removed.

The same audit applies to the 4-coefficient datapath: every new path keeps
`COEFF_PER_CLK = 4` at the memory interface. The eta = 4 RejBounded bank
presents 20 lanes to an `abr_sample_buffer` with `NUM_RD = 4`, the eta1 = 3 CBD
path keeps `CBD_NUM_SAMPLERS = CBD_VLD_SAMPLES = COEFF_PER_CLK`, and the
gamma1 = 2^17 ExpandMask path keeps `EXP_NUM_SAMPLERS = 4` and narrows the
sample from 20 to 18 bits rather than changing the rate.

# Memory requirement

The following table shows the required memory instances for Adam's Bridge:

| Instance            | Depth | Data Width | Strobe Width |
| --------------------| ----- | ---------- | ------------ |
| abr_sk_mem_bank0    | 596   | 32         |              |
| abr_sk_mem_bank1    | 596   | 32         |              |
| abr_w1_mem          | 512   | 4          |              |
| abr_mem_inst0_bank0 | 800   | 96         |              |
| abr_mem_inst0_bank1 | 800   | 96         |              |
| abr_mem_inst1       | 64    | 96         |              |
| abr_mem_inst2       | 1536  | 96         |              |
| abr_sig_z_mem       | 224   | 160        | 20           |
| abr_pk_mem          | 64    | 320        | 40           |

All memories are modeled as 1 read 1 write port RAMs with a flopped read data.
See abr_1r1w_ram.sv and abr_1r1w_be_ram.sv for examples.
The `abr_top` parameter `SRAM_LATENCY` (default 1) sets the read latency in clock cycles; the reference wrapper `abr_mem_top.sv` adds `SRAM_LATENCY - 1` read-data pipeline stages to model it.
Strobe width is the number of byte-enable strobe signals (data width / 8); each strobe enables 8 bits. All strobed memories are byte enabled in the design.

## Masking-protected memory (MASKING_EN = 1)

When the top-level `MASKING_EN` parameter is set to 1, four additional SRAM instances are generated to hold the second share of all masked operands. These mirror the dimensions of the corresponding regular memory instances:

| Instance                   | Depth | Data Width | Strobe Width |
| -------------------------- | ----- | ---------- | ------------ |
| abr_mem_inst0_bank0_masked | 800   | 96         |              |
| abr_mem_inst0_bank1_masked | 800   | 96         |              |
| abr_mem_inst1_masked       | 64    | 96         |              |
| abr_mem_inst2_masked       | 1536  | 96         |              |

Regular and masked SRAMs together carry the two-share representation of each coefficient: the regular memory holds `share0` (uniform random) and the masked memory holds `share1` where `share0 + share1 = data`. When `MASKING_EN = 0` the masked instances are not instantiated and their interface read data is tied to zero.

# Zeroize

The ZEROIZE bit in the control register clears all internal data-path registers that hold or have held secret-derived values. This prevents residual sensitive data from leaking through side-channel analysis or from being consumed by a subsequent operation.

Firmware must issue zeroize:
- After every completed operation, before starting the next command.
- After any error or aborted operation, before re-issuing a command or reading results.

Hardware behavior:
- Zeroize takes the highest priority after reset.
- The ZEROIZE control-register field is a pulse command: firmware writes a 1; the register auto-clears after one clock cycle. However, the hardware zeroize operation itself takes multiple cycles because on-chip SRAM is scrubbed one address per cycle. Firmware must poll the STATUS register and wait for ready before issuing the next command.
- After zeroize completes, the STATUS register returns to ready, and the engine accepts a new command.

# Area Results

The following table shows the `abr_top` area of Adams Bridge (ML-DSA-87 + ML-KEM-1024) in gate count, split into standard-cell logic and SRAM. ABR 2.x is included for comparison.

| Configuration                                              | Std cell [GE] | SRAM [GE] | Total [GE] |
| ---------------------------------------------------------- | ------------: | --------: | ---------: |
| ABR 2.x                                                    |     2,389,140 |   587,724 |  2,976,864 |
| ABR 3.0, `MASKING_EN = 0`, `SHA3_MASKING_EN = 0`           |       428,497 |   481,105 |    909,602 |
| ABR 3.0, `MASKING_EN = 1`, `SHA3_MASKING_EN = 0`           |       554,624 |   749,814 |  1,304,438 |
| ABR 3.0, `MASKING_EN = 1`, `SHA3_MASKING_EN = 1` (default) |       648,230 |   749,814 |  1,398,044 |

- `MASKING_EN = 1` adds the four `_masked` SRAM instances (see [Memory requirement](#memory-requirement)) and the second NTT engine.
- `SHA3_MASKING_EN = 1` adds the two-share masked Keccak; it does not change the SRAM requirement.

Physical area at 5nm is available for the core-masking configuration (`MASKING_EN = 1`, `SHA3_MASKING_EN = 0`): `abr_top` standard-cell logic occupies 12,387 µm² and the SRAMs occupy an additional 33,500 µm², for a total Adams Bridge area of approximately 45,900 µm² (0.0459 mm²).

For per-algorithm performance breakdowns, see the Performance and Area Results sections in [AdamsBridge\_MLDSA.md](AdamsBridge_MLDSA.md) and [AdamsBridge\_MLKEM.md](AdamsBridge_MLKEM.md).

# Technology-Specific Primitive Instantiation

Adams Bridge uses redundant logic to counteract Fault Injection (FI) and Side Channel Analysis (SCA). In particular, the Domain-Oriented Masking (DOM) datapath relies on primitive cells (buffers, enabled flops, XOR gates) whose logic must **not** be optimized, merged, or reordered by synthesis, otherwise the masking guarantees are broken. This logic is built from generic primitive modules that act as placeholders, instantiated only through abstract prim wrappers (`abr_prim_buf`, `abr_prim_flop`, `abr_prim_flop_en`, `abr_prim_xor2`) so that no design or wrapper RTL needs to be edited to retarget a technology.

For the environment variables, build-time macros, and worked examples needed to replace these generic primitives with technology-specific cells (including how this interacts with a Caliptra-integrated build), see [AdamsBridgeIntegrationSpecification.md](AdamsBridgeIntegrationSpecification.md).

# References:

[1] The White House, "National Security Memorandum on Promoting United States Leadership in Quantum Computing While Mitigating Risks to Vulnerable Cryptographic Systems," 2022. [Online]. Available: [White House](https://www.whitehouse.gov/briefing-room/statements-releases/2022/05/04/national-security-memorandum-on-promoting-united-states-leadership-in-quantum-computing-while-mitigating-risks-to-vulnerable-cryptographic-systems/).

[2] NIST, "FIPS 203 Module-Lattice-Based Key-Encapsulation Mechanism Standard," August 13, 2024.

[3] NIST, "FIPS 204 Module-Lattice-Based Digital Signature Standard," August 13, 2024.

[4] Mojtaba Bisheh-Niasar, Emre Karabulut, Kiran Upadhyayula, Michael Norris, and Bharat Pillilli, "Adams Bridge (V2.0) Accelerator: Bridging the Post-Quantum Transition," IACR Cryptology ePrint Archive, Report 2026/256, 2026. [Online]. Available: https://eprint.iacr.org/2026/256.
