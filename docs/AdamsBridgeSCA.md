![OCP Logo](./images/OCP_logo.png)

<p style="text-align: center;">Side-Channel Countermeasures for Adams Bridge Accelerator</p>

<p style="text-align: center;">Version 3.0</p>

<div style="page-break-after: always"></div>


See NIST FIPS 204 (Module-Lattice-Based Digital Signature Algorithm, ML-DSA) and NIST FIPS 203 (Module-Lattice-Based Key-Encapsulation Mechanism, ML-KEM) for the pseudocode and notation.

# Threat Model for Securing Adams Bridge Against Side-Channel Attacks

## Introduction

This document outlines the side-channel threat model and countermeasures for the hardware implementations of the post-quantum cryptography (PQC) algorithms ML-DSA and ML-KEM in Adams Bridge. The model identifies sensitive assets requiring protection and distinguishes timing side-channel attacks from other physical side-channel attacks, such as power, electromagnetic (EM), and acoustic attacks. The document also presents experimental results evaluating the effectiveness of the implemented side-channel countermeasures.

## Attack Vectors

### Profiled Attacks

**Definition**: Attacks where the adversary constructs a leakage profile of a device before attacking the target device. These attacks consist of two phases: profiling and attacking.

During the profiling phase, the adversary has physical access to an identical or representative device and can configure it with known keys or secret values to capture side-channel traces. The collected measurements are used to construct statistical templates or train machine learning models corresponding to known secret keys or intermediate values.

During the attack phase, the adversary captures one or more side-channel traces from the target device. The captured traces are analyzed using the pre-constructed leakage profiles to infer unknown secret values.

**Targets**: Extraction of secret keys, secret seeds, or other sensitive values by comparing the observed behavior with pre-constructed leakage profiles.

### Non-Profiled Attacks

**Definition**: Attacks where the adversary attempts to recover sensitive information without relying on pre-constructed leakage profiles. The threat model assumes that the adversary may have detailed knowledge of the target implementation, potentially even having access to the register-transfer level (RTL) design.

Depending on the target operation and leakage characteristics, non-profiled attacks may exploit multiple traces or a single trace. In conventional Correlation Power Analysis (CPA), measurements collected across multiple executions are statistically analyzed to identify correlations with hypothesized intermediate values. Horizontal side-channel analysis, on the other hand, exploits repeated computations and data-dependent leakage within a single trace.

**Targets**: Secret keys, secret seeds, secret messages, shared secrets, and sensitive intermediate values.

**Note**: *Increasing the number of observations in statistical side-channel attacks can reduce the impact of measurement noise and improve attack effectiveness. Therefore, countermeasures should address exploitable data-dependent leakage rather than relying solely on measurement noise.*

**Note**: *ML-DSA supports two signing modes: deterministic and hedged signing. In deterministic signing, the same secret key and message result in the same signing seed (ρ′′), allowing repeated observations of sensitive intermediate values. In hedged signing, fresh randomness is incorporated into the derivation of ρ′′ for each signature, reducing the effectiveness of attacks that rely on repeated observations of identical intermediate values. However, fresh randomness does not eliminate all side-channel attack vectors, including single-trace attacks. Adams Bridge supports both signing modes. Since Caliptra integrates Adams Bridge and uses deterministic signing, this threat model focuses on deterministic ML-DSA signing.*

## Private and Secret Values

### Secret Keys

All secret keys and their sensitive components must be protected against non-profiled side-channel attacks.

### Private Values

Private values include intermediate variables that can provide information about the secret keys if recovered. Although private values are not always secret, their recovery can reveal significant information about the secret keys.

## Threat Coverage

**In Scope:**

- Non-profiled side-channel attacks, including multi-trace, single-trace, and horizontal side-channel attacks.
- Timing and physical side-channel attacks targeting secret or private values.
- ML-DSA key generation and signature generation.
- ML-KEM key generation, encapsulation, and decapsulation, subject to the defined decapsulation-key usage model.

**Out of Scope:**

- Profiled side-channel attacks.
- ML-DSA signature verification, under the assumption that the public key, signature, and message are public.
- Multi-query chosen-ciphertext side-channel attacks requiring repeated decapsulation under the same decapsulation key, as described in the ML-KEM decapsulation usage model.
- Data-dependent side-channel leakage associated solely with public values that does not reveal secret or sensitive private information.

### Physical Side-Channel Attacks

**Types Covered**: Non-profiled power analysis, EM analysis, and acoustic analysis.

**Scope**: All operations involving secret or private values during ML-DSA key generation and signature generation, and ML-KEM key generation, encapsulation, and decapsulation.

**Countermeasures**: Masking and shuffling techniques to mitigate data-dependent physical side-channel leakage during sensitive cryptographic operations.

### Timing Side-Channel Attacks

**Scope**: All operations involved in ML-DSA key generation and signature generation, and ML-KEM key generation, encapsulation, and decapsulation.

**Objective**: Prevent timing variations in externally visible events that could reveal secret or private values.

**Approach**: Implement constant-time execution for operations involving secret or private values, while allowing variable-time execution for operations whose timing depends only on public information. Any algorithm-specific timing variations must be evaluated to determine whether they reveal sensitive information.

## ML-DSA Side-Channel Countermeasures

### Key Generation

#### Timing Side-Channel Attack Mitigation

ML-DSA key generation processes a secret input seed to generate the public and secret key pair. The execution time of operations involving secret seeds, secret key components, and sensitive intermediate values must be independent of these values.

Operations involving only public values may have variable execution times, provided that their timing behavior does not reveal information about secret or private values.

#### Physical Side-Channel Attack Mitigation

ML-DSA key generation involves several sensitive operations, including secret seed expansion, secret polynomial sampling, polynomial transformations, and polynomial arithmetic.

Although conventional multi-trace CPA typically requires repeated operations involving a fixed secret and varying known inputs, changing the input seed during key generation also changes the derived secret values. This limits the applicability of conventional fixed-secret CPA.

However, key generation remains vulnerable to other non-profiled side-channel attacks, including single-trace and horizontal attacks. Repeated executions with the same secret seed may also reduce the impact of measurement noise.

Masking countermeasures are used to protect sensitive polynomial transformations and arithmetic operations during key generation.

### Signature Generation

As described in the attack vectors section, this threat model focuses on deterministic ML-DSA signing, which is used by Caliptra.

#### Timing Side-Channel Attack Mitigation

Signature generation involves several operations that process secret key components and sensitive intermediate values. Operations involving these values must be designed to prevent secret-dependent timing leakage.

The ML-DSA signature generation algorithm includes validity checks that may cause the signing procedure to repeat. Consequently, the overall execution time of signature generation may vary depending on the number of signing attempts.

##### Validity Checks

The following validity checks are described in FIPS 204, Algorithm 7 (ML-DSA.Sign_internal).

**First Validity Check**: This check involves the polynomial vectors `z` and `r0`. The implementation must prevent coefficient-dependent timing variations during the evaluation of these values.

Rejected signatures must not be returned or written to locations accessible by firmware.

**Second Validity Check**: This check involves the polynomial product `c·t0` and the number of nonzero coefficients in the hint vector.

To prevent coefficient-wise timing leakage from `c·t0`, the implementation performs a full coefficient check rather than terminating immediately when an invalid coefficient is detected.

Although full coefficient checks prevent early termination from revealing the location of invalid coefficients, the overall number of signing attempts may remain externally observable. The security implications of this timing variation must be considered separately.

#### Physical Side-Channel Attack Mitigation

Signature generation is vulnerable to non-profiled side-channel attacks because an adversary may observe multiple signing operations performed with the same secret key and different messages.

The primary sensitive computations include:

- Derivation of the secret signing seed.
- Generation of the secret masking vector (`y`).
- Polynomial multiplication involving the public matrix `A` and the secret vector `y`.
- Polynomial multiplication involving the challenge polynomial `c` and secret key components (`s1`, `s2`, and `t0`).
- Polynomial transformations, additions, and subtractions involving sensitive values.
- Norm checks involving sensitive polynomial coefficients.

Masking countermeasures are used to mitigate data-dependent leakage during sensitive polynomial computations.

The protection of signature generation is not limited to operations involving a public value and a secret value. Operations involving only secret or private values must also be considered, particularly against single-trace and horizontal side-channel attacks.

### Signature Verification

Signature verification is excluded from this threat model under the assumption that the public key, signature, and message are public.

## ML-KEM Side-Channel Countermeasures

### Key Generation

#### Timing Side-Channel Attack Mitigation

ML-KEM key generation processes secret input seeds to generate the encapsulation and decapsulation key pair.

Operations involving secret seeds, secret and error polynomial vectors, and sensitive intermediate values must be designed to prevent secret-dependent timing variations.

Operations involving only public values may have variable execution times, provided that their timing behavior does not reveal information about secret or private values.

#### Physical Side-Channel Attack Mitigation

ML-KEM key generation involves sensitive operations, including secret seed expansion, secret and error polynomial sampling, polynomial transformations, and polynomial arithmetic.

As with ML-DSA key generation, changing the input seed changes the derived secret values, limiting the applicability of conventional fixed-secret CPA.

However, this does not eliminate other non-profiled side-channel attack vectors, including single-trace and horizontal attacks.

Masking countermeasures are used to protect sensitive polynomial transformations and arithmetic operations during key generation.

### Encapsulation

#### Timing Side-Channel Attack Mitigation

ML-KEM encapsulation processes a secret random message (`m`) and derives the shared secret (`K`) and encryption randomness (`r`).

Operations involving these values and their sensitive intermediate values must be designed to prevent secret-dependent timing variations.

#### Physical Side-Channel Attack Mitigation

Although ML-KEM encapsulation uses a public encapsulation key and does not process a long-term secret key, it processes sensitive values whose recovery may compromise the confidentiality of the shared secret.

The primary sensitive computations include:

- Derivation of the shared secret and encryption randomness.
- Generation of ephemeral secret and error polynomials.
- Polynomial multiplication involving public and secret polynomial values.
- Polynomial transformations and additions involving sensitive values.

Masking countermeasures are used to protect sensitive polynomial computations during encapsulation.

Although fresh secret randomness is used for each encapsulation, single-trace and horizontal side-channel attacks remain within the scope of this threat model.

### Decapsulation

#### Decapsulation Usage Model

The ML-KEM side-channel countermeasures assume the ephemeral decapsulation-key usage model defined in [AdamsBridge_MLKEM.md — Usage Model Restriction: Decapsulation Key Reuse](./AdamsBridge_MLKEM.md#usage-model-restriction-decapsulation-key-reuse). This also applies with the [ML-KEM decapsulation masking](#ml-kem-decapsulation-masking) enabled: first-order masking of the re-encryption check raises the cost of multi-query attacks but does not remove them.

Multi-query chosen-ciphertext side-channel attacks requiring repeated decapsulation operations under the same decapsulation key are outside the scope of this threat model.

The decapsulation-key usage restrictions must be enforced by the integrator at the firmware or protocol level.

#### Timing Side-Channel Attack Mitigation

ML-KEM decapsulation processes the secret decapsulation key and the received ciphertext to derive the shared secret.

Operations involving the secret key, recovered secret message, shared secret, and sensitive intermediate values must be designed to prevent secret-dependent timing variations.

Externally visible timing behavior must not reveal information about sensitive values processed during decryption and re-encryption.

#### Physical Side-Channel Attack Mitigation

ML-KEM decapsulation involves computations where publicly observable ciphertext values interact with secret key components, as well as sensitive computations during decryption and re-encryption.

The primary sensitive computations include:

- Polynomial multiplication involving ciphertext values and secret key components.
- Polynomial transformations, additions, and subtractions involving sensitive values.
- Recovery of the secret message.
- Derivation of the shared secret and encryption randomness.
- Re-encryption of the recovered message and comparison of the result with the received ciphertext.
- Selection between the derived shared secret and the implicit-rejection key.

Masking countermeasures are used to protect sensitive polynomial computations during decapsulation. With `MASKING_EN = 1`, the decryption and re-encryption steps that process the recovered message are also masked; see [ML-KEM Decapsulation Masking](#ml-kem-decapsulation-masking).

The decapsulation-key usage model limits attack scenarios involving repeated observations under the same secret key. However, sensitive computations must also be protected against non-profiled attacks that do not require repeated decapsulation operations.

## Hardware-Level Side-Channel Countermeasures

Version 3.0 builds upon the side-channel countermeasures introduced in previous versions by extending the masking coverage of security-critical operations in both ML-DSA and ML-KEM. The enhanced architecture incorporates architectural-level masking for polynomial computations and masking of the Keccak permutation while maintaining hardware efficiency.

Due to hardware area and performance constraints, the implementation does not provide end-to-end masking across the entire cryptographic datapath. Instead, the design focuses on applying masking countermeasures to security-critical computations to mitigate exploitable side-channel leakage while maintaining practical hardware area and performance requirements.

### Polynomial Arithmetic

Version 3.0 employs architectural-level masking for polynomial computations by exploiting the linearity of polynomial transformations and arithmetic operations.

The following operations are protected using architectural-level masking:

- Number-Theoretic Transform (NTT).
- Inverse Number-Theoretic Transform (INTT).
- Point-wise Multiplication (PWM).
- Point-wise Addition (PWA).

Sensitive input polynomials are randomly split into two arithmetic shares before being stored in memory. Each share is processed independently through the existing arithmetic datapath. The parallel NTT units enable independent processing of the shares without introducing additional masking logic inside the arithmetic units.

The linearity of NTT and INTT, as well as PWM involving a public operand and PWA, allows the shares to remain separated throughout consecutive polynomial computations. Shares are recombined only when required by subsequent operations.

This architectural approach enables the reuse of the existing high-performance arithmetic datapath while minimizing the area and performance overhead associated with masking.

### Keccak

Keccak is used during ML-DSA and ML-KEM operations for secret seed expansion, randomness derivation, and shared secret generation.

When Keccak processes secret or private values, its internal state and intermediate computations may contain sensitive information.

Masking countermeasures are used to protect sensitive computations within the Keccak permutation.

The protection requirements also include sensitive data absorption, state initialization, and output processing. Masking the Keccak permutation alone does not guarantee the protection of sensitive values outside the masked computation.

### ML-KEM Decapsulation Masking

ML-KEM decapsulation decrypts the ciphertext, re-encrypts the recovered message `m'`, and compares the result with the received ciphertext (FIPS 203, Algorithm 18). The recovered message, the re-encryption randomness and the comparison result depend on the decapsulation key. Chosen-ciphertext side-channel attacks, such as plaintext-checking and decryption-failure oracles, target these values.

With `MASKING_EN = 1`, these values are kept in two shares by first-order masking gadgets (see [`src/mlkem_masking`](../src/mlkem_masking/README.md)):

- **Message decoding.** `m' = ByteEncode_1(Compress_1(w))` is computed from the arithmetic shares of `w` by masked interval comparisons and produces Boolean shares of `m'`.
- **Hashing.** The masked Keccak absorbs the shares of `m'` to compute `G`, and its outputs `K'` and `r` stay in shares. `J(z || c)` is also computed by the masked Keccak, so the implicit-rejection key `K̄` stays in shares.
- **Re-encryption sampling.** The masked Keccak expands the shares of `r`. Masked Boolean-to-arithmetic conversions perform CBD sampling and `Decompress_1(m')`, so the re-encryption polynomials enter the masked polynomial datapath as arithmetic shares.
- **Ciphertext comparison.** Masked interval comparisons check the re-encrypted ciphertext against the received ciphertext. The results are accumulated over every coefficient without early exit, and the comparison result stays in shares.
- **Key selection.** A masked selection chooses between `K'` and `K̄`. Only the selected key is recombined, at the output.
- **Mask randomness.** The gadgets register their share outputs and draw fresh randomness every cycle from a Trivium-based mask PRNG, seeded at the start of each operation.

The protection has the following limits:

- With `SHA3_MASKING_EN = 0`, the shares of `m'` are recombined at the input of `G`, so `G`, the re-encryption PRF and `J(z || c)` process unmasked data. Decapsulation as a whole is then not first-order protected.
- The decapsulation key is stored in memory unmasked, also when KEYGEN_DECAPS regenerates it from seeds. It is split into shares only when it enters the masked polynomial datapath or the masked Keccak.
- The masking is first order and relies on synthesis preserving the gadget structure; see [Synthesis Requirements](./AdamsBridgeIntegrationSpecification.md#synthesis-requirements).
- The decapsulation-key usage model still applies; see [Decapsulation Usage Model](#decapsulation-usage-model).

### Shuffling Countermeasures

Version 3.0 retains shuffling as a complementary side-channel countermeasure alongside architectural-level masking.

Shuffling randomizes the processing order of polynomial coefficients, reducing the temporal alignment of data-dependent leakage across repeated executions and increasing the difficulty of correlating side-channel measurements with specific intermediate values.

### Randomness Requirements

The effectiveness of masking and shuffling countermeasures depends on the quality of the randomness used during their execution. Masking requires fresh and independent randomness to generate and process masked shares, while shuffling requires randomness to randomize the execution order.

Pseudorandom number generators (PRNGs) must provide sufficient randomness to meet the requirements of these countermeasures.

The masking implementation must prevent:

- Unintended reuse of masking randomness.
- Correlation between masks used in different sensitive computations.
- Predictable masking randomness resulting from repeated initialization.
- Unintended recombination of masked shares during sensitive computations.

The generation, distribution, and consumption of masking randomness must be considered part of the side-channel security design.

### Summary of Operations Protected with Masking

| Hardware Operation | Countermeasure | Protection Objective |
| :--- | :--- | :--- |
| NTT | Masking | Protect sensitive polynomial transformations. |
| INTT | Masking | Protect sensitive inverse polynomial transformations. |
| PWM | Masking | Protect polynomial products involving secret or private values. |
| PWA | Masking | Protect polynomial additions involving secret or private values. |
| Keccak Permutation | Masking | Protect sensitive internal state and permutation computations. |
| ML-KEM message decoding (`Compress_1`) | Masking | Protect the recovered message during decryption. |
| ML-KEM CBD sampling and `Decompress_1` in re-encryption | Masking | Protect the polynomials derived from the recovered message and the re-encryption randomness. |
| ML-KEM ciphertext comparison | Masking | Protect the re-encryption check and its result. |
| ML-KEM key selection | Masking | Protect the choice between the derived shared secret and the implicit-rejection key. |

**Note**: *The protection of individual hardware operations does not guarantee the side-channel security of the complete cryptographic operation. Sensitive data transfers, memory accesses, transitions between protected operations, and the handling of masked shares must also be considered.*

### Security Enhancements in Version 3.0

Version 3.0 further strengthens side-channel protection by extending masking coverage across sensitive polynomial computations and refining the masking architecture.

| Operation | Security Enhancement |
| :--- | :--- |
| INTT | Extended masking coverage across all transform stages |
| Boolean-to-arithmetic (B2A) conversion | Elimination of the conversion through architectural-level masking |
| ML-DSA PWA (`y + cs1`) | Masked computation |
| ML-KEM decapsulation PWM | Masked computation involving secret polynomial values |
| Keccak permutation | Masked internal state and permutation computations |

# Side-Channel Evaluation of ML-DSA and ML-KEM

This section presents the side-channel evaluation of the ML-DSA and ML-KEM hardware implementations in Adams Bridge Version 3.0 using Test Vector Leakage Assessment (TVLA).

The evaluation focuses on assessing the effectiveness of the masking countermeasures in mitigating first-order side-channel leakage during security-critical computations.

## Experimental Setup

Measurements are performed on the CW310 Bergen board, which is specifically designed for side-channel analysis and equipped with a Kintex-7 XC7K410T field-programmable gate array (FPGA). This board variant facilitates high-fidelity side-channel measurements and exposes the voltage drop across an onboard shunt resistor through a dedicated SMA connector.

The FPGA operates at 10 MHz to improve cycle-level visibility and facilitate leakage detection. This operating frequency is deliberately selected to enable a sensitive evaluation of the masking countermeasures. Power traces are captured using a PicoScope 6424E oscilloscope at a sampling rate of 156.25 MS/s.

| Parameter | Configuration |
| --- | --- |
| Target | CW310 Bergen |
| FPGA | Xilinx Kintex-7 XC7K410T |
| Power measurement | Onboard shunt resistor via dedicated SMA connector |
| Oscilloscope | PicoScope 6424E |
| FPGA frequency | 10 MHz |
| Sampling rate | 156.25 MS/s |

## TVLA Methodology

TVLA is a widely used statistical methodology for detecting side-channel leakage and evaluating the effectiveness of side-channel countermeasures. First-order fixed-versus-random TVLA uses Welch's t-test to identify statistically significant differences between two populations of power traces acquired with fixed and randomized test inputs.

An absolute t-score exceeding 4.5 indicates potential first-order side-channel leakage, while t-scores remaining within the ±4.5 thresholds indicate that no statistically significant first-order leakage is detected under the evaluated test conditions.

In this work, we employ first-order fixed-versus-random TVLA to evaluate the side-channel leakage of ML-DSA and ML-KEM and assess the effectiveness of the extended masking countermeasures introduced in Adams Bridge Version 3.0.

The masking-disabled and masking-enabled configurations differ in the activation of the masking countermeasures. Shuffling remains enabled in both configurations.

### TVLA Test Configurations

The fixed-versus-random input configurations used in the
TVLA experiments are summarized below. Randomness used for
masking is independent of the fixed-versus-random input
selection.

#### ML-DSA Key Generation and Signature Generation

| Parameter | Fixed Group | Random Group |
| --- | --- | --- |
| Seed | Fixed | Random |
| Message | Fixed | Fixed |
| Entropy | Random | Random |

#### ML-KEM Encapsulation

| Parameter | Fixed Group | Random Group |
| --- | --- | --- |
| Message | Fixed | Random |
| Encapsulation Key | Fixed | Fixed |
| Entropy | Random | Random |

#### ML-KEM Key Generation and Decapsulation

| Parameter | Fixed Group | Random Group |
| --- | --- | --- |
| Seed d | Fixed | Random |
| Seed z | Fixed | Fixed |
| Ciphertext | Fixed | Fixed |
| Entropy | Random | Random |

## TVLA Results

### Masking-Disabled Evaluation

#### ML-DSA

The ML-DSA implementation is evaluated with masking disabled using **100,000 power traces** for each of the NTT, INTT, PWM, PWA, and Keccak operations.

Significant first-order leakage is observed across all evaluated operations. NTT exhibits repeated leakage peaks throughout execution, INTT exhibits pronounced positive and negative excursions, and PWM and PWA reach absolute t-scores of approximately 300. Significant first-order leakage is also observed during Keccak.

These results establish a baseline for evaluating the effectiveness of the masking countermeasures.

| Operation | Trace Count | Observation |
| --- | ---: | --- |
| NTT | 100,000 | Repeated threshold crossings |
| INTT | 100,000 | Pronounced positive and negative threshold crossings |
| PWM | 100,000 | Absolute t-scores approaching 300 |
| PWA | 100,000 | Absolute t-scores approaching 300 |
| Keccak | 100,000 | Significant first-order leakage |

##### NTT

<img src="./images/mldsa_unprotected_ntt_tvla_100k.png"
     width="60%"
     alt="ML-DSA NTT TVLA with masking disabled">

**Figure 1 — ML-DSA NTT with masking disabled.** Repeated threshold crossings are observed throughout the NTT computation.

##### INTT

<img src="./images/mldsa_unprotected_intt_tvla_100k.png"
     width="60%"
     alt="ML-DSA INTT TVLA with masking disabled">

**Figure 2 — ML-DSA INTT with masking disabled.** Pronounced positive and negative threshold crossings are observed during the inverse transform.

##### PWM

<img src="./images/mldsa_unprotected_pwm_tvla_100k.png"
     width="60%"
     alt="ML-DSA PWM TVLA with masking disabled">

**Figure 3 — ML-DSA PWM with masking disabled.** Absolute t-scores approaching 300 indicate significant first-order leakage during point-wise multiplication.

##### PWA

<img src="./images/mldsa_unprotected_pwa_tvla_100k.png"
     width="60%"
     alt="ML-DSA PWA TVLA with masking disabled">

**Figure 4 — ML-DSA PWA with masking disabled.** Absolute t-scores approaching 300 indicate significant first-order leakage during point-wise addition.

##### Keccak

<img src="./images/mldsa_unprotected_keccak_tvla_100k.png"
     width="60%"
     alt="ML-DSA Keccak TVLA with masking disabled">

**Figure 5 — ML-DSA Keccak with masking disabled.** Significant threshold crossings are observed during the Keccak measurement.

### Masking-Enabled Evaluation

The masking-enabled evaluation covers both ML-DSA and ML-KEM to assess the effectiveness of the extended masking countermeasures introduced in Adams Bridge Version 3.0.

#### ML-DSA

The ML-DSA implementation is evaluated with masking enabled using **one million power traces** for each of the NTT, INTT, PWM, PWA, and Keccak operations. The randomness required for masking is provided by the on-chip PRNG.

For NTT, INTT, PWM, and PWA, the t-scores remain within the ±4.5 thresholds throughout the evaluated computation regions.

Despite using ten times as many power traces as the masking-disabled baseline, no statistically significant first-order leakage is detected within the evaluated masked computation regions. These results demonstrate the effectiveness of the implemented masking countermeasures under the evaluated test conditions.

| Operation | Trace Count | Observation |
| --- | ---: | --- |
| NTT | 1,000,000 | No detected first-order leakage |
| INTT | 1,000,000 | No detected first-order leakage |
| PWM | 1,000,000 | No detected first-order leakage |
| PWA | 1,000,000 | No detected first-order leakage |
| Keccak | 1,000,000 | No detected first-order leakage in the main masked-permutation region; dominant threshold crossings during seed input loading and output-share recombination, with smaller residual crossings near block finalization and the initial permutation cycles | 

##### NTT

<img src="./images/mldsa_protected_ntt_tvla_1m.png"
     width="60%"
     alt="ML-DSA NTT TVLA with masking enabled">

**Figure 6 — ML-DSA NTT with masking enabled.** The t-scores remain within ±4.5 throughout the evaluated NTT computation.

##### INTT

<img src="./images/mldsa_protected_intt_tvla_1m.png"
     width="60%"
     alt="ML-DSA INTT TVLA with masking enabled">

**Figure 7 — ML-DSA INTT with masking enabled.** No statistically significant first-order leakage is detected throughout the evaluated inverse transform.

##### PWM

<img src="./images/mldsa_protected_pwm_tvla_1m.png"
     width="60%"
     alt="ML-DSA PWM TVLA with masking enabled">

**Figure 8 — ML-DSA PWM with masking enabled.** The t-scores remain within ±4.5 throughout the evaluated point-wise multiplication.

##### PWA

<img src="./images/mldsa_protected_pwa_tvla_1m.png"
     width="60%"
     alt="ML-DSA PWA TVLA with masking enabled">

**Figure 9 — ML-DSA PWA with masking enabled.** The t-scores remain within ±4.5 throughout the evaluated point-wise addition.

##### Keccak

<img src="./images/mldsa_protected_keccak_tvla_1m.png"
     width="60%"
     alt="ML-DSA Keccak TVLA with masking enabled">

**Figure 10 — ML-DSA Keccak with masking enabled.** No statistically significant first-order leakage is detected throughout the main masked-permutation region, except for smaller residual threshold crossings near block finalization and the initial permutation cycles. Dominant threshold crossings are associated with unshared seed input handling and output-share recombination. The evaluated ML-DSA operation uses Keccak in SHAKE256 mode.

The initial data-loading activity is distinguished from the masked Keccak permutation when evaluating the effectiveness of the masking countermeasures. 

##### NTT-Domain Flow Evaluation

In addition to the individual hardware operations, a sequence of ML-DSA operations comprising NTT, PWM, INTT, PWA, norm checking (NORMCHK), and signature encoding (SIGENC) is evaluated using **one million power traces** with masking enabled.

This evaluation examines the effectiveness of the masking countermeasures across consecutive hardware operations, including operation boundaries and share recombination.

<img src="./images/mldsa_protected_example_sequence.png"
     width="100%"
     alt="ML-DSA NTT-domain flow TVLA with masking enabled">

**Figure 11 — ML-DSA NTT-domain flow with masking enabled.** The red dashed lines indicate the first-order TVLA thresholds of ±4.5.

The t-scores remain within ±4.5 throughout the evaluated NTT, PWM, INTT, and PWA computation regions. During NORMCHK, which operates on the recombined coefficients of `z`, the t-scores remain within the ±4.5 thresholds, indicating no statistically significant first-order leakage under the evaluated test conditions.

Significant threshold crossings are observed during SIGENC, where the recombined signature component `z` is encoded. Since `z` is publicly available as part of a valid, released signature, data-dependent leakage during its encoding is expected and does not, by itself, indicate secret-key leakage.

| Operation | TVLA Observation |
| --- | --- |
| NTT | No detected first-order leakage |
| PWM | No detected first-order leakage |
| INTT | No detected first-order leakage |
| PWA | No detected first-order leakage |
| NORMCHK | No statistically significant first-order leakage detected |
| SIGENC | Threshold crossings associated with encoding the **public signature component `z`** of a valid signature |

These results demonstrate the effectiveness of the masking countermeasures across consecutive security-critical polynomial computations.

#### ML-KEM

The ML-KEM implementation is evaluated with masking enabled using **one million power traces** for each of the NTT, INTT, PWM, and PWA operations.

No statistically significant first-order leakage is detected within the evaluated computation regions. These results demonstrate the effectiveness of the implemented masking countermeasures in the ML-KEM arithmetic datapath.

| Operation | Trace Count | Observation |
| --- | ---: | --- |
| NTT | 1,000,000 | No detected first-order leakage |
| INTT | 1,000,000 | No detected first-order leakage |
| PWM | 1,000,000 | No detected first-order leakage |
| PWA | 1,000,000 | No detected first-order leakage |

##### NTT

<img src="./images/mlkem_protected_ntt_tvla_1m.png"
     width="60%"
     alt="ML-KEM NTT TVLA with masking enabled">

**Figure 12 — ML-KEM NTT with masking enabled.** The t-scores remain within ±4.5 throughout the evaluated NTT computation.

##### INTT

<img src="./images/mlkem_protected_intt_tvla_1m.png"
     width="60%"
     alt="ML-KEM INTT TVLA with masking enabled">

**Figure 13 — ML-KEM INTT with masking enabled.** No statistically significant first-order leakage is detected throughout the evaluated inverse transform.

##### PWM

<img src="./images/mlkem_protected_pwm_tvla_1m.png"
     width="60%"
     alt="ML-KEM PWM TVLA with masking enabled">

**Figure 14 — ML-KEM PWM with masking enabled.** The t-scores remain within ±4.5 throughout the evaluated point-wise multiplication.

##### PWA

<img src="./images/mlkem_protected_pwa_tvla_1m.png"
     width="60%"
     alt="ML-KEM PWA TVLA with masking enabled">

**Figure 15 — ML-KEM PWA with masking enabled.** The t-scores remain within ±4.5 throughout the evaluated point-wise addition.

##### Keccak

<img src="./images/mlkem_protected_keccak_tvla_1m.png"
     width="60%"
     alt="ML-KEM Keccak TVLA with masking enabled">
     
**Figure 16 — ML-KEM Keccak with masking enabled.** No statistically significant first-order leakage is detected during the masked Keccak permutation using one million power traces. During ML-KEM encapsulation, the Keccak module operates in SHA3-256 mode followed by SHA3-512 mode, while the sampler operates concurrently.

The SHA3-256 operation processes the public encapsulation key, which is held constant across both fixed and random groups in the TVLA setup. No statistically significant first-order leakage is observed during this operation. Data-dependent leakage associated solely with the public encapsulation key is outside the scope of the defined threat model.

Two significant leakage peaks are observed outside the masked SHA3-512 permutation. The first peak is associated with reading the  message (`m`) from memory, while the second peak is associated with output-share recombination involving the shared secret (`K`) and encryption randomness (`r`). These sensitive values are derived from fresh randomness for each encapsulation, limiting the applicability of conventional multi-trace non-profiled attacks that rely on repeated observations of the same sensitive value.

Following message input loading, the input-block finalization (padding) stage precedes the masked SHA3-512 permutation, as indicated by the annotated operation boundaries in Figure 16. The t-scores remain within ±4.5 throughout the masked SHA3-512 permutation, demonstrating the effectiveness of the masking countermeasures within the evaluated permutation region.

## Results Summary

The first-order TVLA results demonstrate the effectiveness of the extended masking countermeasures introduced in Adams Bridge Version 3.0.

### Masking Disabled — Baseline

| Algorithm | Operation | Captured Trace Count | Observation |
| --- | --- | ---: | --- |
| ML-DSA | NTT | 100,000 | First-order leakage detected |
| ML-DSA | INTT | 100,000 | First-order leakage detected |
| ML-DSA | PWM | 100,000 | First-order leakage detected |
| ML-DSA | PWA | 100,000 | First-order leakage detected |
| ML-DSA | Keccak | 100,000 | First-order leakage detected |

---

### Masking Enabled

| Algorithm | Operation | Captured Trace Count | Observation |
| --- | --- | ---: | --- |
| ML-DSA | NTT | 1,000,000 | No detected first-order leakage |
| ML-DSA | INTT | 1,000,000 | No detected first-order leakage |
| ML-DSA | PWM | 1,000,000 | No detected first-order leakage |
| ML-DSA | PWA | 1,000,000 | No detected first-order leakage |
| ML-DSA | Keccak | 1,000,000 | No detected first-order leakage in the main masked-permutation region; dominant threshold crossings during input data loading and output-share recombination, with smaller residual crossings near the Keccak input-block finalization (padding) stage |
| ML-KEM | NTT | 1,000,000 | No detected first-order leakage |
| ML-KEM | INTT | 1,000,000 | No detected first-order leakage |
| ML-KEM | PWM | 1,000,000 | No detected first-order leakage |
| ML-KEM | PWA | 1,000,000 | No detected first-order leakage |
| ML-KEM | Keccak | 1,000,000 | No detected first-order leakage throughout the masked SHA3-512 permutation; threshold crossings during threshold crossings during input data loading and output-share recombination |

---

With masking disabled, the ML-DSA implementation exhibits significant first-order leakage across all evaluated operations using 100,000 power traces. With masking enabled, no statistically significant first-order leakage is detected within the evaluated masked polynomial computations of ML-DSA and ML-KEM using one million power traces.

Similarly, no statistically significant first-order leakage is detected in the main masked Keccak permutation regions of both ML-DSA and ML-KEM. Threshold crossings are observed during input data loading and output-share recombination in both algorithms, with smaller residual crossings near input-block finalization in ML-DSA. The ML-DSA NTT-domain flow evaluation further demonstrates the effectiveness of the masking countermeasures across consecutive polynomial computations, including transitions between hardware operations.

These results demonstrate significant improvements in first-order side-channel protection through the extended masking coverage introduced in Adams Bridge Version 3.0.

> **Note:** The presented TVLA results focus on the security-critical operations of ML-DSA and ML-KEM. Our evaluation did not identify statistically significant first-order leakage within the evaluated masked computation regions. Threshold crossings observed outside these regions include unmasked input data loading, output-share recombination, and public-output-dependent computations. These observations must be interpreted in the context of the processed data, the corresponding hardware operations, and the defined threat model. Based on the presented evaluation, no exploitable leakage of secret keys or other sensitive values has been established within the evaluated masked computation regions.

## Interpretation and Limitations

- **First-order side-channel protection:** The TVLA results demonstrate the effectiveness of the implemented masking countermeasures in mitigating first-order side-channel leakage under the evaluated test conditions.

- **Evaluation coverage:** The presented results cover individual security-critical hardware operations and a sequence of ML-DSA polynomial computations, including operation boundaries and share recombination.

- **Input data loading:** Threshold crossings observed during unmasked memory reads and input data transfers in the ML-DSA and ML-KEM Keccak measurements are distinguished from the masked Keccak permutations, during which no statistically significant first-order leakage is detected.

- **Public-output-dependent leakage:** The signature component `z` is public when included in a valid, released signature. Data-dependent leakage associated with encoding public values does not, by itself, establish secret-key leakage.

- **Share recombination:** Operations involving recombined values must be interpreted in the context of the processed values and their sensitivity. Threshold crossings associated with output-share recombination are observed in both ML-DSA and ML-KEM Keccak evaluations. In ML-KEM encapsulation, this recombination involves the shared secret (`K`) and encryption randomness (`r`). These observations highlight the importance of protecting sensitive values at the input and output boundaries of masked computations.

- **Experimental conditions:** The presented results correspond to the evaluated FPGA implementation, measurement setup, fixed-versus-random input configurations, and trace counts.

- **ML-KEM decapsulation masking:** The presented results do not cover the masked message decoding, re-encryption sampling, ciphertext comparison, and key selection described in [ML-KEM Decapsulation Masking](#ml-kem-decapsulation-masking).

- **Security guarantees:** The TVLA results provide experimental evidence of the effectiveness of the implemented masking countermeasures under the evaluated conditions. Formal security guarantees are discussed in the Formal Validation section.

## Formal Validation

Masking countermeasures can be formally verified using appropriate simulation and probing models. Boolean domain-oriented masking (DOM) AND gates or arithmetic DOM multiplier gadgets are constructed as building blocks for implementing masking countermeasures.

DOM serves as a lower bound for Ishai–Sahai–Wagner (ISW)-based multiplication gadgets, although it does not provide composability guarantees. Consequently, our implementation is not formally proven to be secure under the robust probing model.

The ML-KEM decapsulation masking gadgets are checked with register-level probing models: every gadget with glitch-extended probes, and selected gadgets also with transition-extended probes. These checks model the RTL structure with uniform randomness and do not analyze a synthesized netlist; see [Verification](../src/mlkem_masking/README.md#verification).

## Changes in Version 3.0

Version 3.0 builds upon Version 2.0 with the following improvements:

1. Introduction of architectural-level masking for polynomial computations, extending masking coverage across NTT, INTT, PWM, and PWA in both ML-DSA and ML-KEM.

2. Masking countermeasures for the Keccak permutation.

3. Updated side-channel measurement setup using the CW310 Bergen board and PicoScope 6424E oscilloscope.

4. First-order TVLA baseline results for ML-DSA with masking disabled using 100,000 power traces.

5. First-order TVLA results for ML-DSA and ML-KEM with masking enabled using one million power traces, including NTT, INTT, PWM, PWA, and Keccak.

6. ML-DSA NTT-domain flow evaluation covering consecutive polynomial computations, NORMCHK, and SIGENC.

7. Updated side-channel threat model covering ML-DSA key generation and signature generation, and ML-KEM key generation, encapsulation, and decapsulation.

8. Updated randomness requirements for the implemented masking countermeasures.

