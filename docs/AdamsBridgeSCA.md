![OCP Logo](./images/OCP_logo.png)

<p style="text-align: center;">Side-Channel Countermeasures for Adam’s Bridge Accelerator</p>

<p style="text-align: center;">Version 3.0</p>

<div style="page-break-after: always"></div>


See NIST FIPS 204 (ML-DSA) and NIST FIPS 203 (ML-KEM) for the pseudocode and notation.

# Threat Model for Securing Adams Bridge Against Side-Channel Attacks

## Introduction

This document outlines the side-channel threat model and countermeasures for the hardware implementations of ML-DSA and ML-KEM in Adams Bridge. In this threat model, non-profiled side-channel attacks are considered in scope, while profiled attacks are out of scope. The model identifies sensitive assets requiring protection and distinguishes timing side-channel attacks from other physical side-channel attacks, such as power, electromagnetic (EM), and acoustic attacks. For ML-DSA, the model covers the protection of secret seeds, secret keys, and sensitive intermediate values during key generation and signature generation, excluding signature verification, which is assumed to operate on public inputs. For ML-KEM, the model covers the protection of secret seeds, secret keys, secret messages, shared secrets, and sensitive intermediate values during key generation, encapsulation, and decapsulation.

## Attack Vectors

### Profiled Attacks

**Definition**: Attacks where the adversary constructs a leakage profile of a device before attacking the target device. These attacks consist of two phases: profiling and attacking.

During the profiling phase, the adversary has physical access to an identical or representative device and can configure it with known keys or secret values to capture side-channel traces. The collected measurements are used to construct statistical templates or train machine learning models corresponding to known secret keys or intermediate values.

During the attack phase, the adversary captures one or more side-channel traces from the target device. The captured traces are analyzed using the pre-constructed leakage profiles to infer unknown secret values.

**Targets**: Extraction of secret keys, secret seeds, or other sensitive values by comparing the observed behavior with pre-constructed leakage profiles.

**Scope**: Profiled attacks are out of scope for this threat model.

### Non-Profiled Attacks

**Definition**: Attacks where the adversary attempts to recover sensitive information without relying on pre-constructed leakage profiles. It is assumed that the adversary may have detailed knowledge of the target implementation, including access to the publicly available RTL.

A common example is Correlation Power Analysis (CPA). The adversary collects side-channel traces during the execution of cryptographic operations. These traces are then statistically analyzed to identify correlations between the side-channel measurements and hypothesized intermediate values, allowing the adversary to recover secret keys or other sensitive values. Depending on the target operation and leakage characteristics, non-profiled attacks may exploit either multiple traces or a single trace.

**Targets**: Extraction of secret keys, secret seeds, secret messages, shared secrets, or sensitive intermediate values without prior device profiling. These attacks exploit data-dependent leakage, such as variations in power consumption or electromagnetic emissions.

**Note**: *Non-profiled attacks do not require a separate profiling phase or access to a representative device with known secret values. For statistical side-channel attacks, increasing the number of collected traces can reduce the impact of measurement noise and improve attack effectiveness. Therefore, countermeasures should address exploitable data-dependent leakage rather than relying solely on measurement noise.*

**Note**: *Adams Bridge supports both hedged and deterministic ML-DSA signing; Caliptra uses deterministic signing. This threat model focuses on non-profiled side-channel attack vectors associated with deterministic ML-DSA signing. In deterministic signing, the same secret key and message result in the same signing seed (ρ′), allowing repeated observations of the corresponding sensitive intermediate values. In hedged signing, fresh randomness is incorporated into the derivation of ρ′ for each signature, reducing the effectiveness of attacks that rely on repeated observations of identical sensitive intermediate values. However, fresh randomness does not eliminate all non-profiled side-channel attack vectors, including single-trace attacks.*

## Private and Secret Values

### Secret Keys

All secret keys and their sensitive components must be protected against non-profiled side-channel attacks.

- **ML-DSA**: Secret key components such as `s1`, `s2`, `t0`, and `K`, which are generated during key generation and processed during signature generation.
- **ML-KEM**: The secret polynomial vector `s`, which is generated during key generation and processed during decapsulation.

### Private Values

Private values include secret seeds, secret messages, shared secrets, secret randomness, and sensitive intermediate values processed during cryptographic operations. These values must be protected against non-profiled side-channel attacks because their recovery may directly expose sensitive information or reveal information about secret keys.

Examples of private values include:

- **ML-DSA Key Generation**:
  - `ξ`: Secret input seed used to generate the key pair.
  - `ρ′`: Secret seed used to generate the secret polynomial vectors `s1` and `s2`.

- **ML-DSA Signature Generation**:
  - `ρ′`: Secret signing seed used to generate the masking vector `y`.
  - `y`: Secret masking vector used during signature generation.
  - `c·s1`, `c·s2`, and `c·t0`: Sensitive intermediate polynomial products involving secret key components.

- **ML-KEM Key Generation**:
  - `d`: Secret input seed used to generate the key pair.
  - `σ`: Secret seed used to generate the secret and error polynomial vectors `s` and `e`.
  - `e`: Secret error polynomial vector.

- **ML-KEM Encapsulation**:
  - `m`: Secret random message used to derive the shared secret and encryption randomness.
  - `r`: Secret encryption randomness used to generate the ciphertext.
  - `K`: Shared secret.
  - `y`, `e1`, and `e2`: Sensitive ephemeral polynomial vectors and error values.

- **ML-KEM Decapsulation**:
  - `m′`: Recovered secret message.
  - `r′`: Reconstructed encryption randomness.
  - `K′`: Candidate shared secret derived from the recovered message.
  - Sensitive intermediate values generated during decryption and re-encryption.

**Note**: *The protection of private values is not limited to values that directly reveal secret keys. Values that expose secret seeds, secret messages, shared secrets, or other sensitive cryptographic information must also be protected.*

## Threat Coverage

### Physical Side-Channel Attacks

**Types Covered**: Non-profiled power analysis, electromagnetic (EM) analysis, and acoustic analysis.

**Scope**: All operations involving secret or private values during ML-DSA key generation and signature generation, and ML-KEM key generation, encapsulation, and decapsulation.

**Countermeasures**: Masking techniques to mitigate data-dependent physical side-channel leakage during sensitive cryptographic operations.

### Timing Side-Channel Attacks

**Scope**: All operations involved in ML-DSA key generation and signature generation, and ML-KEM key generation, encapsulation, and decapsulation.

**Objective**: Prevent timing variations in externally visible events that could reveal secret or private values.

**Approach**: Implement constant-time execution for operations involving secret or private values, while allowing variable-time execution for operations whose timing depends only on public information. Any algorithm-specific timing variations must be evaluated to determine whether they reveal sensitive information.

## ML-DSA Side-Channel Countermeasures

### Key Generation

#### Timing Side-Channel Attack Mitigation

ML-DSA key generation processes a secret input seed (`ξ`) to generate the public and secret key pair. The execution time of operations involving the secret seed, secret key components, and sensitive intermediate values must be independent of these values.

Operations involving only public values may have variable execution times, provided that their timing behavior does not reveal information about secret or private values.

#### Physical Side-Channel Attack Mitigation

ML-DSA key generation involves several sensitive operations, including secret seed expansion, secret polynomial sampling, polynomial transformations, and polynomial arithmetic.

The primary sensitive values include:

- Secret input seed (`ξ`).
- Secret seed (`ρ′`) used to generate the secret polynomial vectors.
- Secret polynomial vectors (`s1` and `s2`).
- Secret key components (`K` and `t0`).
- Sensitive intermediate values derived from these secret values.

Although conventional multi-trace CPA typically requires repeated operations involving a fixed secret and varying known inputs, changing the input seed during key generation also changes the derived secret values. This limits the applicability of conventional fixed-secret CPA.

However, key generation remains vulnerable to other non-profiled side-channel attacks, including single-trace and horizontal attacks. Repeated executions with the same secret seed may also reduce the impact of measurement noise.

Masking countermeasures are used to protect sensitive computations during key generation, including secret-dependent polynomial transformations and arithmetic operations.

### Signature Generation

Adams Bridge supports both hedged and deterministic ML-DSA signing; Caliptra uses deterministic signing. This threat model focuses on deterministic ML-DSA signing.

In deterministic signing, the same secret key and message result in the same signing seed (`ρ′`). In hedged signing, fresh randomness is incorporated into the derivation of the signing seed for each signature.

Although fresh randomness reduces the effectiveness of attacks relying on repeated observations of identical sensitive intermediate values, it does not eliminate all non-profiled side-channel attack vectors.

#### Timing Side-Channel Attack Mitigation

Signature generation involves several operations that process secret key components and sensitive intermediate values. Operations involving these values must be designed to prevent secret-dependent timing leakage.

The ML-DSA signature generation algorithm includes validity checks that may cause the signing procedure to repeat. Consequently, the overall execution time of signature generation may vary depending on the number of signing attempts.

##### Validity Checks

**First Validity Check**: This check involves the polynomial vectors `z` and `r0`. The implementation must prevent coefficient-dependent timing variations during the evaluation of these values.

Rejected signatures must not be returned or written to locations accessible by firmware.

**Second Validity Check**: This check involves the polynomial product `c·t0` and the number of nonzero coefficients in the hint vector.

To prevent coefficient-wise timing leakage from `c·t0`, the implementation performs a full coefficient check rather than terminating immediately when an invalid coefficient is detected.

Although full coefficient checks prevent early termination from revealing the location of invalid coefficients, the overall number of signing attempts may remain externally observable. The security implications of this timing variation must be considered separately.

#### Physical Side-Channel Attack Mitigation

Signature generation is vulnerable to non-profiled side-channel attacks because an adversary may observe multiple signing operations performed with the same secret key and different messages.

The primary sensitive computations include:

- Derivation of the secret signing seed (`ρ′`).
- Generation of the secret masking vector (`y`).
- Polynomial multiplication involving the public matrix `A` and the secret vector `y`.
- Polynomial multiplication involving the challenge polynomial `c` and secret key components (`s1`, `s2`, and `t0`).
- Polynomial addition and subtraction involving sensitive intermediate values.
- Polynomial transformations involving secret or private values.
- Norm checks involving sensitive polynomial coefficients.

Masking countermeasures are used to mitigate data-dependent leakage during sensitive polynomial computations.

The protection of signature generation is not limited to operations involving a public value and a secret value. Operations involving only secret or private values must also be considered, particularly against single-trace and horizontal side-channel attacks.

### Signature Verification

Signature verification is excluded from this threat model under the assumption that the public key, signature, and message are public.

## ML-KEM Side-Channel Countermeasures

### Key Generation

#### Timing Side-Channel Attack Mitigation

ML-KEM key generation processes a secret input seed (`d`) and generates the encapsulation and decapsulation key pair.

Operations involving secret seeds, secret polynomial vectors, error polynomial vectors, and sensitive intermediate values must be designed to prevent secret-dependent timing variations.

Operations involving only public values may have variable execution times, provided that their timing behavior does not reveal secret or private values.

#### Physical Side-Channel Attack Mitigation

ML-KEM key generation involves sensitive operations, including secret seed expansion, secret polynomial sampling, polynomial transformations, and polynomial arithmetic.

The primary sensitive values include:

- Secret input seed (`d`).
- Secret seed (`σ`) used to generate secret and error polynomial vectors.
- Secret polynomial vector (`s`).
- Secret error polynomial vector (`e`).
- Sensitive intermediate values derived from these secret values.

As with ML-DSA key generation, changing the input seed changes the derived secret values, limiting the applicability of conventional fixed-secret CPA.

However, this does not eliminate non-profiled side-channel attack vectors. Secret-dependent computations must also be protected against single-trace and horizontal attacks.

Masking countermeasures are used to protect sensitive polynomial transformations and arithmetic operations during key generation.

### Encapsulation

#### Timing Side-Channel Attack Mitigation

ML-KEM encapsulation processes a secret random message (`m`) and derives the shared secret (`K`) and encryption randomness (`r`).

Operations involving these values and their sensitive intermediate values must be designed to prevent secret-dependent timing variations.

Although the encapsulation key is public, the confidentiality of the secret message, encryption randomness, and shared secret must be maintained throughout the encapsulation operation.

#### Physical Side-Channel Attack Mitigation

ML-KEM encapsulation does not process a long-term secret key. However, it processes secret values whose recovery may compromise the confidentiality of the shared secret.

The primary sensitive values include:

- Secret random message (`m`).
- Secret encryption randomness (`r`).
- Shared secret (`K`).
- Secret ephemeral polynomial vector (`y`).
- Secret error values (`e1` and `e2`).
- Sensitive intermediate values generated during encryption.

The primary sensitive computations include:

- Derivation of the shared secret and encryption randomness.
- Generation of ephemeral secret and error polynomials.
- Polynomial multiplication involving public and secret polynomial values.
- Polynomial transformations involving sensitive polynomial values.
- Polynomial addition involving secret messages and sensitive intermediate values.

Masking countermeasures are used to protect sensitive polynomial computations during encapsulation.

Although fresh secret randomness is used for each encapsulation, single-trace and horizontal side-channel attacks remain within the scope of this threat model.

### Decapsulation

#### Decapsulation Usage Model

The ML-KEM side-channel countermeasures assume the ephemeral decapsulation-key usage model defined in [AdamsBridge_MLKEM.md — Usage Model Restriction: Decapsulation Key Reuse](./AdamsBridge_MLKEM.md#usage-model-restriction-decapsulation-key-reuse).

Multi-query chosen-ciphertext side-channel attacks requiring repeated decapsulation operations under the same decapsulation key are outside the scope of this threat model.

The decapsulation-key usage restrictions must be enforced by the integrator at the firmware or protocol level.

#### Timing Side-Channel Attack Mitigation

ML-KEM decapsulation processes the secret decapsulation key and the received ciphertext to derive the shared secret.

Operations involving the secret key, recovered secret message, shared secret, and sensitive intermediate values must be designed to prevent secret-dependent timing variations.

Externally visible timing behavior must not reveal information about sensitive values processed during decryption and re-encryption.

#### Physical Side-Channel Attack Mitigation

ML-KEM decapsulation involves computations where publicly observable ciphertext values interact with secret key components.

The primary sensitive values include:

- Secret polynomial vector (`s`).
- Recovered secret message (`m′`).
- Reconstructed encryption randomness (`r′`).
- Candidate shared secret (`K′`).
- Sensitive intermediate values generated during decryption and re-encryption.

The primary sensitive computations include:

- Polynomial multiplication involving ciphertext values and secret key components.
- Polynomial transformations involving secret or private values.
- Polynomial addition and subtraction involving sensitive intermediate values.
- Recovery of the secret message.
- Derivation of the shared secret and encryption randomness.

Masking countermeasures are used to protect sensitive polynomial computations during decapsulation.

The decapsulation-key usage model limits attack scenarios involving repeated observations under the same secret key. However, sensitive computations must also be protected against non-profiled attacks that do not require repeated decapsulation operations.

## Hardware-Level Side-Channel Countermeasures

### Polynomial Arithmetic

Masking countermeasures are used to protect sensitive polynomial computations shared by ML-DSA and ML-KEM.

The protected polynomial operations include:

- Number Theoretic Transform (NTT).
- Inverse Number Theoretic Transform (INTT).
- Point-wise Multiplication (PWM).
- Point-wise Addition (PWA).

Sensitive polynomial values are represented using masked shares during protected computations. The masking implementation must prevent the direct exposure of unmasked secret values and mitigate leakage arising from the processing of individual shares.

### Keccak

Keccak is used during ML-DSA and ML-KEM operations for secret seed expansion, randomness derivation, and shared secret generation.

When Keccak processes secret or private values, its internal state and intermediate computations may contain sensitive information.

Masking countermeasures are used to protect sensitive computations within the Keccak permutation.

The protection requirements also include sensitive data absorption, state initialization, and output processing. Masking the Keccak permutation alone does not guarantee the protection of sensitive values outside the masked computation.

### Randomness Requirements

The effectiveness of masking countermeasures depends on the quality, freshness, and independence of the randomness used to generate and process masked shares.

Pseudo-random number generators (PRNGs) used for masking must provide sufficient randomness to meet the requirements of the protected operations.

The masking implementation must prevent:

- Unintended reuse of masking randomness.
- Correlation between masks used in different sensitive computations.
- Predictable masking randomness resulting from repeated initialization.
- Unintended recombination of masked shares during sensitive computations.

The generation, distribution, and consumption of masking randomness must be considered part of the side-channel security design.

### Summary of Protected Operations

| Hardware Operation | Countermeasure | Protection Objective |
| :--- | :--- | :--- |
| NTT | Masking | Protect sensitive polynomial transformations. |
| INTT | Masking | Protect sensitive inverse polynomial transformations. |
| Point-wise Multiplication (PWM) | Masking | Protect polynomial products involving secret or private values. |
| Point-wise Addition (PWA) | Masking | Protect polynomial additions involving sensitive values. |
| Keccak Permutation | Masking | Protect sensitive internal state and permutation computations. |

**Note**: *The protection of individual hardware operations does not guarantee the side-channel security of the complete cryptographic operation. Sensitive data transfers, memory accesses, transitions between protected operations, and the handling of masked shares must also be considered.*


# Side-Channel Analysis (SCA) — TVLA Results for ML-KEM & ML-DSA

## Adams Bridge v3.0 Evaluation

### Experimental Setup

Measurements are performed on the **SCA-specific CW310 Bergen board**, equipped with a **Kintex-7 XC7K410T FPGA**. This board variant facilitates high-fidelity side-channel measurements and exposes the voltage drop across an onboard shunt resistor through a dedicated SMA connector. The FPGA operates at **10 MHz**, improving cycle-level visibility and reducing temporal overlap between consecutive operations. Power traces are captured using a **PicoScope 6424E** oscilloscope at **156.25 MS/s**.

| Parameter | Configuration |
| --- | --- |
| Target | SCA-specific CW310 Bergen |
| FPGA | Xilinx Kintex-7 XC7K410T |
| Power measurement | Onboard shunt resistor via dedicated SMA connector |
| Oscilloscope | PicoScope 6424E |
| FPGA frequency | 10 MHz |
| Sampling rate | 156.25 MS/s |
| Statistical method | Fixed-versus-random, first-order Welch's t-test |
| Conventional threshold | Absolute t-score of 4.5 |
| Unprotected trace count | 100,000 |
| Protected trace count | 1,000,000 |

Fixed-versus-random TVLA compares two populations of measured traces acquired with fixed and randomized test values. A t-score exceeding either +4.5 or −4.5 is treated as a potential leakage indication requiring examination. Passing this threshold-based screening means only that no statistically significant first-order difference was detected in the measured region under the tested conditions. The test should not be interpreted as proof of cryptographic security.

### Evaluated Configurations

**Unmasked baseline:** Masking is disabled. This configuration evaluates first-order leakage without masking.

**Protected implementation:** Masking and shuffling are enabled, with randomness provided by the on-chip PRNG. The protected evaluation covers NTT, INTT, PWM, PWA, and KECCAK operations for ML-DSA and includes corresponding protected arithmetic-operation figures for ML-KEM.

The protected ML-DSA flow additionally uses two independently shuffled NTT engines to process the shares. The flow-level experiment examines whether leakage appears at operation boundaries, during recombination and norm checking, or at signature encoding.

### Unprotected ML-DSA Baseline

The unmasked ML-DSA implementation is evaluated using **100,000 power traces**. With masking disabled, the evaluated arithmetic operations exhibit t-scores substantially beyond the ±4.5 threshold. NTT shows repeated leakage peaks across execution; INTT exhibits pronounced positive and negative excursions; and PWM and PWA reach t-scores of approximately **300**. The unprotected KECCAK measurement also exhibits statistically significant first-order differences.

| Operation | Observation | Traces |
| --- | --- | ---: |
| NTT | Repeated statistically significant leakage peaks | 100,000 |
| INTT | Pronounced positive and negative threshold crossings | 100,000 |
| PWM | Large excursions, approximately 300 in magnitude | 100,000 |
| PWA | Large excursions, approximately 300 in magnitude | 100,000 |
| KECCAK | Statistically significant first-order differences | 100,000 |

#### NTT — Unprotected

<img src="./images/mldsa_unprotected_ntt_tvla_100k.png"
     width="60%"
     alt="Unprotected ML-DSA NTT TVLA">

**Figure 1 — Unprotected ML-DSA NTT.** Repeated positive and negative excursions exceed the ±4.5 thresholds throughout the transform, indicating statistically significant first-order differences in the unprotected NTT datapath.

#### INTT — Unprotected

<img src="./images/mldsa_unprotected_intt_tvla_100k.png"
     width="60%"
     alt="Unprotected ML-DSA INTT TVLA">

**Figure 2 — Unprotected ML-DSA INTT.** Pronounced positive and negative threshold crossings show data-dependent power behavior during the unprotected inverse transform.

#### PWM — Unprotected

<img src="./images/mldsa_unprotected_pwm_tvla_100k.png"
     width="60%"
     alt="Unprotected ML-DSA PWM TVLA">

**Figure 3 — Unprotected ML-DSA PWM.** Large excursions, with t-score magnitudes approaching 300, indicate strong first-order differences in the point-wise multiplication measurement window.

#### PWA — Unprotected

<img src="./images/mldsa_unprotected_pwa_tvla_100k.png"
     width="60%"
     alt="Unprotected ML-DSA PWA TVLA">

**Figure 4 — Unprotected ML-DSA PWA.** T-score magnitudes approaching 300 indicate substantial first-order differences during unprotected point-wise addition.

#### KECCAK — Unprotected

<img src="./images/mldsa_unprotected_keccak_tvla_100k.png"
     width="60%"
     alt="Unprotected ML-DSA KECCAK TVLA">

**Figure 5 — Unprotected ML-DSA KECCAK.** First-order TVLA results using 100,000 power traces. Statistically significant threshold crossings are observed in the unprotected KECCAK measurement window, indicating data-dependent power consumption.

**Figures 1–5.** First-order TVLA results for the unprotected ML-DSA NTT, INTT, PWM, PWA, and KECCAK operations using 100,000 power traces. Dashed blue lines mark ±4.5. All five evaluated measurement windows exhibit statistically significant first-order differences.

### Protected ML-DSA Evaluation

The protected ML-DSA implementation is evaluated with **masking and shuffling enabled** and randomness supplied by the on-chip PRNG. **One million power traces** are analyzed for each evaluated operation.

For NTT, INTT, PWM, and PWA, the reported t-scores remain within ±4.5 throughout the evaluated execution windows. Similarly, no statistically significant first-order leakage is detected during the protected KECCAK computation. However, threshold crossings are observed during the initial data-loading phase, before the KECCAK computation begins.

Thus, **no statistically significant first-order leakage is detected in the evaluated protected computation regions under the tested conditions**, despite using ten times as many traces as the unprotected baseline.

| Operation | Countermeasures | Traces | Reported outcome |
| --- | --- | ---: | --- |
| NTT | Masking + shuffling | 1,000,000 | No detected first-order leakage in evaluated window |
| INTT | Masking + shuffling | 1,000,000 | No detected first-order leakage in evaluated window |
| PWM | Masking + shuffling | 1,000,000 | No detected first-order leakage in evaluated window |
| PWA | Masking + shuffling | 1,000,000 | No detected first-order leakage in evaluated window |
| KECCAK | Masking + shuffling | 1,000,000 | No detected first-order leakage during computation; threshold crossings during initial data loading |

#### NTT — Protected

<img src="./images/mldsa_protected_ntt_tvla_1m.png"
     width="60%"
     alt="Protected ML-DSA NTT TVLA">

**Figure 6 — Protected ML-DSA NTT.** With masking and shuffling enabled, the t-scores remain within ±4.5 across the measured NTT window at one million traces, unlike the repeated peaks in the unprotected baseline.

#### INTT — Protected

<img src="./images/mldsa_protected_intt_tvla_1m.png"
     width="60%"
     alt="Protected ML-DSA INTT TVLA">

**Figure 7 — Protected ML-DSA INTT.** The inverse transform remains within the first-order TVLA thresholds across the evaluated window using one million traces, in contrast to the unprotected INTT excursions.

#### PWM — Protected

<img src="./images/mldsa_protected_pwm_tvla_1m.png"
     width="60%"
     alt="Protected ML-DSA PWM TVLA">

**Figure 8 — Protected ML-DSA PWM.** No threshold crossing is detected in the evaluated protected multiplication window, compared with the strong unprotected PWM leakage.

#### PWA — Protected

<img src="./images/mldsa_protected_pwa_tvla_1m.png"
     width="60%"
     alt="Protected ML-DSA PWA TVLA">

**Figure 9 — Protected ML-DSA PWA.** The protected addition window remains within ±4.5 using one million traces, contrasting with the strong unprotected PWA leakage.

#### KECCAK — Protected

<img src="./images/mldsa_protected_keccak_tvla_1m.png"
     width="60%"
     alt="Protected ML-DSA KECCAK TVLA">

**Figure 10 — Protected ML-DSA KECCAK.** First-order TVLA results using one million power traces. No statistically significant first-order leakage is observed during the protected KECCAK computation. Threshold crossings are limited to the initial data-loading phase, where input data is read from memory.

The observed initial data-loading leakage is outside the scope of the targeted secret-key recovery attacks under the considered non-profiling side-channel threat model. Our analysis did not establish any exploitable secret-key leakage associated with these observations. Accordingly, the initial data-loading activity is distinguished from leakage within the protected KECCAK computation.

**Figures 6–10.** First-order TVLA results for the protected ML-DSA NTT, INTT, PWM, PWA, and KECCAK operations using one million power traces. Dashed blue lines indicate ±4.5. No threshold crossings are detected within the evaluated protected computation regions. For KECCAK, the observed threshold crossings occur during initial data loading rather than during the cryptographic computation.

### Protected ML-KEM Evaluation

The version 3.0 evaluation also includes protected-operation TVLA figures for **ML-KEM NTT, INTT, PWM, and PWA**. These measurements complement the ML-DSA results and extend coverage to the corresponding ML-KEM arithmetic datapath. The supplied protected ML-KEM plots are reproduced below. The same evaluation methodology and first-order threshold interpretation apply.

#### NTT — Protected

<img src="./images/mlkem_protected_ntt_tvla_1m.png"
     width="60%"
     alt="Protected ML-KEM NTT TVLA">

**Figure 11 — Protected ML-KEM NTT.** The plotted first-order t-scores remain within ±4.5 in the evaluated NTT window; this is an operation-level result rather than a full ML-KEM decapsulation assessment.

#### INTT — Protected

<img src="./images/mlkem_protected_intt_tvla_1m.png"
     width="60%"
     alt="Protected ML-KEM INTT TVLA">

**Figure 12 — Protected ML-KEM INTT.** No statistically significant first-order threshold crossing is observed in the measured inverse-transform window.

#### PWM — Protected

<img src="./images/mlkem_protected_pwm_tvla_1m.png"
     width="60%"
     alt="Protected ML-KEM PWM TVLA">

**Figure 13 — Protected ML-KEM PWM.** The measured point-wise multiplication t-scores remain within the ±4.5 screening bounds under the evaluated protected configuration.

#### PWA — Protected

<img src="./images/mlkem_protected_pwa_tvla_1m.png"
     width="60%"
     alt="Protected ML-KEM PWA TVLA">

**Figure 14 — Protected ML-KEM PWA.** The measured point-wise addition t-scores remain within the first-order TVLA screening bounds in the displayed window.

**Figures 11–14.** First-order TVLA plots for protected ML-KEM NTT, INTT, PWM, and PWA operations. Dashed blue lines indicate the ±4.5 screening thresholds. No statistically significant first-order leakage is detected within the evaluated protected arithmetic-operation windows.

### ML-DSA NTT-Domain Flow Evaluation

<img src="./images/mldsa_protected_example_sequence.png"
     width="100%"
     alt="Protected ML-DSA NTT-Domain Flow TVLA">

**Figure 15 — ML-DSA NTT-Domain Flow Evaluation.** First-order TVLA results for the complete NTT-domain flow of the protected ML-DSA implementation, comprising NTT, PWM, INTT, PWA, the norm check (NORMCHK), and signature encoding (SIGENC), using one million power traces. The red dashed lines indicate the statistical thresholds of +4.5 and −4.5. The excursions during SIGENC correspond to the encoding of the public signature component z, which differs between the fixed and random input sets by construction.

During NTT, PWM, INTT, and PWA, the two shares are processed using two independently shuffled NTT engines. The reported t-scores remain within ±4.5 throughout these protected regions. During the norm check, which operates on recombined coefficients of **z**, t-scores remain close to the screening thresholds.

Significant excursions are reported during **SIGENC**, where the recombined signature component **z** is encoded and output. Because **z** is part of the public signature, and is fixed in one TVLA population and random in the other, data-dependent power differences during its public encoding are expected. These differences must be interpreted in the context of the public output rather than automatically attributed to secret-key leakage. This distinction does not, by itself, prove that no additional secret-dependent information is present.

| Flow region | Reported observation | Interpretation |
| --- | --- | --- |
| NTT of shares | Within ±4.5 | No detected first-order difference in evaluated region |
| PWM | Within ±4.5 | No detected first-order difference in evaluated region |
| INTT | Within ±4.5 | No detected first-order difference in evaluated region |
| PWA | Within ±4.5 | No detected first-order difference in evaluated region |
| Norm check on recombined z | Close to thresholds | Boundary region requiring contextual interpretation |
| SIGENC | Significant excursions | Expected public-output-dependent differences from encoding z |

### Results Summary

| Algorithm | Configuration | Evaluated region | Traces | Observation |
| --- | --- | --- | ---: | --- |
| ML-DSA | Unprotected | NTT | 100,000 | First-order leakage detected |
| ML-DSA | Unprotected | INTT | 100,000 | First-order leakage detected |
| ML-DSA | Unprotected | PWM | 100,000 | First-order leakage detected |
| ML-DSA | Unprotected | PWA | 100,000 | First-order leakage detected |
| ML-DSA | Unprotected | KECCAK | 100,000 | First-order differences detected |
| ML-DSA | Masked + shuffled | NTT | 1,000,000 | No detected first-order leakage |
| ML-DSA | Masked + shuffled | INTT | 1,000,000 | No detected first-order leakage |
| ML-DSA | Masked + shuffled | PWM | 1,000,000 | No detected first-order leakage |
| ML-DSA | Masked + shuffled | PWA | 1,000,000 | No detected first-order leakage |
| ML-DSA | Masked + shuffled | KECCAK | 1,000,000 | No detected leakage during computation; initial data-loading threshold crossings |
| ML-KEM | Masked + shuffled | NTT | 1,000,000 | No detected first-order leakage |
| ML-KEM | Masked + shuffled | INTT | 1,000,000 | No detected first-order leakage |
| ML-KEM | Masked + shuffled | PWM | 1,000,000 | No detected first-order leakage |
| ML-KEM | Masked + shuffled | PWA | 1,000,000 | No detected first-order leakage |

The unprotected ML-DSA baseline exhibits pronounced first-order leakage, whereas the protected ML-DSA arithmetic operations do not show statistically significant first-order differences in the evaluated one-million-trace windows. The protected KECCAK computation similarly shows no detected first-order leakage, with threshold crossings confined to the initial data-loading phase. The sequence-level evaluation provides additional evidence about operation boundaries and recombination. Leakage observed during public signature encoding is distinguished from leakage within protected secret-processing operations.

> **Note:** The presented TVLA results focus on the security-critical operations of ML-DSA and ML-KEM. Our evaluation did not identify statistically significant first-order leakage within the evaluated protected computation regions. Although some threshold crossings were observed in full traces, these include initial data-loading activity, public-output-dependent computations, and potential false positives. In particular, the observed KECCAK data-loading leakage is outside the scope of the targeted secret-key recovery attacks under our non-profiling threat model. Based on our analysis, no exploitable secret-key leakage has been established in the evaluated protected operations. However, the absence of identified exploitable leakage does not constitute proof of resistance against all possible side-channel attacks.

### Interpretation and Limitations

- **TVLA is a leakage-detection test.** A result within ±4.5 does not establish provable resistance to key recovery or higher-order attacks.
- **Operation-level versus flow-level scope matters.** The ML-DSA sequence-level evaluation covers the stated NTT-domain sequence, not necessarily the complete key-generation, signing, and verification algorithms.
- **Initial data loading must be distinguished from protected computation.** The protected KECCAK measurement exhibits threshold crossings during initial memory reads, but no statistically significant first-order leakage is detected during the evaluated KECCAK computation. The initial data-loading observations are outside the targeted non-profiling secret-key recovery threat model; their presence alone does not establish exploitable secret-key leakage.
- **Public output must be distinguished from secret processing.** SIGENC encodes the public signature component z; fixed-versus-random differences there are not, by themselves, evidence of secret-key leakage.
- **Norm-check boundaries deserve separate scrutiny.** T-scores near the threshold should be documented without overstating the result.
- **The results are implementation- and setup-specific.** The evidence pertains to the tested FPGA configuration, clock frequency, sampling setup, input populations, and trace counts.
- **Masking security is not formally established by TVLA.** The earlier documentation notes that the implementation is not formally proven secure under the robust probing model.

### Changes in Version 3.0

Relative to the historical v1.0–v1.2 documentation, this release adds:

1. Updated SCA-specific CW310 / PicoScope 6424E experimental setup and 156.25 MS/s sampling specification.
2. New unprotected ML-DSA NTT, INTT, PWM, PWA, and KECCAK TVLA results using 100,000 traces.
3. New protected ML-DSA NTT, INTT, PWM, PWA, and KECCAK TVLA results using one million traces.
4. Protected ML-KEM operation-level NTT, INTT, PWM, and PWA plots.
5. Sequence-level ML-DSA NTT-domain evaluation and interpretation of the norm-check and public SIGENC regions.
6. Explicit separation of observed first-order leakage, absence of detected first-order leakage, initial data-loading activity, and public-output-dependent leakage.
