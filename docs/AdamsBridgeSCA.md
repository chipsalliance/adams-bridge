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

The following validity checks are described in FIPS 204, Algorithm 7 (ML-DSA.Sign_internal).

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

Version 3.0 introduces significant improvements in side-channel protection compared to Version 2.0 by extending the masking coverage of security-critical operations in both ML-DSA and ML-KEM.

Due to hardware area and performance constraints, the implementation does not provide end-to-end masking across the entire cryptographic datapath. Instead, the design focuses on applying masking countermeasures to security-critical computations to mitigate exploitable side-channel leakage while maintaining practical hardware area and performance requirements.

### Polynomial Arithmetic

Version 3.0 extends the masking coverage of Version 2.0 to protect additional sensitive polynomial computations in ML-DSA and ML-KEM.

The polynomial operations protected with masking include:

- Number Theoretic Transform (NTT).
- Inverse Number Theoretic Transform (INTT).
- Point-wise Multiplication (PWM).
- Point-wise Addition (PWA).

Sensitive polynomial values are represented using masked shares during protected computations. The masking countermeasures are designed to mitigate first-order side-channel leakage.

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

### Summary of Operations Protected with Masking

| Hardware Operation | Countermeasure | Protection Objective |
| :--- | :--- | :--- |
| NTT | Masking | Protect sensitive polynomial transformations. |
| INTT | Masking | Protect sensitive inverse polynomial transformations. |
| Point-wise Multiplication (PWM) | Masking | Protect polynomial products involving secret or private values. |
| Point-wise Addition (PWA) | Masking | Protect polynomial additions involving sensitive values. |
| Keccak Permutation | Masking | Protect sensitive internal state and permutation computations. |

**Note**: *The protection of individual hardware operations does not guarantee the side-channel security of the complete cryptographic operation. Sensitive data transfers, memory accesses, transitions between protected operations, and the handling of masked shares must also be considered.*


# Side-Channel Analysis (SCA) — TVLA Results for ML-KEM & ML-DSA

This section presents the side-channel evaluation of the ML-DSA and ML-KEM hardware implementations in Adams Bridge Version 3.0 using Test Vector Leakage Assessment (TVLA).

The evaluation focuses on assessing the effectiveness of the masking countermeasures in mitigating first-order side-channel leakage during security-critical computations.

### Experimental Setup

Measurements are performed on the **SCA-specific CW310 Bergen board**, equipped with a **Kintex-7 XC7K410T FPGA**. This board variant facilitates high-fidelity side-channel measurements and exposes the voltage drop across an onboard shunt resistor through a dedicated SMA connector.

The FPGA operates at **10 MHz**, improving cycle-level visibility and reducing temporal overlap between consecutive operations. Power traces are captured using a **PicoScope 6424E** oscilloscope at **156.25 MS/s**.

| Parameter | Configuration |
| --- | --- |
| Target | SCA-specific CW310 Bergen |
| FPGA | Xilinx Kintex-7 XC7K410T |
| Power measurement | Onboard shunt resistor via dedicated SMA connector |
| Oscilloscope | PicoScope 6424E |
| FPGA frequency | 10 MHz |
| Sampling rate | 156.25 MS/s |

## TVLA Methodology

Test Vector Leakage Assessment (TVLA) is a widely used statistical methodology for detecting side-channel leakage and evaluating the effectiveness of side-channel countermeasures. First-order fixed-versus-random TVLA uses Welch's t-test to identify statistically significant differences between two populations of power traces acquired with fixed and randomized test inputs.

An absolute t-score exceeding 4.5 indicates potential first-order side-channel leakage, while t-scores remaining within the ±4.5 thresholds indicate that no statistically significant first-order leakage is detected under the evaluated test conditions.

In this work, we employ first-order fixed-versus-random TVLA to evaluate the side-channel leakage of ML-DSA and ML-KEM and assess the effectiveness of the extended masking countermeasures introduced in Adams Bridge Version 3.0.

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
| Encapsulation Key (EK) | Fixed | Fixed |
| Entropy | Random | Random |

#### ML-KEM Key Generation and Decapsulation

| Parameter | Fixed Group | Random Group |
| --- | --- | --- |
| Seed d | Fixed | Random |
| Seed z | Fixed | Fixed |
| Ciphertext | Fixed | Fixed |
| Entropy | Random | Random |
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

For NTT, INTT, and point-wise arithmetic operations, the t-scores remain within the ±4.5 thresholds throughout the evaluated computation regions. Similarly, no statistically significant first-order leakage is detected during the masked Keccak permutation, although threshold crossings are observed during the initial data-loading phase.

Despite using ten times as many power traces as the masking-disabled baseline, no statistically significant first-order leakage is detected within the evaluated masked computation regions. These results demonstrate the effectiveness of the implemented masking countermeasures under the evaluated test conditions.

| Operation | Trace Count | Observation |
| --- | ---: | --- |
| NTT | 1,000,000 | No detected first-order leakage |
| INTT | 1,000,000 | No detected first-order leakage |
| PWM | 1,000,000 | No detected first-order leakage |
| PWA | 1,000,000 | No detected first-order leakage |
| Keccak | 1,000,000 | No detected first-order leakage during the masked permutation; threshold crossings during initial data loading |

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

**Figure 10 — ML-DSA Keccak with masking enabled.** No statistically significant first-order leakage is detected during the masked Keccak permutation. The observed threshold crossings occur during the initial data-loading phase, where input data is read from memory. The Keccak module operates in SHAKE256 mode during the evaluated ML-DSA computation.

The initial data-loading activity is distinguished from the masked Keccak permutation when evaluating the effectiveness of the masking countermeasures. 

##### NTT-Domain Flow Evaluation

In addition to the individual hardware operations, a sequence of ML-DSA operations comprising NTT, PWM, INTT, PWA, norm checking (NORMCHK), and signature encoding (SIGENC) is evaluated using **one million power traces** with masking enabled.

This evaluation examines the effectiveness of the masking countermeasures across consecutive hardware operations, including operation boundaries and share recombination.

<img src="./images/mldsa_protected_example_sequence.png"
     width="100%"
     alt="ML-DSA NTT-domain flow TVLA with masking enabled">

**Figure 11 — ML-DSA NTT-domain flow with masking enabled.** The red dashed lines indicate the first-order TVLA thresholds of ±4.5.

The t-scores remain within ±4.5 throughout the evaluated NTT, PWM, INTT, and PWA computation regions. During the norm check, which operates on the recombined coefficients of z, the t-scores remain close to the thresholds.

Significant threshold crossings are observed during signature encoding (SIGENC), where the recombined signature component z is encoded. Since z is a public signature component and differs between the fixed and random groups by construction, data-dependent power differences are expected during its encoding.

| Operation | TVLA Observation |
| --- | --- |
| NTT | No detected first-order leakage |
| PWM | No detected first-order leakage |
| INTT | No detected first-order leakage |
| PWA | No detected first-order leakage |
| NORMCHK | T-scores close to the thresholds |
| SIGENC | Threshold crossings associated with public signature encoding |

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

**Figure 11 — ML-KEM NTT with masking enabled.** The t-scores remain within ±4.5 throughout the evaluated NTT computation.

##### INTT

<img src="./images/mlkem_protected_intt_tvla_1m.png"
     width="60%"
     alt="ML-KEM INTT TVLA with masking enabled">

**Figure 12 — ML-KEM INTT with masking enabled.** No statistically significant first-order leakage is detected throughout the evaluated inverse transform.

##### PWM

<img src="./images/mlkem_protected_pwm_tvla_1m.png"
     width="60%"
     alt="ML-KEM PWM TVLA with masking enabled">

**Figure 13 — ML-KEM PWM with masking enabled.** The t-scores remain within ±4.5 throughout the evaluated point-wise multiplication.

##### PWA

<img src="./images/mlkem_protected_pwa_tvla_1m.png"
     width="60%"
     alt="ML-KEM PWA TVLA with masking enabled">

**Figure 14 — ML-KEM PWA with masking enabled.** The t-scores remain within ±4.5 throughout the evaluated point-wise addition.

##### Keccak

<img src="./images/mlkem_protected_keccak_tvla_1m.png"
     width="60%"
     alt="ML-KEM Keccak TVLA with masking enabled">

**Figure 15 — ML-KEM Keccak with masking enabled.** No statistically significant first-order leakage is detected during the masked Keccak permutation using one million power traces. During ML-KEM encapsulation, the Keccak module operates in SHA3-256 mode followed by SHA3-512 mode, while the sampler operates concurrently.

Two significant leakage peaks are observed outside the masked permutation. The first peak is associated with reading the unmasked secret message from memory, while the second peak is associated with output-share recombination involving the shared secret (`K`) and encryption randomness (`r`).

The t-scores remain within ±4.5 throughout the masked Keccak permutation, demonstrating the effectiveness of the masking countermeasures within the evaluated permutation region.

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
| ML-DSA | Keccak | 1,000,000 | No detected first-order leakage during the masked permutation; threshold crossings during initial data loading |
| ML-KEM | NTT | 1,000,000 | No detected first-order leakage |
| ML-KEM | INTT | 1,000,000 | No detected first-order leakage |
| ML-KEM | PWM | 1,000,000 | No detected first-order leakage |
| ML-KEM | PWA | 1,000,000 | No detected first-order leakage |
| ML-KEM | Keccak | 1,000,000 | No detected first-order leakage during the masked permutation; threshold crossings during input data loading and output-share recombination |

---

With masking disabled, the ML-DSA implementation exhibits significant first-order leakage across all evaluated operations using 100,000 power traces. With masking enabled, no statistically significant first-order leakage is detected within the evaluated masked polynomial computations of ML-DSA and ML-KEM using one million power traces.

Similarly, no statistically significant first-order leakage is detected during the evaluated masked Keccak permutations in both ML-DSA and ML-KEM. Threshold crossings are observed during input data loading and, in the ML-KEM encapsulation measurement, during output-share recombination. The ML-DSA NTT-domain flow evaluation further demonstrates the effectiveness of the masking countermeasures across consecutive polynomial computations, including transitions between hardware operations.

These results demonstrate significant improvements in first-order side-channel protection through the extended masking coverage introduced in Adams Bridge Version 3.0.

> **Note:** The presented TVLA results focus on the security-critical operations of ML-DSA and ML-KEM. Our evaluation did not identify statistically significant first-order leakage within the evaluated masked computation regions. Threshold crossings observed outside these regions include unmasked input data loading, output-share recombination, and public-output-dependent computations. These observations must be interpreted in the context of the processed data, the corresponding hardware operations, and the defined threat model. Based on the presented evaluation, no exploitable leakage of secret keys or other sensitive values has been established within the evaluated masked computation regions.

### Interpretation and Limitations

- **First-order side-channel protection:** The TVLA results demonstrate the effectiveness of the implemented masking countermeasures in mitigating first-order side-channel leakage under the evaluated test conditions.

- **Evaluation coverage:** The presented results cover individual security-critical hardware operations and a sequence of ML-DSA polynomial computations, including operation boundaries and share recombination.

- **Input data loading:** Threshold crossings observed during unmasked memory reads and input data transfers in the ML-DSA and ML-KEM Keccak measurements are distinguished from the masked Keccak permutations, during which no statistically significant first-order leakage is detected.

- **Public-output-dependent leakage:** Signature encoding (SIGENC) processes the public signature component `z`. Data-dependent leakage associated with encoding public values does not, by itself, establish secret-key leakage.

- **Share recombination:** Operations involving recombined values, including norm checking and signature encoding, must be interpreted in the context of the processed values and their sensitivity. In the ML-KEM Keccak evaluation, significant threshold crossings are associated with output-share recombination involving the shared secret (`K`) and encryption randomness (`r`). These observations highlight the importance of protecting sensitive values at the input and output boundaries of masked computations.

- **Experimental conditions:** The presented results correspond to the evaluated FPGA implementation, measurement setup, fixed-versus-random input configurations, and trace counts.

- **Security guarantees:** Although the TVLA results provide experimental evidence of the effectiveness of the implemented masking countermeasures, they do not constitute a formal security proof under the robust probing model or guarantee resistance against all possible side-channel attacks.

### Changes in Version 3.0

Compared to Version 2.0, Version 3.0 introduces the following improvements:

1. Extended masking coverage for security-critical polynomial computations in both ML-DSA and ML-KEM, including NTT, INTT, PWM, and PWA.

2. Masking countermeasures for the Keccak permutation.

3. Updated side-channel measurement setup using the SCA-specific CW310 Bergen board and PicoScope 6424E oscilloscope.

4. First-order TVLA baseline results for ML-DSA with masking disabled using 100,000 power traces.

5. First-order TVLA results for ML-DSA and ML-KEM with masking enabled using one million power traces, including NTT, INTT, PWM, PWA, and Keccak.

6. ML-DSA NTT-domain flow evaluation covering consecutive polynomial computations, norm checking, and signature encoding.

7. Updated side-channel threat model covering ML-DSA key generation and signature generation, and ML-KEM key generation, encapsulation, and decapsulation.

8. Updated randomness requirements for the implemented masking countermeasures.
