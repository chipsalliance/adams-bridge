_*SPDX-License-Identifier: Apache-2.0<BR>
<BR>
<BR>
Licensed under the Apache License, Version 2.0 (the "License");<BR>
you may not use this file except in compliance with the License.<BR>
You may obtain a copy of the License at<BR>
<BR>
http://www.apache.org/licenses/LICENSE-2.0 <BR>
<BR>
Unless required by applicable law or agreed to in writing, software<BR>
distributed under the License is distributed on an "AS IS" BASIS,<BR>
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.<BR>
See the License for the specific language governing permissions and<BR>
limitations under the License.*_<BR>

# **Release Notes** #
_*Last Update: 2026/12/09*_

### Rev 3p0 ###

#### Rev 3p0 release date: 2026/12/09 ####
Release of Adams Bridge 3.0 RTL for ML-DSA-87 (FIPS 204) and ML-KEM-1024
(FIPS 203). MLDSA_CORE_VERSION and MLKEM_CORE_VERSION report "3.0.0".
This release incorporates the Rev 3p0 release candidates and the subsequent
updates summarized below.

- Masking architecture and randomness
    - Architectural-level arithmetic masking keeps polynomial coefficients in
      two shares across NTT, INTT, PWM, and PWA, with recombination in downstream
      consumers
    - Two-share, DOM-based masked Keccak and complementary polynomial shuffling
    - Trivium supplies the masked Keccak DOM, auxiliary, and message-mask
      randomness; NTT masking and shuffling retain their LFSR streams
      (chipsalliance/adams-bridge#330)
    - The ML-KEM splitter maps the full 24-bit random lane into the coefficient
      range using a registered multiply-high mapping, preserving share latency
      (chipsalliance/adams-bridge#330)
- Integration and firmware compatibility
    - `MASKING_EN` and `SHA3_MASKING_EN` default to 1; `SRAM_LATENCY` defaults
      to 1. Arithmetic masking requires four additional `_masked` SRAM instances
    - Firmware must issue ZEROIZE after each completed operation before starting
      another command
    - `MLDSA_STATUS.VERIFY_PASS` explicitly reports the signature-verification
      result
    - `PCR_SIGN` must accompany `KEYGEN+SIGN` in the same register write, with
      `EXTERNAL_MU` and `STREAM_MSG` cleared
    - ML-KEM ENCAPS messages are supplied through `MLKEM_MSG`, not a message
      key vault read client; seed reads and shared-key writes remain supported
    - Technology primitive selection uses `ABR_PRIM_MODULE_PREFIX` and
      `ABR_PRIM_ROOT`; see the
      [Integration Specification](docs/AdamsBridgeIntegrationSpecification.md)
- Additional fixes since Rev 3p0-rc2
    - Preserve zeroize in the SampleInBall memory-clear path
      (chipsalliance/adams-bridge#332)
    - Keep the Keccak round-constant lookup in range for inactive unmasked lanes
      during masked execution (chipsalliance/adams-bridge#328)
    - Correct SHA3 padding liveness assertions when zeroize coincides with their
      trigger (chipsalliance/adams-bridge#327)
- Documentation and verification collateral
    - The [SCA documentation](docs/AdamsBridgeSCA.md) describes the threat model,
      first-order TVLA measurements, and the evaluated conditions and limitations
    - The [ABR 3.0 Verification Report](formal/ABR_v3.0_Verification_Report.md)
      describes the formal functional-verification coverage; these checks do not
      establish probing-security guarantees
    - UVM testbenches for ML-DSA-87 and ML-KEM-1024, ACVP known-answer tests, and
      VCS and Questa simulation support
    - Focused PRNG tests include a bit-serial Trivium reference, published
      known-answer vectors, seed-handshake checks, and corruption controls
- Usage requirements and evaluation scope
    - ML-KEM decapsulation keys must follow the
      [documented usage restrictions](docs/AdamsBridge_MLKEM.md#usage-model-restriction-decapsulation-key-reuse).
      Hardware does not track key reuse or expose a decapsulation-failure
      indication
    - TVLA results apply to the measured configurations and computation regions;
      they are not an end-to-end side-channel security proof
    - Release criteria are defined in the
      [release checklist](docs/AdamsBridgeReleaseChecklist.md)

## Previous Releases ##

### Rev 3p0-rc2 ###

#### Rev 3p0-rc2 release date: 2026/11/20 ####
Second release candidate for Rev 3p0. MLDSA_CORE_VERSION and
MLKEM_CORE_VERSION continue to report "3.0.0". This candidate includes the
following changes since Rev 3p0-rc1. Final Rev 3p0 sign-off remains subject to
the [release checklist](docs/AdamsBridgeReleaseChecklist.md).
- ML-DSA PCR signing
    - `PCR_SIGN` must be written atomically with `CTRL = KEYGEN+SIGN`, with
      `EXTERNAL_MU` and `STREAM_MSG` cleared (#323)
    - Invalid combinations set `ERROR` and require ZEROIZE before another
      command; see the [ML-DSA specification](docs/AdamsBridge_MLDSA.md)
- ML-KEM key vault integration
    - ENCAPS messages must be written through `MLKEM_MSG`; the message key
      vault read client and `MLKEM_MSG` key vault destination are removed (#324)
    - The seed key vault read and shared-key key vault write are unchanged
    - The [ML-KEM specification](docs/AdamsBridge_MLKEM.md) also clarifies
      rejection of an all-zero key vault seed; register-written seeds are
      not subject to that check

### Rev 3p0-rc1 ###

#### Rev 3p0-rc1 release date: 2026/11/06 ####
Release candidate for Rev 3p0. MLDSA_CORE_VERSION and MLKEM_CORE_VERSION report
"3.0.0". Rev 3p0 changes the masking architecture and the integration interface
relative to Rev 2p0. The Rev 2p0 verification statements below do not apply to
Rev 3p0; final Rev 3p0 sign-off is pending per the
[release checklist](docs/AdamsBridgeReleaseChecklist.md).
- Architecture
    - Architectural-level arithmetic masking: coefficients are stored as two
      shares and recombined in downstream consumers (#278, #282, #292)
    - Masked Keccak (two-share, DOM-based), enabled by default (#293)
    - ML-KEM ByteDecode12 applies full modular reduction (#310)
    - LFSR configuration corrected (#306)
- Integration interface and compatibility
    - New `abr_top` parameters `MASKING_EN` (default 1), `SHA3_MASKING_EN`
      (default 1) and `SRAM_LATENCY` (default 1) (#233, #293)
    - `MASKING_EN = 1` requires four additional `_masked` SRAM instances; see
      the [Hardware Specification](docs/AdamsBridgeHardwareSpecification.md)
    - Technology primitive swap via `ABR_PRIM_MODULE_PREFIX`/`ABR_PRIM_ROOT`, or
      shared Caliptra cells when integrated with Caliptra (#300, #304); see the
      [Integration Specification](docs/AdamsBridgeIntegrationSpecification.md)
    - `MLDSA_STATUS.VERIFY_PASS` reports the ML-DSA verification result (#297)
    - Firmware must issue ZEROIZE after every completed operation before the
      next command (#283)
    - Key vault read-side length-mismatch handling for ML-DSA/ML-KEM (#294)
- Documentation
    - ML-KEM decapsulation key reuse restriction (#311)
- Verification
    - UVM for ML-DSA-87 (including ACVP KATs) and ML-KEM-1024
    - Questa supported for the UVM testbench alongside VCS (#314)
    - Formal verification suite updated for Rev 3p0; see the
      [ABR 3.0 Verification Report](formal/ABR_v3.0_Verification_Report.md) (#319)

### Rev 2p0 ###

#### Rev 2p0 release date: 2025/10/07 ####
- AdamsBridge Hardware Specification: see docs/ folder
- AdamsBridge SCA Specification: see docs/ folder
- AdamsBridge testplan: see docs/ folder
- ML-DSA-87 – Based on FIPS204
- ML-KEM-1024 – Based on FIPS203
- Verification
    - Smoke tests for all scenarios described in test plan passing
    - Nightly regressions on-going
    - UVM for ML-DSA-87 and ML-KEM 1024
    - Formal Verification sign off for ML-KEM complete

### Rev 2p0-rc1 ###
- AdamsBridge Hardware Specification: see docs/ folder
- AdamsBridge SCA Specification: see docs/ folder
- AdamsBridge testplan: see docs/ folder
- ML-DSA-87 – Based on FIPS204
- ML-KEM-1024 – Based on FIPS203
- Verification
    - Smoke tests for all scenarios described in test plan passing
    - Nightly regressions on-going
    - UVM for ML-DSA-87 and ML-KEM 1024
    - Formal Verification sign off for ML-KEM in progress

### Rev 1p0 ###

#### Rev 1p0 release date: 2025/04/29 ####
- AdamsBridge Hardware Specification: see docs/ folder
- AdamsBridge SCA Specification: see docs/ folder
- AdamsBridge testplan: see docs/ folder
- Variable message signing and data swizzling

### Rev 1p0-rc1 ###

#### Rev 1p0-rc1 release date: 2025/03/05 ####
- AdamsBridge Hardware Specification: see docs/ folder
- AdamsBridge SCA Specification: see docs/ folder
- AdamsBridge testplan: see docs/ folder
- AdamsBridge README updates to clarify test cases and running with VCS
- ML-DSA-87 – Based on FIPS204
    - Supporting Pure ML-DSA
    - Embedded shuffling and masking countermeasures
    - AHB register interface
    - Keyvault interface
- Verification
    - Smoke tests for all scenarios described in test plan passing
    - Nightly regression on ML-DSA-87 block on-going
    - UVM for ML-DSA-87
    - Formal Verification
