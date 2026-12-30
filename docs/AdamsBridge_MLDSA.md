![OCP Logo](./images/OCP_logo.png)

<p style="text-align: center;">Adam's Bridge ML-DSA Hardware Specification</p>

<p style="text-align: center;">Version 3.0</p>

<div style="page-break-after: always"></div>

# ML-DSA Overview

ML-DSA (Module-Lattice-Based Digital Signature Algorithm) is a quantum-resistant digital signature scheme defined in FIPS 204 \[3\].

# High-Level Overview

Adam’s Bridge ML-DSA accelerator has all the necessary components to execute a pure hardware PQC operation. The main operations that involve more computational complexity, such as NTT, hashing, and sampling units, are explained as follows.

 ![A diagram of a programDescription automatically generated](./images/MLDSA/image2.png)

The security level of ML-DSA defined by NIST are as follows:

| Algorithm Name | Security Level |
| :------------- | :------------- |
| ML-DSA-44      | Level-2        |
| ML-DSA-65      | Level-3        |
| ML-DSA-87      | Level-5        |

All three parameter sets are present in hardware unconditionally and are selected at
runtime through the `PARAM_SET` field; there is no build-time configuration. CNSA 2.0
only allows the highest security level (Level-5) for PQC, which is ML-DSA-87, and that
is the reset default of `PARAM_SET` -- so an integrator targeting CNSA 2.0 who never
writes the field gets ML-DSA-87.

# API

The architecture inputs and outputs are described in the following table. The sizes
shown are the ML-DSA-87 (worst-case) window sizes; the register windows stay
ML-DSA-87-sized at every parameter set, and a shorter parameter set uses a prefix of
each window. The per-set key and signature lengths are those of FIPS 204 Table 2,
derived in hardware from `mldsa_k_of` / `mldsa_l_of` / `mldsa_lambda_of` in
`abr_params_pkg.sv`.

Two properties hold for the unused tail of a window at the shorter parameter sets:
the API write decode and the sampler read bounds are both derived from the active
parameter set, so a shorter operation ignores the tail rather than consuming it; and
`zeroize` clears the full ML-DSA-87-sized backing store rather than only the active
prefix. The tail also reads as zero: an API read above `mldsa_sk_dwords` fails the
`api_keymem_rd_dec` bound, so no RAM read enable is raised, and `privkey_out_rdata` is
a zero-defaulting AND-OR mux gated by those enables. In addition, the c~ dwords above
the active lambda/4 bytes are held at zero, so neither the verify compare nor the
`VERIFY_RES` readback can observe a challenge hash left in the tail by a previous
operation.


| Name                        | Input/Output    | Operation       | Size (Byte)   |
| --------------------------- | --------------- | --------------- | ------------- |
| name                        | Output          | All             | 8             |
| version                     | Output          | All             | 8             |
| ctrl                        | Input           | All             | 4             |
| status                      | Output          | All             | 4             |
| entropy (SCA)               | Input           | All             | 64            |
| seed                        | Input           | Keygen          | 32            |
| sign\_rnd                   | Input           | Sign            | 32            |
| message                     | Input           | Sign/Verify     | 64            |
| verification result         | Output          | Verify          | 64            |
| External_Mu                 | Input           | Sign/Verify     | 64            |
| message strobe              | Input           | Sign/Verify     | 1             |
| ctx size                    | Input           | Sign/Verify     | 1             |
| ctx                         | Input           | Sign/Verify     | 255 (+1)      |
| pk                          | Input/Output    | Keygen/Verify   | 2592          |
| signature                   | Input/Output    | Sign/Verify     | 4627 (+1)     |
| sk\_out (software only)     | Output          | Keygen          | 4896          |
| sk\_in                      | Input           | Signing         | 4896          |
| Interrupt                   | Output          | All             | 520           |
| --------------------------- | --------------- | --------------- | ------------- |
| Total                       |                 |                 | 18440         |

## name

​Read-only register consists of the name of component. 

## version 

​Read-only register consists of the version of component. 

## CTRL 

​The control register consists of the following flags: 

| Bits     | Identifier  | Access | Reset | Decoded | Name |
| :------- | :---------- | :----- | :---- | :------ | :--- |
| \[31:9\] | \-          | \-     | \-    |         | \-   |
| \[8:7\]  | PARAM_SET   | w      | 0x0   |         | \-   |
| \[6\]    | STREAM_MSG  | w      | 0x0   |         | \-   |
| \[5\]    | EXTERNAL_MU | w      | 0x0   |         | \-   |
| \[4\]    | PCR_SIGN    | w      | 0x0   |         | \-   |
| \[3\]    | ZEROIZE     | w      | 0x0   |         | \-   |
| \[2:0\]  | CTRL        | w      | 0x0   |         | \-   |

### ​CTRL 

CTRL command field contains three bits indicating:

* ​Ctrl \= 0b000 

​No Operation. 

* ​Ctrl \= 0b001 

​Trigs the core to start the initialization and perform keygen operation. 

* ​Ctrl \= 0b010 

​Trigs the core to start the signing operation for a message block.  

* ​Ctrl \= 0b011 

​Trigs the core to start verifying a signature for a message block.  

* Ctrl \= 0b100 

​Trigs the core to start the keygen+signing operation for a message block.  This mode decreases storage costs for the secret key (SK) by recalling keygen and using an on-the-fly SK during the signing process.

### ZEROIZE

Clears all internal data-path registers holding secret-derived values. See the [Zeroize](AdamsBridgeHardwareSpecification.md#zeroize) section in the top-level specification for the full zeroize policy.

### PCR_SIGN 

Run PCR Signing flow: Run MLDSA KeyGen+Signing flow to sign PCRs.

PCR_SIGN must be written in the same register write as CTRL = KEYGEN+SIGN and PARAM_SET = 00 (ML-DSA-87), with EXTERNAL_MU and STREAM_MSG cleared. The hardware loads the PCR signing seed and the PCR digest, so the signature always covers the hardware PCR digest. Any other combination, including PCR_SIGN with no command, sets the ERROR status bit; the core then accepts no further command until it is zeroized, which clears the loaded seed.

### EXTERNAL_MU 

Enable External_Mu Mode.

The External_mu variant of ML-DSA modifies the standard signing and verifying process by allowing the precomputed mu to be externally provided instead of being internally derived from the message and public key. In this variant, the signing procedure accepts mu as an explicit input, making it suitable for environments where mu is generated offline for efficiency. While the core signing and verifying algorithm remains unchanged, the message input register is ignored in this mode.

### STREAM_MSG 

Enable streaming message mode.

In this mode, the controller will wait until it requires the message data and will assert the MSG_STREAM_READY bit in the status register. Once MSG_STREAM_READY is observed, the user should first set MSG_STROBE to 0xF.

The user can then write the message, one dword at a time, by writing to dword 0 of the message register. If the last dword is partial, the user must set the MSG_STROBE register to appropriately indicate the valid bytes. If the message is dword-aligned, a value of 0x0 must be written to the MSG_STROBE register to indicate the last dword, followed by a dummy write to the message register.

The flow must be terminated by writing to the message register after setting the MSG_STROBE to a non 0xF value.
No partial dwords are allowed before the last dword indication.
MSG_STROBE only needs to be programmed before the stream of full dwords, and before the final dword.
Valid values of MSG_STROBE include 4'b1111, 4'b0111, 4'b0011, 4'b0001, and 4'b0000.
Note that MSG_STROBE resets to 4'b1111 but is cleared to 4'b0000 by ZEROIZE, so it must always be reprogrammed to 4'b1111 before streaming a message following a zeroize.

#### What is actually absorbed: M' = 0x00 || 0x00 || M

Adams Bridge implements the *pure* (non pre-hashed) variant of FIPS 204
Algorithms 2 (`ML-DSA.Sign`) and 3 (`ML-DSA.Verify`). Those algorithms do
not absorb the raw message. They absorb

```
M' = IntegerToBytes(0, 1) || IntegerToBytes(|ctx|, 1) || ctx || M
```

where the first byte is the domain separator for the pure variant and the
second is the context length. With an empty context, which is always the
case on the `MLDSA_MSG` register path, this reduces to

```
M' = 0x00 || 0x00 || M
```

Hardware prepends those two bytes itself, both for the `MLDSA_MSG`
register path and for the streaming path. **Software must write only `M`**;
prepending the bytes in software would double them and produce
signatures that no compliant verifier accepts. In streaming message mode
the context programmed through the ctx size and ctx registers is used:
the second byte carries `|ctx|` and the context bytes follow, per the
same formula.

This is identical at ML-DSA-44, -65 and -87; the parameter set does not
change `M'`. In the external-mu modes the hardware neither forms `M'` nor
derives mu; it uses the supplied 64-byte mu unchanged. The caller must
therefore compute mu = H(tr || M', 64), as in FIPS 204 Algorithms 7 and 8,
where H is SHAKE256 and tr = H(pk, 64) for the encoded public key (tr is also
bytes 64-127 of the encoded private key). For pure ML-DSA, form `M'` with the
formula above using the caller's context, including the domain and
context-length bytes when the context is empty. For HashML-DSA, use
`M' = 0x01 || |ctx| || ctx || OID || PH(M)` (FIPS 204 Algorithms 4 and 5).
A mu computed over `tr || M` without this framing produces signatures that a
compliant verifier rejects.

### PARAM_SET

Selects the ML-DSA parameter set (FIPS 204 Table 1): `00` selects ML-DSA-87 (the reset default), `01` ML-DSA-44, `10` ML-DSA-65, and `11` is reserved. A command runs at the PARAM_SET value written in the same register write. A write with CTRL = 0 while the core is ready selects the set for the key and signature registers without starting an operation, so software writes it before loading those registers. Zeroize and reset return the selection to ML-DSA-87. See [Parameter set selection](AdamsBridgeHardwareSpecification.md#parameter-set-selection) for the full policy.

A command issued with the reserved encoding sets the ERROR status bit and does not run; a write of the reserved encoding without a command is ignored. PCR_SIGN and the key vault seed are supported at ML-DSA-87 only.

## status 

​The read-only status register consists of the following flags: 

| Bits     | Identifier | Access | Reset | Decoded | Name |
| :------- | :--------- | :----- | :---- | :------ | :--- |
| \[31:5\] | \-                | \-     | \-    |         | \-   |
| \[4\]    | VERIFY_PASS       | r      | 0x0   |         | \-   |
| \[3\]    | ERROR             | r      | 0x0   |         | \-   |
| \[2\]    | MSG_STREAM_READY  | r      | 0x0   |         | \-   |
| \[1\]    | VALID             | r      | 0x0   |         | \-   |
| \[0\]    | READY             | r      | 0x0   |         | \-   |

### READY 

​Indicates if the core is ready to process the inputs.

After a completed operation, READY remains de-asserted (with VALID asserted) until firmware issues a ZEROIZE command. Firmware must zeroize between operations before issuing the next command.

### ​VALID 

​Indicates if the process is computed and the output is valid. VALID stays asserted until a ZEROIZE command (or reset) clears it.

### MSG_STREAM_READY

​Indicates if the core is ready to process the message.

### ​ERROR

​Indicates if the process could not complete due to an error.
For ML-DSA this status bit indicates an error while decoding the secret key.
It is also set when a command is issued with the reserved PARAM_SET encoding.
In Caliptra it could also indicate that pcr signing mode was enabled with a command other than Keygen+Signing, with a parameter set other than ML-DSA-87, or with EXTERNAL_MU or STREAM_MSG set.
In Caliptra it is also set when an ML-DSA-44 or ML-DSA-65 command is issued with a key vault seed loaded.

### VERIFY_PASS

Explicit hardware signature verification result. Set only when a verify operation
completed and the recomputed c\~ matched the c\~ segment of the supplied signature.
The bit is cleared by hardware when a verify operation is started and when a verify
is aborted early because the signature was rejected, so it reads 0 while a verify is
in flight and never carries the verdict of a previous verify forward.

## entropy

Entropy is required for SCA countermeasures to randomize the inputs with no change in the outputs. The entropy can be any 512-bit value in \[0 : 2^512-1\]. 

The ML-DSA-87 countermeasure requires several random vectors to randomize the intermediate values. An internal mechanism is considered to take one random vector of 512-bit (i.e., entropy register) and generate the required random vectors for different countermeasures.

## seed

Adams Bridge component seed register type definition 8 32-bit registers storing the 256-bit seed for keygen. The seed can be any 256-bit value in \[0 : 2^256-1\].

## sign\_rnd

This register is used to support both deterministic and hedge variants of ML-DSA. The content of this register is the only difference between the deterministic and hedged variant of ML-DSA.

- In the “hedged” variant, sign\_rnd is the output of an RBG.  
- In the “deterministic” variant, sign\_rnd is a 256-bit string consisting entirely of zeroes. 

## message

When not in streaming message mode, this architecture supports PureML-DSA defined by NIST with an empty ctx.
When streaming message mode is enabled, this field is ignored except for dword 0 which is used to stream in the message.

## verification result

Adams Bridge reports the outcome of a verify operation in two independent ways.

### MLDSA_STATUS.VERIFY_PASS

`MLDSA_STATUS.VERIFY_PASS` is an explicit hardware pass/fail bit. Hardware itself
compares the recomputed c\~ against the c\~ segment of the supplied signature and
reports the Boolean outcome, so the hardware constitutes the complete signature
verification implementation. 

The bit fails safe. Hardware clears it when a verify operation starts and when a
verify terminates early because the signature was rejected. Those early-termination
paths never produce a c\~ comparison, so the explicit clear guarantees the bit
cannot carry the verdict of a previous verify forward.

### MLDSA_VERIFY_RES

To mitigate a possible fault attack on the Boolean flag, a 64-byte
`MLDSA_VERIFY_RES` register is also provided. When verification recomputes c\~,
the first lambda/4 bytes (32, 48 or 64 bytes at ML-DSA-44, -65 or -87) hold
that value and the remaining bytes read as zero. Firmware may compare only
those active bytes against the first lambda/4 bytes of its copy of the encoded
signature (the c\~ segment) as an independent check on `VERIFY_PASS`. If the
comparison disagrees with `VERIFY_PASS`, this indicates a fault attack and
firmware must reject the signature.

## msg strobe

A 4-bit indication of enabled bytes in the next dword of the streamed message.
Users must first program this to 0xF after observing MSG_STREAM_READY, unless the message is less than 1 dword.
If the final dword is partial, MSG_STROBE must be programmed appropriately before writing the final bytes. 
Dword aligned messages must program MSG_STROBE to 0x0 to indicate the message is done being streamed.

## ctx size

A 8-bit indication of the size in bytes of the ctx to be used.

## ctx

This register stores the ctx field. It is applied only during streaming message mode.

## sk\_out

This register stores the private key for keygen if seed is given by software. This register can be read by ML-DSA user, i.e., software, after keygen operation.

If seed comes from the key vault, this register will not contain the private key to avoid exposing secret assets to software.

## sk\_in

This register stores the private key for signing. This register should be set before signing operation.

## pk

ML-DSA component public key register type definition storing the public key. This register can be read by Adams Bridge user after keygen operation, or be set before verifying operation. 

## signature

ML-DSA component signature register type definition storing the signature of the message. This register is read by Adams Bridge user after signing operation, or be set before verifying operation. 

# Endianness and byte ordering

All ML-DSA registers use **little-endian** byte ordering within each 32-bit register. Byte 0 of an algorithm input or output occupies bits \[7:0\] of register index 0, byte 1 occupies bits \[15:8\], and so on. Firmware writes FIPS 204 byte arrays directly to registers with no byte swapping or DWORD reordering: byte\[0\] maps to register\[0\]\[7:0\].


For Key Vault byte ordering and DWORD reversal details, see the *Key Vault endianness and byte ordering* section in CaliptraHardwareSpecification.md.

# ​Pseudocode 

In the pseudocode below, `param_set` is the [PARAM_SET](#param_set) encoding (`00` ML-DSA-87, the reset default; `01` ML-DSA-44; `10` ML-DSA-65) and `PARAM_SET(p)` is `p << 7`, its position in the control register. The layout of the key and signature registers depends on the selected set, so software selects it with a control write that starts no operation before it loads any input, and repeats the same value in the command write. Zeroize returns the selection to ML-DSA-87, so this is done for every operation; software that only uses ML-DSA-87 can pass `param_set = 00`. `STATUS_ERROR` is the ERROR bit of the status register: if it is set when a wait ends, the operation did not complete (for example a reserved `param_set` or a malformed input) and no output is valid.

## ​Keygen 

```cpp
Input:
    param_set
    seed  
    entropy

Output:
    sk_out
    pk

// Wait for the core to be ready (STATUS flag should be 2'b01, i.e., READY=1, VALID=0)
read_data = 0
while read_data == 0:
    read_data = read(ADDR_STATUS)

// Select the parameter set before loading any input register
write(ADDR_CTRL, PARAM_SET(param_set))

// Feed the required inputs
write(ADDR_SEED, seed)
write(ADDR_ENTROPY, entropy)

// Trigger the core for performing Keygen
write(ADDR_CTRL, KEYGEN_CMD | PARAM_SET(param_set))  // (STATUS flag will be changed to 2'b00)

// Wait for the operation to complete (STATUS flag should be 2'b10, i.e., READY=0, VALID=1).
read_data = 0
while read_data == 0:
    read_data = read(ADDR_STATUS)
if read_data & STATUS_ERROR:
    write(ADDR_CTRL, ZEROIZE_CMD)  // operation failed; no output is valid
    return error

// Reading the outputs
sk_out = read(ADDR_SK)
pk = read(ADDR_PK)

// Zeroize (mandatory after every completed operation)
write(ADDR_CTRL, ZEROIZE_CMD)
// Wait for the core to be ready again (STATUS flag should be 2'b01)
read_data = 0
while read_data == 0:
    read_data = read(ADDR_STATUS)

// Return the outputs
return sk_out, pk
```
​ 
## ​Signing 

```cpp
​Input:
    param_set
    msg            
    sk_in          
    sign_rnd       
    entropy        

Output:
    signature  

// Wait for the core to be ready (STATUS flag should be 2'b01, i.e., READY=1, VALID=0)
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}

// Select the parameter set before loading any input register
write(ADDR_CTRL, PARAM_SET(param_set));

// Feed the required inputs
write(ADDR_MSG, msg);
write(ADDR_SK_IN, sk_in);
write(ADDR_SIGN_RND, sign_rnd);
write(ADDR_ENTROPY, entropy);

// Trigger the core for performing Signing
write(ADDR_CTRL, SIGN_CMD | PARAM_SET(param_set));  // (STATUS flag will be changed to 2'b00)

// Wait for the operation to complete (STATUS flag should be 2'b10, i.e., READY=0, VALID=1).
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}
if (read_data & STATUS_ERROR) {
    write(ADDR_CTRL, ZEROIZE_CMD);  // operation failed; no output is valid
    return error;
}

// Reading the outputs
signature = read(ADDR_SIGNATURE);

// Zeroize (mandatory after every completed operation)
write(ADDR_CTRL, ZEROIZE_CMD);
// Wait for the core to be ready again (STATUS flag should be 2'b01)
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}

// Return the output (signature)
return signature;
```

## ​Verifying 

```cpp
Input:
    param_set
    msg                    
    pk                    
    signature          

Output:
    verify_pass
    verification_result   

// Wait for the core to be ready (STATUS flag should be 2'b01, i.e., READY=1, VALID=0)
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}

// Select the parameter set before loading any input register
write(ADDR_CTRL, PARAM_SET(param_set));

// Feed the required inputs
write(ADDR_MSG, msg);
write(ADDR_PK, pk);
write(ADDR_SIGNATURE, signature);

// Trigger the core for performing Verifying
write(ADDR_CTRL, VERIFY_CMD | PARAM_SET(param_set));  // (STATUS flag will be changed to 2'b00)

// Wait for the operation to complete (STATUS flag should be 2'b10, i.e., READY=0, VALID=1).
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}
if (read_data & STATUS_ERROR) {
    write(ADDR_CTRL, ZEROIZE_CMD);  // operation failed; no output is valid
    return error;
}

// Reading the outputs
// VERIFY_PASS is the hardware pass/fail result. It is final by the time VALID is set.
verify_pass         = read(ADDR_STATUS).VERIFY_PASS;
verification_result = read(ADDR_VERIFICATION_RESULT);  // 64 bytes

// Optional fault-attack check: confirm hardware agrees with an independent
// comparison of the recomputed c~ against the c~ segment of the signature.
// c~ is the first lambda/4 bytes of the signature: 32 (param_set 01),
// 48 (10) or 64 (00). The rest of verification_result reads as zero.
ctilde_len     = (param_set == 0b01) ? 32 : (param_set == 0b10) ? 48 : 64;
ctilde_matches = (memcmp(verification_result, signature, ctilde_len) == 0);
if (verify_pass != ctilde_matches) {
    verify_pass = false;  // fault detected - reject the signature
}

// Zeroize (mandatory after every completed operation)
write(ADDR_CTRL, ZEROIZE_CMD);
// Wait for the core to be ready again (STATUS flag should be 2'b01)
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}

// Return the outputs
return verify_pass;
```

## Keygen \+ Signing 

This mode decreases storage costs for the secret key (SK) by recalling keygen and using an on-the-fly SK during the signing process.

```cpp
Input:
    param_set
    seed        
    msg
    sign_rnd       
    entropy        

Output:
    signature  

// Wait for the core to be ready (STATUS flag should be 2'b01, i.e., READY=1, VALID=0)
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}

// Select the parameter set before loading any input register
write(ADDR_CTRL, PARAM_SET(param_set));

// Feed the required inputs
write(ADDR_SEED, seed);
write(ADDR_MSG, msg);
write(ADDR_SIGN_RND, sign_rnd);
write(ADDR_ENTROPY, entropy);

// Trigger the core for performing Keygen + Signing
write(ADDR_CTRL, KEYGEN_SIGN_CMD | PARAM_SET(param_set));  // (STATUS flag will be changed to 2'b00)

// Wait for the operation to complete (STATUS flag should be 2'b10, i.e., READY=0, VALID=1).
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}
if (read_data & STATUS_ERROR) {
    write(ADDR_CTRL, ZEROIZE_CMD);  // operation failed; no output is valid
    return error;
}

// Reading the outputs
signature = read(ADDR_SIGNATURE);

// Zeroize (mandatory after every completed operation)
write(ADDR_CTRL, ZEROIZE_CMD);
// Wait for the core to be ready again (STATUS flag should be 2'b01)
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}

// Return the output (signature)
return signature;
```

## Signing with External Mu

In this mode, the caller supplies a precomputed 64-byte mu in place of a message, derived as described in [What is actually absorbed](#what-is-actually-absorbed-m--0x00--0x00--m). The core skips the internal mu derivation, uses the supplied mu directly, and ignores the message register.

```cpp
Input:
    param_set
    sk_in
    external_mu
    sign_rnd
    entropy

Output:
    signature

// Wait for the core to be ready (STATUS flag should be 2'b01, i.e., READY=1, VALID=0)
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}

// Select the parameter set before loading any input register
write(ADDR_CTRL, PARAM_SET(param_set));

// Feed the required inputs
write(ADDR_SK_IN, sk_in);
write(ADDR_EXTERNAL_MU, external_mu);
write(ADDR_SIGN_RND, sign_rnd);
write(ADDR_ENTROPY, entropy);

// Trigger the core for performing Signing with external mu
// CTRL = SIGN_CMD | EXTERNAL_MU | PARAM_SET(param_set)
write(ADDR_CTRL, SIGN_CMD | EXTERNAL_MU | PARAM_SET(param_set));  // (STATUS flag will be changed to 2'b00)

// Wait for the operation to complete (STATUS flag should be 2'b10, i.e., READY=0, VALID=1).
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}
if (read_data & STATUS_ERROR) {
    write(ADDR_CTRL, ZEROIZE_CMD);  // operation failed; no output is valid
    return error;
}

// Reading the outputs
signature = read(ADDR_SIGNATURE);

// Zeroize (mandatory after every completed operation)
write(ADDR_CTRL, ZEROIZE_CMD);
// Wait for the core to be ready again (STATUS flag should be 2'b01)
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}

// Return the output (signature)
return signature;
```

## Verifying with External Mu

In this mode, the caller supplies a precomputed 512-bit mu value instead of a message. The core skips the internal mu derivation and uses the provided mu directly. The message register is ignored. Derive mu as described in [Signing with External Mu](#signing-with-external-mu).

```cpp
Input:
    param_set
    external_mu
    pk
    signature

Output:
    verify_pass
    verification_result

// Wait for the core to be ready (STATUS flag should be 2'b01, i.e., READY=1, VALID=0)
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}

// Select the parameter set before loading any input register
write(ADDR_CTRL, PARAM_SET(param_set));

// Feed the required inputs
write(ADDR_EXTERNAL_MU, external_mu);
write(ADDR_PK, pk);
write(ADDR_SIGNATURE, signature);

// Trigger the core for performing Verifying with external mu
// CTRL = VERIFY_CMD | EXTERNAL_MU | PARAM_SET(param_set)
write(ADDR_CTRL, VERIFY_CMD | EXTERNAL_MU | PARAM_SET(param_set));  // (STATUS flag will be changed to 2'b00)

// Wait for the operation to complete (STATUS flag should be 2'b10, i.e., READY=0, VALID=1).
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}
if (read_data & STATUS_ERROR) {
    write(ADDR_CTRL, ZEROIZE_CMD);  // operation failed; no output is valid
    return error;
}

// Reading the outputs
// VERIFY_PASS is the hardware pass/fail result. It is final by the time VALID is set.
verify_pass         = read(ADDR_STATUS).VERIFY_PASS;
verification_result = read(ADDR_VERIFICATION_RESULT);  // 64 bytes

// Optional fault-attack check: confirm hardware agrees with an independent
// comparison of the recomputed c~ against the c~ segment of the signature.
// c~ is the first lambda/4 bytes of the signature: 32 (param_set 01),
// 48 (10) or 64 (00). The rest of verification_result reads as zero.
ctilde_len     = (param_set == 0b01) ? 32 : (param_set == 0b10) ? 48 : 64;
ctilde_matches = (memcmp(verification_result, signature, ctilde_len) == 0);
if (verify_pass != ctilde_matches) {
    verify_pass = false;  // fault detected - reject the signature
}

// Zeroize (mandatory after every completed operation)
write(ADDR_CTRL, ZEROIZE_CMD);
// Wait for the core to be ready again (STATUS flag should be 2'b01)
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}

// Return the outputs
return verify_pass;
```

## Keygen + Signing with External Mu

This mode combines keygen and signing using a precomputed mu. The core generates the key pair from the seed and signs using the provided mu, bypassing internal mu derivation. The message register is ignored. Derive mu as described in [Signing with External Mu](#signing-with-external-mu); tr is computed from the encoded public key that keygen produces from the same seed.

```cpp
Input:
    param_set
    seed
    external_mu
    sign_rnd
    entropy

Output:
    signature

// Wait for the core to be ready (STATUS flag should be 2'b01, i.e., READY=1, VALID=0)
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}

// Select the parameter set before loading any input register
write(ADDR_CTRL, PARAM_SET(param_set));

// Feed the required inputs
write(ADDR_SEED, seed);
write(ADDR_EXTERNAL_MU, external_mu);
write(ADDR_SIGN_RND, sign_rnd);
write(ADDR_ENTROPY, entropy);

// Trigger the core for performing Keygen + Signing with external mu
// CTRL = KEYGEN_SIGN_CMD | EXTERNAL_MU | PARAM_SET(param_set)
write(ADDR_CTRL, KEYGEN_SIGN_CMD | EXTERNAL_MU | PARAM_SET(param_set));  // (STATUS flag will be changed to 2'b00)

// Wait for the operation to complete (STATUS flag should be 2'b10, i.e., READY=0, VALID=1).
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}
if (read_data & STATUS_ERROR) {
    write(ADDR_CTRL, ZEROIZE_CMD);  // operation failed; no output is valid
    return error;
}

// Reading the outputs
signature = read(ADDR_SIGNATURE);

// Zeroize (mandatory after every completed operation)
write(ADDR_CTRL, ZEROIZE_CMD);
// Wait for the core to be ready again (STATUS flag should be 2'b01)
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}

// Return the output (signature)
return signature;
```

## Signing with Streaming Message

In this mode, the message is streamed one dword at a time instead of being written to the message register upfront. After triggering the command, the core asserts MSG_STREAM_READY in the status register when it is ready to accept message data. The ctx register is applied in this mode.

```cpp
Input:
    param_set
    sk_in
    sign_rnd
    entropy
    ctx_size
    ctx
    msg[]           // arbitrary-length message, streamed one dword at a time

Output:
    signature

// Wait for the core to be ready (STATUS flag should be 2'b01, i.e., READY=1, VALID=0)
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}

// Select the parameter set before loading any input register
write(ADDR_CTRL, PARAM_SET(param_set));

// Feed the non-message inputs
write(ADDR_SK_IN, sk_in);
write(ADDR_SIGN_RND, sign_rnd);
write(ADDR_ENTROPY, entropy);
write(ADDR_CTX_SIZE, ctx_size);
write(ADDR_CTX, ctx);

// Trigger the core for performing Signing with streaming message
// CTRL = SIGN_CMD | STREAM_MSG | PARAM_SET(param_set)
write(ADDR_CTRL, SIGN_CMD | STREAM_MSG | PARAM_SET(param_set));  // (STATUS flag will be changed to 2'b00)

// Wait for MSG_STREAM_READY (STATUS bit [2]), or for ERROR
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS) & (MSG_STREAM_READY | STATUS_ERROR);
}
if (read_data & STATUS_ERROR) {
    write(ADDR_CTRL, ZEROIZE_CMD);  // operation failed; no output is valid
    return error;
}

// Set MSG_STROBE to 0xF to indicate full dwords
write(ADDR_MSG_STROBE, 0xF);

// Stream each full dword of the message through MSG[0]
for (i = 0; i < msg_full_dwords; i++) {
    write(ADDR_MSG[0], msg[i]);
}

// Terminate the stream:
// If last dword is partial (1, 2, or 3 valid bytes):
//   write MSG_STROBE with the appropriate mask (0x1, 0x3, or 0x7)
//   write the partial dword to MSG[0]
// If message is dword-aligned:
//   write MSG_STROBE to 0x0
//   write a dummy value to MSG[0]
write(ADDR_MSG_STROBE, last_strobe);  // 0x0 if aligned, 0x1/0x3/0x7 if partial
write(ADDR_MSG[0], last_dword);

// Wait for the operation to complete (STATUS flag should be 2'b10, i.e., READY=0, VALID=1).
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}
if (read_data & STATUS_ERROR) {
    write(ADDR_CTRL, ZEROIZE_CMD);  // operation failed; no output is valid
    return error;
}

// Reading the outputs
signature = read(ADDR_SIGNATURE);

// Zeroize (mandatory after every completed operation)
write(ADDR_CTRL, ZEROIZE_CMD);
// Wait for the core to be ready again (STATUS flag should be 2'b01)
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}

// Return the output (signature)
return signature;
```

## Verifying with Streaming Message

Same streaming protocol as signing, but for signature verification.

```cpp
Input:
    param_set
    pk
    signature
    ctx_size
    ctx
    msg[]           // arbitrary-length message, streamed one dword at a time

Output:
    verify_pass
    verification_result

// Wait for the core to be ready (STATUS flag should be 2'b01, i.e., READY=1, VALID=0)
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}

// Select the parameter set before loading any input register
write(ADDR_CTRL, PARAM_SET(param_set));

// Feed the non-message inputs
write(ADDR_PK, pk);
write(ADDR_SIGNATURE, signature);
write(ADDR_CTX_SIZE, ctx_size);
write(ADDR_CTX, ctx);

// Trigger the core for performing Verifying with streaming message
// CTRL = VERIFY_CMD | STREAM_MSG | PARAM_SET(param_set)
write(ADDR_CTRL, VERIFY_CMD | STREAM_MSG | PARAM_SET(param_set));  // (STATUS flag will be changed to 2'b00)

// Wait for MSG_STREAM_READY (STATUS bit [2]), or for ERROR
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS) & (MSG_STREAM_READY | STATUS_ERROR);
}
if (read_data & STATUS_ERROR) {
    write(ADDR_CTRL, ZEROIZE_CMD);  // operation failed; no output is valid
    return error;
}

// Set MSG_STROBE to 0xF to indicate full dwords
write(ADDR_MSG_STROBE, 0xF);

// Stream each full dword of the message through MSG[0]
for (i = 0; i < msg_full_dwords; i++) {
    write(ADDR_MSG[0], msg[i]);
}

// Terminate the stream (see Signing with Streaming Message for details)
write(ADDR_MSG_STROBE, last_strobe);
write(ADDR_MSG[0], last_dword);

// Wait for the operation to complete (STATUS flag should be 2'b10, i.e., READY=0, VALID=1).
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}
if (read_data & STATUS_ERROR) {
    write(ADDR_CTRL, ZEROIZE_CMD);  // operation failed; no output is valid
    return error;
}

// Reading the outputs
// VERIFY_PASS is the hardware pass/fail result. It is final by the time VALID is set.
verify_pass         = read(ADDR_STATUS).VERIFY_PASS;
verification_result = read(ADDR_VERIFICATION_RESULT);  // 64 bytes

// Optional fault-attack check: confirm hardware agrees with an independent
// comparison of the recomputed c~ against the c~ segment of the signature.
// c~ is the first lambda/4 bytes of the signature: 32 (param_set 01),
// 48 (10) or 64 (00). The rest of verification_result reads as zero.
ctilde_len     = (param_set == 0b01) ? 32 : (param_set == 0b10) ? 48 : 64;
ctilde_matches = (memcmp(verification_result, signature, ctilde_len) == 0);
if (verify_pass != ctilde_matches) {
    verify_pass = false;  // fault detected - reject the signature
}

// Zeroize (mandatory after every completed operation)
write(ADDR_CTRL, ZEROIZE_CMD);
// Wait for the core to be ready again (STATUS flag should be 2'b01)
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}

// Return the outputs
return verify_pass;
```

## Keygen + Signing with Streaming Message

Combines keygen and signing with a streamed message.

```cpp
Input:
    param_set
    seed
    sign_rnd
    entropy
    ctx_size
    ctx
    msg[]           // arbitrary-length message, streamed one dword at a time

Output:
    signature

// Wait for the core to be ready (STATUS flag should be 2'b01, i.e., READY=1, VALID=0)
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}

// Select the parameter set before loading any input register
write(ADDR_CTRL, PARAM_SET(param_set));

// Feed the non-message inputs
write(ADDR_SEED, seed);
write(ADDR_SIGN_RND, sign_rnd);
write(ADDR_ENTROPY, entropy);
write(ADDR_CTX_SIZE, ctx_size);
write(ADDR_CTX, ctx);

// Trigger the core for performing Keygen + Signing with streaming message
// CTRL = KEYGEN_SIGN_CMD | STREAM_MSG | PARAM_SET(param_set)
write(ADDR_CTRL, KEYGEN_SIGN_CMD | STREAM_MSG | PARAM_SET(param_set));  // (STATUS flag will be changed to 2'b00)

// Wait for MSG_STREAM_READY (STATUS bit [2]), or for ERROR
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS) & (MSG_STREAM_READY | STATUS_ERROR);
}
if (read_data & STATUS_ERROR) {
    write(ADDR_CTRL, ZEROIZE_CMD);  // operation failed; no output is valid
    return error;
}

// Set MSG_STROBE to 0xF to indicate full dwords
write(ADDR_MSG_STROBE, 0xF);

// Stream each full dword of the message through MSG[0]
for (i = 0; i < msg_full_dwords; i++) {
    write(ADDR_MSG[0], msg[i]);
}

// Terminate the stream (see Signing with Streaming Message for details)
write(ADDR_MSG_STROBE, last_strobe);
write(ADDR_MSG[0], last_dword);

// Wait for the operation to complete (STATUS flag should be 2'b10, i.e., READY=0, VALID=1).
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}
if (read_data & STATUS_ERROR) {
    write(ADDR_CTRL, ZEROIZE_CMD);  // operation failed; no output is valid
    return error;
}

// Reading the outputs
signature = read(ADDR_SIGNATURE);

// Zeroize (mandatory after every completed operation)
write(ADDR_CTRL, ZEROIZE_CMD);
// Wait for the core to be ready again (STATUS flag should be 2'b01)
read_data = 0;
while (read_data == 0) {
    read_data = read(ADDR_STATUS);
}

// Return the output (signature)
return signature;
```

# Performance and Area Results

## ML-DSA-87

The performance results for two operational frequencies, 400 MHz and 600 MHz, are presented in terms of latency (clock cycles [CCs]), time [ms], and performance [IOPS] as follows:

|                       |                       | Freq [MHz]            |           400 |                        |     |           600 |                        |
| --------------------- | --------------------- | --------------------- | ------------: | ---------------------- | --- | ------------: | ---------------------- |
| **"Unprotected"**     | **v2.0 Latency [CC]** | **v3.0 Latency [CC]** | **Time [ms]** | **Performance [IOPS]** |     | **Time [ms]** | **Performance [IOPS]** |
| **Keygen**            | 15,600                | 15,199                |         0.038 | 26,318                 |     |         0.025 | 39,476                 |
| **Signing (1 round)** | 26,600                | 35,012                |         0.088 | 11,425                 |     |         0.058 | 17,137                 |
| **Signing (Ave)**     | 106,400               | 115,093               |         0.288 | 3,475                  |     |         0.192 | 5,213                  |
| **Verifying**         | 18,800                | 18,252                |         0.046 | 21,915                 |     |         0.030 | 32,873                 |


**NOTE:** Masking countermeasures are implemented at the architectural level: shares are produced by [`abr_splitter.sv`](../src/abr_libs/rtl/abr_splitter.sv), processed by two parallel NTT engines (`NTT[0]` on `share0`, `NTT[1]` on `share1`), and recombined inline at each unmasked consumer via the shared [`abr_recombiner.sv`](../src/abr_libs/rtl/abr_recombiner.sv) primitive. The build-time `MASKING_EN` parameter selects between the protected (`MASKING_EN=1`) and unprotected (`MASKING_EN=0`) configurations at elaboration. See [AdamsBridgeSCA.md](./AdamsBridgeSCA.md) for the side-channel countermeasure overview.

Arithmetic masking (`MASKING_EN = 1`) adds no cycles; its cost is area. The masked Keccak (`SHA3_MASKING_EN = 1`, default) adds latency to operations that hash secret data (about 15% for keygen and 9-11% for signing); verification uses no masked operations and is unchanged. The "Protected" configuration below uses `MASKING_EN = 1` and `SHA3_MASKING_EN = 1`:

|                       |                       | Freq [MHz]            |           400 |                        |     |           600 |                        |
| --------------------- | --------------------- | --------------------- | ------------: | ---------------------- | --- | ------------: | ---------------------- |
| **"Protected"**       | **v2.0 Latency [CC]** | **v3.0 Latency [CC]** | **Time [ms]** | **Performance [IOPS]** |     | **Time [ms]** | **Performance [IOPS]** |
| **Keygen**            | 15,600                | 17,428                |         0.044 | 22,952                 |     |         0.029 | 34,427                 |
| **Signing (1 round)** | 36,700                | 38,036                |         0.095 | 10,516                 |     |         0.063 | 15,775                 |
| **Signing (Ave)**     | 146,800               | 126,937               |         0.317 | 3,151                  |     |         0.212 | 4,727                  |
| **Verifying**         | 18,800                | 18,252                |         0.046 | 21,915                 |     |         0.030 | 32,873                 |



- Latency is measured in RTL simulation with `SRAM_LATENCY = 1`, from the rising to the falling edge of the core busy indication, and excludes register input loading and output readback. The "Unprotected" configuration uses `MASKING_EN = 0` and `SHA3_MASKING_EN = 0`.
- Time and performance columns are computed from the v3.0 latency. The v2.0 columns are the Rev 2p0 published results, kept for comparison.
- Signing latency depends on the number of rejection-sampling rounds (FIPS 204 average for ML-DSA-87: 3.85). For v3.0, "Signing (Ave)" is a measured 4-round signature, and "Signing (1 round)" is derived from it: each additional round adds 26,694 cycles (unprotected) or 29,634 cycles (protected). The v2.0 "Signing (Ave)" was estimated as 4 x "Signing (1 round)".
- CNSA 2.0 only allows the highest security level (Level-5) for PQC, which is
  ML-DSA-87, and that is the reset default of the `PARAM_SET` field. The latency
  figures in this section are measured at ML-DSA-87. ML-DSA-44 and ML-DSA-65 are
  also supported; their latency is not reported here.
- For total Adams Bridge area results, see the Area Results section in [AdamsBridgeHardwareSpecification.md](AdamsBridgeHardwareSpecification.md).
- The design is converging today at 600MHz at low, med & high voltage corners. (We have noticed the design converging to 1 GHz on a latest process node.)

### Signing performance

The signing operation is the most time-consuming part of the MLDSA algorithm. However, it is not constant-time due to the inherent nature of ML-DSA. The signing process involves a loop that continues until all validity checks are passed. The number of iterations depends on the provided privkey, message, and sign_rnd.

According to FIPS 204 recommendations, there is no mechanism to interrupt the signing loop. Nevertheless, for the ML-DSA-87 parameter set, the average number of required loops is 3.85. 

# Proposed architecture

The value of k and l is determined based on the security level of the system defined by NIST as follows:

| Algorithm Name | Security Level | k   | l   |
| :------------- | :------------- | :-- | :-- |
| ML-DSA-44      | Level-2        | 4   | 4   |
| ML-DSA-65      | Level-3        | 6   | 5   |
| ML-DSA-87      | Level-5        | 8   | 7   |

In the hardware design, using an instruction-set processor yields a smaller, simpler, and more controllable design. By fine-tuning hardware acceleration, we achieve efficiency without excessive logic overhead. We implement all computation blocks in hardware while maintaining flexibility for future extensions. This adaptability proves crucial in a rapidly evolving field like post-quantum cryptography (PQC), even amidst existing HW architectures.

The Customized Instruction-Set Cryptography Engine is designed to provide efficient cryptographic operations while allowing flexibility for changes in NIST ML-DSA standards and varying security levels. This proposal outlines the architecture, instruction set design, sequencer functionality, and hardware considerations for the proposed architecture. This architecture is typically implemented as an Intellectual Property (IP) core within an FPGA or ASIC, featuring a pipelined design for streamlined execution and interfaces for seamless communication with the host processor.

In our proposed architecture, we define specific instructions for various submodules, including SHAKE256, SHAKE128, NTT, INTT, etc. Each instruction is associated with an opcode and operands. By customizing these instructions, we can tailor the engine's behavior to different security levels.

To execute the required instructions, a high-level controller acts as a sequencer, orchestrating a precise sequence of operations. Within the architecture, several memory blocks are accessible to submodules. However, it's the sequencer's responsibility to provide the necessary memory addresses for each operation. Additionally, the sequencer handles instruction fetching, decoding, operand retrieval, and overall data flow management.

The high-level architecture of Adams Bridge controller is illustrated as follows:

![A diagram of a diagramDescription automatically generated](./images/MLDSA/image3.png)

## Keccak architecture

Hashing operation takes a significant portion of PQC latency. All samplers need to be fed by hashing functions. i.e., SHAKE128 and SHAKE256. Therefore, to improve the efficiency of the implementation, one should increase efficiency on the Keccak core, providing higher throughput using fewer hardware resources. Keccak core requires 24 rounds of the sponge function computation. We develop a dedicated SIPO (serial-in, parallel-out) and PISO (parallel-in, serial-out) for interfacing with this core in its input and output, respectively.

We propose an approach to design hardware rejection sampling architecture, which can offer more efficiency. This approach enables us to cascade the Keccak unit to rejection sampler and polynomial multiplication units that results in avoiding the memory access.

In our optimized architecture, to reduce the failure probability due to the non-deterministic pattern of rejection sampling and avoid any stall cycle in polynomial multiplication, we use a FIFO to store sampled coefficients that match the speed of polynomial multiplication. The proposed sampler works in parallel with the Keccak core. Therefore, the latency for sampling unit is absorbed within the latency for a concurrently running Keccak core. 

In the input side, there are two different situations:

1) The given block from SIPO is the last absorbing round.  
   In this situation, the output PISO buffer should receive the Keccak state.  
2) The given block from SIPO is not the last absorbing round.  
   In this situation, the output PISO buffer should not receive the Keccak state. However, the next input block from SIPO needs to be XORed with the Keccak state.

There are two possible scenarios when the Keccak state has to be saved in the PISO buffer on the output side:

1) PISO buffer EMPTY flag is not set.  
   In this situation, Keccak should hold on and maintain the current state until EMPTY is activated and transfer the state into PISO buffer.  
2) PISO buffer EMPTY flag is set.  
   In this situation, the state can be transferred to PISO buffer and the following round of Keccak (if any) can be started.

### PISO Buffer

The output of the Keccak unit is used to feed four different samplers at varying data rates. The Parallel in Serial out buffer is a generic buffer that can take the full width of the Keccak state and deliver it to the sampler units at the appropriate data rates.

Input data from the Keccak can come at 1088 or 1344 bits per clock. During expand mask operation, the buffer needs to be written from a write pointer while valid data remains in the buffer. All other modes only require writing the full Keccak state into the buffer when it is empty.

Output data rate varies \- 32 bits for RejBounded and SampleInBall, 80 bits for Expand Mask and 120 bits for SampleRejq.

## Expand Mask architecture

Dilithium samples the polynomials that make up the vectors and matrices independently, using a fixed seed value and a nonce value that increases the security as the input for Keccak. Keccak is used to take these seed and nonce and generate random stream bits. 

Expand Mask takes γ\-bits (20-bit for ML-DSA-87) and samples a vector such that all coefficients are in range of \[-γ\+1, γ\]. It continues to sample all required coefficients, n=256, for a polynomial. 

After sampling a polynomial with 256 coefficients, nonce will be changed and a new random stream will be generated using Keccak core and will be sampled by expand mask unit.

The output of this operation results in a l different polynomial while each polynomial includes 256 coefficients.

y1,0  y1,l-1 

Expand Mask is used in signing operation of Dilithium. The output of expand mask sampler is stored into memory and will be used as an input for NTT module.

We propose an architecture to remove the cost of memory access since NTT needs input in a specific format, i.e., 4 coefficients per each memory address. To achieve this, we need to have a balanced throughput between all these modules to avoid large buffering or conflict between them.

High-level architecture is illustrated as follows:

![A diagram of a systemDescription automatically generated](./images/MLDSA/image4.png)

### Keccak interface to Expand Mask

Keccak is used in SHAKE-256 configuration for expand mask operation. Hence, it will take the input data and generate 1088-bit output after each round. We propose implementing of Keccak while each round takes 12 cycles. The format of input data is as follows:

Input data \= ρ' | n

Where ρ'    is seed with 512-bits, n=κ+r   is the 16-bit nonce that will be incremented for each polynomial (r++) or if the signature is rejected by validity checks (\++).

Since each   bits (20-bit in for ML-DSA-87) is used for one coefficient, 256\*20=5120 bits are required for one polynomial which needs 5 rounds (5120/1088=4.7) of Keccak. 

To sample l polynomial (l=7 for ML-DSA-87), we need a total of 5\*7 \= 35 rounds of Keccak. 

There are two paths for Keccak input. While the input can be set by controller for new nonce in the case of next polynomial or rejected signature, the loop path is used to rerun Keccak for completing the current sampling process with l polynomial.

Expand mask cannot take all 1088-bit output parallelly since it makes hardware architecture too costly and complex, and also there is no other input from Keccak for the next 12 cycles. Therefore, we propose a parallel-input serial-output (PISO) unit in between to store the Keccak output and feed rejection unit sequentially.

### Expand Mask

This unit takes data from the output of SHAKE-256 stored in a PISO buffer. The required cycles for this unit is 4.7 rounds of Keccak for one polynomial and 35 rounds of Keccak for all required polynomial (l polynomial which l=7 for ML-DSA-87). 

In our optimized architecture, this unit works in parallel with the Keccak core. Therefore, the latency for expand mask is absorbed within the latency for a concurrently running Keccak core. 

Our proposed NTT unit takes four coefficients per cycle from one memory address. It helps to avoid memory access challenges and make the control logic too complicated. This implies that the optimal speed of the expand mask module is to sample four coefficients per cycle.

There are 4 rejection sampler circuits corresponding to each 20-bit input. The total coefficient after each round of Keccak is 1088/20 \= 54.4 coefficients. We keep expand mask unit working in all cycles and generating 4 coefficients per cycle without any interrupt. That means 12\*4=48 coefficients can be processed during each Keccak round. 

![](./images/MLDSA/image5.png)

After 12 cycles, 48 coefficients are processed by the expand mask unit, and there are still 128-bit inside PISO. To maximize the utilization factor of our hardware resources, Keccak core will check the PISO status. If PISO contains 4 coefficients or more (the required inputs for expand mask unit), EMPTY flag will not be set, and Keccak will wait until the next cycle. Hence, expand mask unit takes 13 cycles to process 52 coefficients, and the last 48-bit will be combined with the next Keccak round to be processed.

![A diagram of a computer componentDescription automatically generated](./images/MLDSA/image6.png)

### Performance of Expand Mask

Sampling a polynomial with 256 coefficients takes 256/4=64 cycles. The first round of Keccak needs 12 cycles, and the rest of Keccak operation will be parallel with expand mask operation. 

For a complete expand mask for Dilithium ML-DSA-87 with 7 polynomials, 7\*64+12=460 cycles are required using sequential operation. However, our design can be duplicated to enable parallel sampling for two different polynomials. Having two parallel design results in 268 cycles, while three parallel design results in 204 cycles at the cost of more resource utilization.

## NTT architecture

The most computationally intensive operation in lattice-based PQC schemes is polynomial multiplication which can be accelerated using NTT. However, NTT is still a performance bottleneck in lattice-based cryptography. We propose improved NTT architecture with highly efficient modular reduction. This architecture supports NTT, INTT, and point-wise multiplication (PWM) to enhance the design from resource sharing point-of-view while reducing the pre-processing cost of NTT and post-processing cost of INTT. 

Our NTT architecture exploits a merged-layer NTT technique using two pipelined stages with two parallel cores in each stage level, making 4 butterfly cores in total. Our proposed parallel pipelined butterfly cores enable us to perform Radix-4 NTT/INTT operation with 4 parallel coefficients. While memory bandwidth limits the efficiency of the butterfly operation, we use a specific memory pattern to store four coefficients per address. 

An NTT operation can be regarded as an iterative operation by applying a sequence of butterfly operations on the input polynomial coefficients. A butterfly operation is an arithmetic operation that combines two coefficients to obtain two outputs. By repeating this process for different pairs of coefficients, the NTT operation can be computed in a logarithmic number of steps. 

Cooley-Tukey (CT) and Gentleman-Sande (GS) butterfly configurations can be used to facilitate NTT/INTT computation. The bit-reverse function reverses the bits of the coefficient index. However, the bit-reverse permutation can be skipped by using CT butterfly for NTT and GS for INTT.

![A diagram of a butterflyDescription automatically generated](./images/MLDSA/image7.png)

We propose a merged NTT architecture using dual radix-4 design by employing four pipelined stages with two parallel cores at each stage level. 

The following presents the high-level architecture of our proposed NTT to take advantage of Merged architectural design:

![](./images/MLDSA/image8.png)

The following figure illustrates a 16-point NTT data flow based on our proposed architecture:

![A diagram of a diagramDescription automatically generated](./images/MLDSA/image9.png)

A merged-layer NTT technique uses two pipelined stages with two parallel cores in each stage level, making 4 butterfly cores in total. The parallel pipelined butterfly cores enable us to perform Radix-4 NTT/INTT operation with 4 parallel coefficients. 

However, NTT requires a specific memory pattern that may limit the efficiency of the butterfly operation. For Dilithium use case, there are n=256 coefficients per polynomial that requires log n=8 layers of NTT operations. Each butterfly unit takes two coefficients while difference between the indexes is 28-i in ith stage. That means for the first stage, the given indexes for each butterfly unit are (k, k+128):

Stage 1 input indexes: {(0, 128), {1, 129), (2, 130), …, (127, 255)}

Stage 2 input indexes: {(0, 64), {1, 65), (2, 66), …, (63, 127), (128, 192), (129, 193), …, (191, 255)}

…

Stage 8 input indexes: {(0, 1), {2, 3), (4, 5), …, (254, 255)}

There are several considerations for that:

- We need access to 4 coefficients per cycle to match the throughput into 2×2 butterfly units.  
- An optimized architecture provides a memory with only one reading port, and one writing port.  
- Based on the previous two notes, each memory address contains 4 coefficients.  
- The initial coefficients are produced sequentially by Keccak and samplers. Specifically, they begin with 0 and continue incrementally up to 255\. Hence, at the very beginning cycle, the memory contains (0, 1, 2, 3\) in the first address, (4, 5, 6, 7\) in second address, and so on.  
- The cost of in-place memory relocation to align the memory content is not negligible. Particularly, it needs to be repeated for each stage.

While memory bandwidth limits the efficiency of the butterfly operation, we use a specific memory pattern to store four coefficients per address.  

We propose a pipeline architecture the read memory in a particular pattern and using a set of buffers, the corresponding coefficients are fed into NTT block. 

The initial memory contains the indexes as follows:

| Address | Initial Memory Content |     |     |     |
| ------- | ---------------------- | --- | --- | --- |
|         |                        |     |     |     |
| 0       | 0                      | 1   | 2   | 3   |
| 1       | 4                      | 5   | 6   | 7   |
| 2       | 8                      | 9   | 10  | 11  |
| 3       | 12                     | 13  | 14  | 15  |
| 4       | 16                     | 17  | 18  | 19  |
| 5       | 20                     | 21  | 22  | 23  |
| 6       | 24                     | 25  | 26  | 27  |
| 7       | 28                     | 29  | 30  | 31  |
| 8       | 32                     | 33  | 34  | 35  |
| 9       | 36                     | 37  | 38  | 39  |
| 10      | 40                     | 41  | 42  | 43  |
| 11      | 44                     | 45  | 46  | 47  |
| 12      | 48                     | 49  | 50  | 51  |
| 13      | 52                     | 53  | 54  | 55  |
| 14      | 56                     | 57  | 58  | 59  |
| 15      | 60                     | 61  | 62  | 63  |
| 16      | 64                     | 65  | 66  | 67  |
| 17      | 68                     | 69  | 70  | 71  |
| 18      | 72                     | 73  | 74  | 75  |
| 19      | 76                     | 77  | 78  | 79  |
| 20      | 80                     | 81  | 82  | 83  |
| 21      | 84                     | 85  | 86  | 87  |
| 22      | 88                     | 89  | 90  | 91  |
| 23      | 92                     | 93  | 94  | 95  |
| 24      | 96                     | 97  | 98  | 99  |
| 25      | 100                    | 101 | 102 | 103 |
| 26      | 104                    | 105 | 106 | 107 |
| 27      | 108                    | 109 | 110 | 111 |
| 28      | 112                    | 113 | 114 | 115 |
| 29      | 116                    | 117 | 118 | 119 |
| 30      | 120                    | 121 | 122 | 123 |
| 31      | 124                    | 125 | 126 | 127 |
| 32      | 128                    | 129 | 130 | 131 |
| 33      | 132                    | 133 | 134 | 135 |
| 34      | 136                    | 137 | 138 | 139 |
| 35      | 140                    | 141 | 142 | 143 |
| 36      | 144                    | 145 | 146 | 147 |
| 37      | 148                    | 149 | 150 | 151 |
| 38      | 152                    | 153 | 154 | 155 |
| 39      | 156                    | 157 | 158 | 159 |
| 40      | 160                    | 161 | 162 | 163 |
| 41      | 164                    | 165 | 166 | 167 |
| 42      | 168                    | 169 | 170 | 171 |
| 43      | 172                    | 173 | 174 | 175 |
| 44      | 176                    | 177 | 178 | 179 |
| 45      | 180                    | 181 | 182 | 183 |
| 46      | 184                    | 185 | 186 | 187 |
| 47      | 188                    | 189 | 190 | 191 |
| 48      | 192                    | 193 | 194 | 195 |
| 49      | 196                    | 197 | 198 | 199 |
| 50      | 200                    | 201 | 202 | 203 |
| 51      | 204                    | 205 | 206 | 207 |
| 52      | 208                    | 209 | 210 | 211 |
| 53      | 212                    | 213 | 214 | 215 |
| 54      | 216                    | 217 | 218 | 219 |
| 55      | 220                    | 221 | 222 | 223 |
| 56      | 224                    | 225 | 226 | 227 |
| 57      | 228                    | 229 | 230 | 231 |
| 58      | 232                    | 233 | 234 | 235 |
| 59      | 236                    | 237 | 238 | 239 |
| 60      | 240                    | 241 | 242 | 243 |
| 61      | 244                    | 245 | 246 | 247 |
| 62      | 248                    | 249 | 250 | 251 |
| 63      | 252                    | 253 | 254 | 255 |

Suppose memory is read in this pattern:

Addr: 0, 16, 32, 48, 1, 17, 33, 49, …, 15, 31, 47, 63

The input goes to the customized buffer architecture as follows:

|  0  |  →  |     |     |     |     |     |     |     |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
|  1  |     |     |     |     |     |     |     |     |
|  2  |     |     |     |     |     |     |     |     |
|  3  |     |     |     |     |     |     |     |     |

Cycle 0 reading address 0

| 64  |  →  |     |     |     |  0  |     |     |     |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 65  |     |     |     |  1  |     |     |     |     |
| 66  |     |     |  2  |     |     |     |     |     |
| 67  |     |  3  |     |     |     |     |     |     |

Cycle 1 reading address 16

| 128 |  →  |     |     |     | 64  |  0  |     |     |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 129 |     |     |     | 65  |  1  |     |     |     |
| 130 |     |     | 66  |  2  |     |     |     |     |
| 131 |     | 67  |  3  |     |     |     |     |     |

Cycle 2 reading address 32

| 192 |  →  |     |     |     | 128 | 64  |  0  |     |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 193 |     |     |     | 129 | 65  |  1  |     |     |
| 194 |     |     | 130 | 66  |  2  |     |     |     |
| 195 |     | 131 | 67  |  3  |     |     |     |     |

Cycle 3 reading address 48

|  4  |  →  |     |     |     | 192 | 128 | 64  |  0  |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
|  5  |     |     |     | 193 | 129 | 65  |  1  |     |
|  6  |     |     | 194 | 130 | 66  |  2  |     |     |
|  7  |     | 195 | 131 | 67  |  3  |     |     |     |

Cycle 4 reading address 1

| 68  |  →  |     |     |     |  4  | 192 | 128 | 64  |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 69  |     |     |     |  5  | 193 | 129 | 65  |  1  |
| 70  |     |     |  6  | 194 | 130 | 66  |  2  |     |
| 71  |     |  7  | 195 | 131 | 67  |  3  |     |     |

Cycle 5 reading address 17

The highlighted value in the first buffer contains the required coefficients for our butterfly units, i.e., (0, 128\) and (64, 192). Since we merged the 1 and second layers of NTT stages, the output of the first parallel butterfly units need to exchange one coefficient and then the required input for the second parallel set of butterfly units is ready, i.e., (0, 64\) and (128, 192).

After completing the first round of operation including NTT stage 1 and 2, the memory contains the following data:

| Address | Memory Content after 1&2 stages |     |     |     |
| ------- | ------------------------------- | --- | --- | --- |
|         |                                 |     |     |     |
| 0       | 0                               | 64  | 128 | 192 |
| 1       | 1                               | 65  | 129 | 193 |
| 2       | 2                               | 66  | 130 | 194 |
| 3       | 3                               | 67  | 131 | 195 |
| 4       | 4                               | 68  | 132 | 196 |
| 5       | 5                               | 69  | 133 | 197 |
| 6       | 6                               | 70  | 134 | 198 |
| 7       | 7                               | 71  | 135 | 199 |
| 8       | 8                               | 72  | 136 | 200 |
| 9       | 9                               | 73  | 137 | 201 |
| 10      | 10                              | 74  | 138 | 202 |
| 11      | 11                              | 75  | 139 | 203 |
| 12      | 12                              | 76  | 140 | 204 |
| 13      | 13                              | 77  | 141 | 205 |
| 14      | 14                              | 78  | 142 | 206 |
| 15      | 15                              | 79  | 143 | 207 |
| 16      | 16                              | 80  | 144 | 208 |
| 17      | 17                              | 81  | 145 | 209 |
| 18      | 18                              | 82  | 146 | 210 |
| 19      | 19                              | 83  | 147 | 211 |
| 20      | 20                              | 84  | 148 | 212 |
| 21      | 21                              | 85  | 149 | 213 |
| 22      | 22                              | 86  | 150 | 214 |
| 23      | 23                              | 87  | 151 | 215 |
| 24      | 24                              | 88  | 152 | 216 |
| 25      | 25                              | 89  | 153 | 217 |
| 26      | 26                              | 90  | 154 | 218 |
| 27      | 27                              | 91  | 155 | 219 |
| 28      | 28                              | 92  | 156 | 220 |
| 29      | 29                              | 93  | 157 | 221 |
| 30      | 30                              | 94  | 158 | 222 |
| 31      | 31                              | 95  | 159 | 223 |
| 32      | 32                              | 96  | 160 | 224 |
| 33      | 33                              | 97  | 161 | 225 |
| 34      | 34                              | 98  | 162 | 226 |
| 35      | 35                              | 99  | 163 | 227 |
| 36      | 36                              | 100 | 164 | 228 |
| 37      | 37                              | 101 | 165 | 229 |
| 38      | 38                              | 102 | 166 | 230 |
| 39      | 39                              | 103 | 167 | 231 |
| 40      | 40                              | 104 | 168 | 232 |
| 41      | 41                              | 105 | 169 | 233 |
| 42      | 42                              | 106 | 170 | 234 |
| 43      | 43                              | 107 | 171 | 235 |
| 44      | 44                              | 108 | 172 | 236 |
| 45      | 45                              | 109 | 173 | 237 |
| 46      | 46                              | 110 | 174 | 238 |
| 47      | 47                              | 111 | 175 | 239 |
| 48      | 48                              | 112 | 176 | 240 |
| 49      | 49                              | 113 | 177 | 241 |
| 50      | 50                              | 114 | 178 | 242 |
| 51      | 51                              | 115 | 179 | 243 |
| 52      | 52                              | 116 | 180 | 244 |
| 53      | 53                              | 117 | 181 | 245 |
| 54      | 54                              | 118 | 182 | 246 |
| 55      | 55                              | 119 | 183 | 247 |
| 56      | 56                              | 120 | 184 | 248 |
| 57      | 57                              | 121 | 185 | 249 |
| 58      | 58                              | 122 | 186 | 250 |
| 59      | 59                              | 123 | 187 | 251 |
| 60      | 60                              | 124 | 188 | 252 |
| 61      | 61                              | 125 | 189 | 253 |
| 62      | 62                              | 126 | 190 | 254 |
| 63      | 63                              | 127 | 191 | 255 |

The same process can be applied in the next round to perform NTT stage 3 and 4\.

|  0  |  →  |     |     |     |     |     |     |     |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 64  |     |     |     |     |     |     |     |     |
| 128 |     |     |     |     |     |     |     |     |
| 192 |     |     |     |     |     |     |     |     |

Cycle 0 reading address 0

| 16  |  →  |     |     |     |  0  |     |     |     |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 80  |     |     |     | 64  |     |     |     |     |
| 144 |     |     | 128 |     |     |     |     |     |
| 208 |     | 192 |     |     |     |     |     |     |

Cycle 1 reading address 16

| 32  |  →  |     |     |     | 16  |  0  |     |     |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 96  |     |     |     | 80  | 64  |     |     |     |
| 160 |     |     | 144 | 128 |     |     |     |     |
| 224 |     | 208 | 192 |     |     |     |     |     |

Cycle 2 reading address 32

| 48  |  →  |     |     |     | 32  | 16  |  0  |     |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 112 |     |     |     | 96  | 80  | 64  |     |     |
| 176 |     |     | 160 | 144 | 128 |     |     |     |
| 240 |     | 224 | 208 | 192 |     |     |     |     |

Cycle 3 reading address 48

|  1  |  →  |     |     |     | 48  | 32  | 16  |  0  |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 65  |     |     |     | 112 | 96  | 80  | 64  |     |
| 129 |     |     | 176 | 160 | 144 | 128 |     |     |
| 193 |     | 240 | 224 | 208 | 192 |     |     |     |

Cycle 4 reading address 1

| 17  |  →  |     |     |     |  1  | 48  | 32  | 16  |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 81  |     |     |     | 65  | 112 | 96  | 80  | 64  |
| 145 |     |     | 129 | 176 | 160 | 144 | 128 |     |
| 209 |     | 193 | 240 | 224 | 208 | 192 |     |     |

Cycle 5 reading address 17

After completing all stages, the memory contents would be as follows:

| Address | Memory Content after Stage 7&8 |     |     |     |
| ------- | ------------------------------ | --- | --- | --- |
|         |                                |     |     |     |
| 0       | 0                              | 1   | 2   | 3   |
| 1       | 4                              | 5   | 6   | 7   |
| 2       | 8                              | 9   | 10  | 11  |
| 3       | 12                             | 13  | 14  | 15  |
| 4       | 16                             | 17  | 18  | 19  |
| 5       | 20                             | 21  | 22  | 23  |
| 6       | 24                             | 25  | 26  | 27  |
| 7       | 28                             | 29  | 30  | 31  |
| 8       | 32                             | 33  | 34  | 35  |
| 9       | 36                             | 37  | 38  | 39  |
| 10      | 40                             | 41  | 42  | 43  |
| 11      | 44                             | 45  | 46  | 47  |
| 12      | 48                             | 49  | 50  | 51  |
| 13      | 52                             | 53  | 54  | 55  |
| 14      | 56                             | 57  | 58  | 59  |
| 15      | 60                             | 61  | 62  | 63  |
| 16      | 64                             | 65  | 66  | 67  |
| 17      | 68                             | 69  | 70  | 71  |
| 18      | 72                             | 73  | 74  | 75  |
| 19      | 76                             | 77  | 78  | 79  |
| 20      | 80                             | 81  | 82  | 83  |
| 21      | 84                             | 85  | 86  | 87  |
| 22      | 88                             | 89  | 90  | 91  |
| 23      | 92                             | 93  | 94  | 95  |
| 24      | 96                             | 97  | 98  | 99  |
| 25      | 100                            | 101 | 102 | 103 |
| 26      | 104                            | 105 | 106 | 107 |
| 27      | 108                            | 109 | 110 | 111 |
| 28      | 112                            | 113 | 114 | 115 |
| 29      | 116                            | 117 | 118 | 119 |
| 30      | 120                            | 121 | 122 | 123 |
| 31      | 124                            | 125 | 126 | 127 |
| 32      | 128                            | 129 | 130 | 131 |
| 33      | 132                            | 133 | 134 | 135 |
| 34      | 136                            | 137 | 138 | 139 |
| 35      | 140                            | 141 | 142 | 143 |
| 36      | 144                            | 145 | 146 | 147 |
| 37      | 148                            | 149 | 150 | 151 |
| 38      | 152                            | 153 | 154 | 155 |
| 39      | 156                            | 157 | 158 | 159 |
| 40      | 160                            | 161 | 162 | 163 |
| 41      | 164                            | 165 | 166 | 167 |
| 42      | 168                            | 169 | 170 | 171 |
| 43      | 172                            | 173 | 174 | 175 |
| 44      | 176                            | 177 | 178 | 179 |
| 45      | 180                            | 181 | 182 | 183 |
| 46      | 184                            | 185 | 186 | 187 |
| 47      | 188                            | 189 | 190 | 191 |
| 48      | 192                            | 193 | 194 | 195 |
| 49      | 196                            | 197 | 198 | 199 |
| 50      | 200                            | 201 | 202 | 203 |
| 51      | 204                            | 205 | 206 | 207 |
| 52      | 208                            | 209 | 210 | 211 |
| 53      | 212                            | 213 | 214 | 215 |
| 54      | 216                            | 217 | 218 | 219 |
| 55      | 220                            | 221 | 222 | 223 |
| 56      | 224                            | 225 | 226 | 227 |
| 57      | 228                            | 229 | 230 | 231 |
| 58      | 232                            | 233 | 234 | 235 |
| 59      | 236                            | 237 | 238 | 239 |
| 60      | 240                            | 241 | 242 | 243 |
| 61      | 244                            | 245 | 246 | 247 |
| 62      | 248                            | 249 | 250 | 251 |
| 63      | 252                            | 253 | 254 | 255 |

The proposed method saves the time needed for shuffling and reordering, while using only a little more memory.

With this memory access pattern, writes to the memory are in order (0, 1, 2, 3, etc) while reads wraparound with a step of 16 (0, 16, 32 48, 1, 17, 33, 49, etc). Hence, there will be a memory conflict where writes to addresses take place before the data is read and provided to the butterfly 2x2 module. To resolve this, a set of 3 base addresses are given to the NTT module – src address, interim address and dest address that belong to 3 separate sections in memory. The NTT module will access the memory with the appropriate base address for each round as follows:

| Round | Read base address | Write base address |
| :---- | :---------------- | :----------------- |
| 0     | src               | interim            |
| 1     | interim           | dest               |
| 2     | dest              | interim            |
| 3     | interim           | dest               |

At the end of NTT operation, results must be located in the section with the dest base address. This will also provide the benefit of preserving the original input for later use in keygen or signing operations. The same memory access pattern is followed for INTT operation as well. Note that Adam’s bridge controller may choose to make src and dest base addresses the same to save on memory usage, when original coefficients need not be preserved. In this case, the requirement is still to have a separate interim base address to avoid memory conflicts during NTT operation.

#### Modular Reduction in NTT

The modular addition/subtraction in hardware platform can be implemented by one additional subtraction/addition operations, as follows:

![](./images/MLDSA/image10.png)

However, modular multiplication can be implemented using different techniques. The commonly used Barrett reduction and Montgomery reduction require additional multiplications and are more suitable for the non-specific modulus. Furthermore, Montgomery reduction needs two more steps to convert all inputs from normal domain to Montgomery domain and then convert back the results into normal domain. This conversation increases the latency of NTT operations and does not lead to the best performance. Hence, Barrett reduction and Montgomery reduction are expensive in time and hardware resources.

![A diagram of a circle with arrowsDescription automatically generated](./images/MLDSA/image11.png)

For Dilithium hardware accelerator, we can customize the reduction architecture based on the prime value of the scheme with q= 8,380,417 to design a hardware-friendly architecture that increase the efficiency of computation. The value of q can be presented by: 

q=8,380,417=223-213+1

For the modular operation we have:

223=213-1 mod q

Suppose that all input operands are less than q, we have:

0≤a,b\<q

z=a.b\<q2=46'h3FE0\_04FF\_C001

Based on 223=213-1 mod q, we can rewrite the equation as follows:

z=223z45:23+z22:0=213z45:23-z45:23+z22:0=223z45:33+213z32:23-z45:23+z22:0=213z45:33-z45:33+213z32:23-z45:23+z22:0=223z45:43+213z42:33-z45:33+213z32:23-z45:23+z22:0=213z45:43-z45:43+213z42:33-z45:33+213z32:23-z45:23+z22:0=213z45:43+z42:33+z32:23+-z45:43-z45:33-z45:23+z22:0=213z45:43+z42:33+z32:23+z22:13+-z45:43-z45:33-z45:23+z12:0=213c-(z45:43+z45:33+z45:23)+z\[12:0\]

Where:

c=z45:43+z42:33+z32:23+z\[22:13\]\<212

The value of c has 12 bits, and we can rewrite it as follows:

213c11:0=223c11:10+213c9:0=213c11:10-c11:10+213c9:0=213d-c11:10

d=c11:10+c9:0

So, the value of z mod q is as follows:

z=213c-z45:43+z45:33+z45:23+z12:0=213d+z12:0-z45:43+z45:33+z45:23+c11:10=213d+z12:0-e

Where:

e=z45:43+z45:33+z45:23+c11:10=f+z45:23 mod q

f\[14:0\]=z45:43+z45:33+c11:10

We use a modular addition for f+z45:23 to keep it less than q. This modular addition has one stage delay.

The addition between 213d and z12:0 can be implemented by concatenating since the first 13 bits of d are zero as follows:

g23:0=213d+z12:0=d10:0||z\[12:0\]

Since the result has more than 23 bits, we perform a modular addition to keep it less than q. For that, the regular modular addition will be replaced by the following architecture while c0=g23, r0=g\[22:0\]. In other words, c0=d10, r0\[22:0\]=d9:0||z\[12:0\]

![A diagram of a circle with arrowsDescription automatically generated](./images/MLDSA/image12.png)

The following figure shows the architecture of this reduction technique. As one can see, these functions do not need any multiplications in hardware and can be achieved by shifter and adder.

![A diagram of a computerDescription automatically generated](./images/MLDSA/image13.png)

The modular multiplication is implemented with a 3-stage pipeline architecture. At the first pipeline stage, z=a·b is calculated. At the second pipeline stage, f+z\[45:23\] and 213d+z12:0 are calculated in parallel. At the third pipeline stage, a modular subtraction is executed to obtain the result and the result is output.

We do not need extra multiplications for our modular reduction, unlike Barrett and Montgomery algorithms. The operations of our reduction do not depend on the input data and do not leak any information. Our reduction using the modulus q= 8,380,417 is fast, efficient and constant-time.

### Performance of NTT

For a complete NTT operation with 8 layers, i.e., n \= 256, the proposed architecture takes 82=4      rounds. Each round involves 2564=64 operations in pipelined architecture. Hence, the latency of each round is equal to 64 (read from memory) \+ 8 (2 sequential butterfly latency) \+ 4 (input buffer latency) \+ 2 (wait between each two stages) \= 78 cycles. 

Round 0: stage 0 & 1 

Round 1: stage 2 & 3

Round 2: stage 4 & 5

Round 3: stage 6 & 7

The total latency would be 4×78=312 cycles.

For a complete NTT/INTT operation for Dilithium ML-DSA-87 with 7 or 8 polynomials, 7\*312=2184 or 8\*312=2496 cycles are required. However, our design can be duplicated to enable parallel NTT for two different polynomials. Having two parallel design results in 1248 cycles.

### NTT shuffling countermeasure

The Adams-Bridge NTT engine uses **shuffling** as one of two complementary side-channel countermeasures. Shuffling randomizes the per-coefficient execution order so that any observable side-channel emission cannot be correlated with a specific coefficient index. The reordering is purely a control-path permutation of the read/write address sequence, so it adds no datapath area and no latency overhead. Shuffling is available in all NTT operating modes (`NTT`, `INTT`, `PWM`, `PWM-with-accumulation`, `PWA`, `PWS`) and is gated by the `shuffling_en` field of the active opcode (see [`abr_ctrl_pkg.sv`](../src/abr_top/rtl/abr_ctrl_pkg.sv) opcode definitions).

The shuffling random word is sourced from the top-level LFSR. When `MASKING_EN = 1` two NTT engines are instantiated, and each engine receives an independent `shuffling_rand` slice from the LFSR so that `NTT[0]` and `NTT[1]` execute different permutations of the same logical operation. This prevents trace alignment across the two shares.

Shuffling is the *only* in-NTT countermeasure. The complementary **arithmetic masking** countermeasure (data-domain splitting into two arithmetic shares of each coefficient) is implemented at the architectural level, outside the NTT engine — see [PWM and INTT masking countermeasure](#pwm-and-intt-masking-countermeasure) below.

The pre-shuffle in-order memory layout for one NTT polynomial (4 coefficients per address × 64 addresses = 256 coefficients) is shown in the table below; the shuffler permutes the read/write order over these same addresses.

| Address |     | Memory Content |     |     |     |
| ------- | --- | -------------- | --- | --- | --- |
|         |     |                |     |     |     |
| 0       |     | 0              | 1   | 2   | 3   |
| 1       |     | 4              | 5   | 6   | 7   |
| 2       |     | 8              | 9   | 10  | 11  |
| 3       |     | 12             | 13  | 14  | 15  |
| 4       |     | 16             | 17  | 18  | 19  |
| 5       |     | 20             | 21  | 22  | 23  |
| 6       |     | 24             | 25  | 26  | 27  |
| 7       |     | 28             | 29  | 30  | 31  |
| 8       |     | 32             | 33  | 34  | 35  |
| 9       |     | 36             | 37  | 38  | 39  |
| 10      |     | 40             | 41  | 42  | 43  |
| 11      |     | 44             | 45  | 46  | 47  |
| 12      |     | 48             | 49  | 50  | 51  |
| 13      |     | 52             | 53  | 54  | 55  |
| 14      |     | 56             | 57  | 58  | 59  |
| 15      |     | 60             | 61  | 62  | 63  |
| 16      |     | 64             | 65  | 66  | 67  |
| 17      |     | 68             | 69  | 70  | 71  |
| 18      |     | 72             | 73  | 74  | 75  |
| 19      |     | 76             | 77  | 78  | 79  |
| 20      |     | 80             | 81  | 82  | 83  |
| 21      |     | 84             | 85  | 86  | 87  |
| 22      |     | 88             | 89  | 90  | 91  |
| 23      |     | 92             | 93  | 94  | 95  |
| 24      |     | 96             | 97  | 98  | 99  |
| 25      |     | 100            | 101 | 102 | 103 |
| 26      |     | 104            | 105 | 106 | 107 |
| 27      |     | 108            | 109 | 110 | 111 |
| 28      |     | 112            | 113 | 114 | 115 |
| 29      |     | 116            | 117 | 118 | 119 |
| 30      |     | 120            | 121 | 122 | 123 |
| 31      |     | 124            | 125 | 126 | 127 |
| 32      |     | 128            | 129 | 130 | 131 |
| 33      |     | 132            | 133 | 134 | 135 |
| 34      |     | 136            | 137 | 138 | 139 |
| 35      |     | 140            | 141 | 142 | 143 |
| 36      |     | 144            | 145 | 146 | 147 |
| 37      |     | 148            | 149 | 150 | 151 |
| 38      |     | 152            | 153 | 154 | 155 |
| 39      |     | 156            | 157 | 158 | 159 |
| 40      |     | 160            | 161 | 162 | 163 |
| 41      |     | 164            | 165 | 166 | 167 |
| 42      |     | 168            | 169 | 170 | 171 |
| 43      |     | 172            | 173 | 174 | 175 |
| 44      |     | 176            | 177 | 178 | 179 |
| 45      |     | 180            | 181 | 182 | 183 |
| 46      |     | 184            | 185 | 186 | 187 |
| 47      |     | 188            | 189 | 190 | 191 |
| 48      |     | 192            | 193 | 194 | 195 |
| 49      |     | 196            | 197 | 198 | 199 |
| 50      |     | 200            | 201 | 202 | 203 |
| 51      |     | 204            | 205 | 206 | 207 |
| 52      |     | 208            | 209 | 210 | 211 |
| 53      |     | 212            | 213 | 214 | 215 |
| 54      |     | 216            | 217 | 218 | 219 |
| 55      |     | 220            | 221 | 222 | 223 |
| 56      |     | 224            | 225 | 226 | 227 |
| 57      |     | 228            | 229 | 230 | 231 |
| 58      |     | 232            | 233 | 234 | 235 |
| 59      |     | 236            | 237 | 238 | 239 |
| 60      |     | 240            | 241 | 242 | 243 |
| 61      |     | 244            | 245 | 246 | 247 |
| 62      |     | 248            | 249 | 250 | 251 |
| 63      |     | 252            | 253 | 254 | 255 |

To implement shuffling in NTT, the memory content is divided into 16 chunks. The highlighted section in the memory table above shows the 16 chunk start addresses. For example, the first chunk consists of addresses 0, 16, 32, 48\. Second chunk has 1, 17, 33, 49, and so on. In NTT mode, memory read pattern is 0, 16, 32, 48, 1, 17, 33, 49, etc. The buffer in NTT module is updated to have two sections and is addressable to support INTT shuffling with matched search space as that of NTT mode.

During shuffling, two levels of randomization are done:

1. Chunk order is randomized  
2. Start address within the selected chunk is also randomized. 

With this technique, the search space is 16 ×416=236. For example, if chunk 5 is selected as the starting chunk, the input buffer in NTT mode is configured as below.

|      |      |      |      |
| :--- | :--- | :--- | :--- |
|      |      |      |      |
|      |      |      |      |
|      |      |      |      |
| 2151 | 2140 | 2133 | 2122 |
| 1511 | 1500 | 1493 | 1482 |
| 871  | 860  | 853  | 842  |
| 231  | 220  | 213  | 202  |

Then, the order of execution is randomized for NTT as a second level of randomization. For example, order of execution in NTT mode can be (22, 86, 150, 214), (23, 87, 151, 215), (20, 84, 148, 212), (21, 85, 149, 213). Note that, once a random start address is selected, the addresses increment from that point and wrap around until all 4 sets of coefficients have been processed in order. Similarly, once a random chunk is selected, rest of the chunks are processed in order and wrapped around until all chunks are covered. In this example, chunk processing order is 5, 6, 7, 8, …, 15, 0, 1, 2, 3, 4\. 

For the next chunk, buffer pointer switches to the top half. While the bottom half of the buffer is read and executed, each location of the top half is filled in the same cycle avoiding latency overhead. When all 4 entries of the lower buffer are processed, upper buffer is ready to be fed into BF units.

| 2193 | 2183 | 2173 | 2163 |
| :--- | :--- | :--- | :--- |
| 1552 | 1542 | 1532 | 1522 |
| 911  | 901  | 891  | 881  |
| 270  | 260  | 250  | 240  |
| 2151 | 2140 | 2133 | 2122 |
| 1511 | 1500 | 1493 | 1482 |
| 871  | 860  | 853  | 842  |
| 231  | 220  | 213  | 202  |

![A diagram of a computer programDescription automatically generated](./images/MLDSA/image14.png)

Above figure shows the flow of a shuffled NTT/INTT operation. The shuffler part of the controller is responsible for calculating the correct memory addresses and feed the correct inputs to the BFs.

When shuffling in NTT mode, the memory read and write addresses are computed as shown below.for i in range (0, 4):

    Read address \= chunk \+ (i \* RD\_STEP)

Write address \= chunk \* 4 \+ (rand\_index \* WR\_STEP)

Where rand\_index is the randomized start index of execution order for an NTT operation

E.g. if selected chunk is 5, and rand\_index is 2

    Order of execution is 2, 3, 0, 1

    Read address \= 5 \+ (0\*16), 5 \+ (1\*16), 5+(2\*16), 5+(3\*16) \= 5, 21, 37, 53

    Write address \= (5\*4) \+ (2\*1), (5\*4) \+ (3\*1), (5\*4) \+ (0\*1), (5\*4) \+ (1\*1) \= 22, 23, 20, 21

Figure below shows the additional control logic required to maintain the shuffling mechanism.

![A diagram of a computerDescription automatically generated](./images/MLDSA/image15.png)

The index and chunk are obtained from a random number source. Chunk refers to starting chunk number and index refers to start address within the selected chunk. To account for BF latency, the index and chunk must be delayed appropriately (for our design, this latency is 10 cycles) for use in the controller shuffler logic. 

The general address calculation for NTT is:

mem read addr=chunk+(countregular\*STEPrd)

Since reading memory can be in order, a regular counter is used to read all 4 addresses of the selected chunk.

mem write addr=chunkf10\*4+indexf10\*STEPwr

The buffer address calculation for NTT is:

buffer write addr=countregular

buffer read addr=countindex

Where f10 refers to delayed values by 10 cycles. In this logic, chunk is updated every 4 cycles and buffer pointer is toggled (to top or bottom half) every 4 cycles.

The general address calculation for INTT is:

mem read addr=(chunk\*4)+(index\*STEPrd)

mem write addr=chunkf10+countregular\*STEPwr

Since writing to memory can be in order, a regular counter is used to write all 4 addresses of the selected chunk.

In INTT, index need not be delayed since the BFs consume the coefficients in the next cycle.

The buffer address calculation for INTT is:

buffer write addr=indexf10

buffer read addr=countregular

## Rejection Sampler architecture

Dilithium (or Kyber) samples the polynomials that make up the vectors and matrices independently, using a fixed seed value and a nonce value that increases the security as the input for Keccak. Keccak is used to take these seed and nonce and generate random stream bits. 

Rejection sampler takes 24-bits (12 bits in case of Kyber) and checks if it is less than the prime number *q* \= 223 −213\+1 \= 8380417 (q=3369 in case of Kyber). It continues to sample all required coefficients, n=256, for a polynomial. 

After sampling a polynomial with 256 coefficients, nonce will be changed and a new random stream will be generated using Keccak core and will be sampled by rejection sampling unit.

The output of this operation results in a matrix of polynomial with k rows and l column while each polynomial includes 256 coefficients.

$$
\begin{bmatrix}
A_{0,0} & \cdots & A_{0,l-1} \\
\vdots & \ddots & \vdots \\
A_{k-1,0} & \cdots & A_{k-1,l-1}
\end{bmatrix}
_{k*l}
$$
Rejection sampling is used in all three operations of Dilithium, i.e., keygen, sign, and verify. Since based on the specification of the Dilithium (and Kyber), the sampled coefficients are considered in NTT domain, the output of rejection sampler can directly be used for polynomial multiplication operation, as follows:

$$
\begin{bmatrix}
A_{0,0} & \cdots & A_{0,l-1} \\
\vdots & \ddots & \vdots \\
A_{k-1,0} & \cdots & A_{k-1,l-1}
\end{bmatrix}
\circ
\begin{bmatrix}
s_{1,0} \\
\vdots \\
s_{1,l-1}
\end{bmatrix}
=
\begin{bmatrix}
A_{0,0} \circ s_{1,0} + \cdots + A_{0,l-1} \circ s_{1,l-1} \\
\vdots \\
A_{k-1,0} \circ s_{1,0} + \cdots + A_{k-1,l-1} \circ s_{1,l-1}
\end{bmatrix}
$$

We propose an architecture to remove the cost of memory access from Keccak to rejection sampler, and from rejection sampler to polynomial multiplier. To achieve this, we need to have a balanced throughput between all these modules to avoid large buffering or conflict between them.

High-level architecture is illustrated as follows:

![A diagram of a computer hardware systemDescription automatically generated](./images/MLDSA/image16.png)

### Keccak interface to Rejection Sampler

Keccak is used in SHAKE-128 configuration for rejection sampling operation. Hence, it will take the input data and generates 1344-bit output after each round. We propose implementing of Keccak while each round takes 12 cycles. The format of input data is as follows:

Input data \= ρ | j | i

Where  is seed with 256-bits, i and j are nonce that describes the row and column number of corresponding polynomial A such that:

Ai,j=Rejection\_sampling(Keccak(ρ | j | i))

Since each 24-bit is used for one coefficient, each round of Keccak output provides 1344/24=56 coefficients. To have 256 coefficients for each polynomial (with same seed and nonce), we need to rerun Keccak for at least 5 rounds. 

There are two paths for Keccak input. While the input can be set by controller for each new polynomial, the loop path is used to rerun Keccak for completing the previous polynomial.

Rejection sampler cannot take all 1344-bit output parallelly since it makes hardware architecture too costly and complex, and also there is no other input from Keccak for the next 12 cycles. Therefore, we propose a parallel-input serial-output (PISO) unit in between to store the Keccak output and feed rejection unit sequentially.

### Rejection Sampler

This unit takes data from the output of SHAKE-128 stored in a PISO buffer. The required cycles for this unit are variable due to the non-deterministic pattern of rejection sampling. However, at least 5 Keccak rounds are required to provide 256 coefficients.

In our optimized architecture, this unit works in parallel with the Keccak core. Therefore, the latency for rejection sampling is absorbed within the latency for a concurrently running Keccak core. 

Our proposed polynomial multiplier can perform point-wise multiplication on four coefficients per cycle that also helps to avoid memory access challenges and make the control logic too complicated. This implies that the optimal speed of the rejection sampling module is to sample four coefficients without rejection in one cycle.

On the output side, as the rejection sampling might fail, the rejection rate for each input is:

$$rejection\_rate= 1-q/2^23=1-8380471/2^23=0.0009764≈10^{-3}$$

Hence, the probability of failure to provide 4 appropriate coefficients from 4 inputs would be:

$$1-(1-rejection\_rate)^4=0.00399$$

To reduce the failure probability and avoid any wait cycle in polynomial multiplication, 5 coefficients are fed into rejection while only 4 of them will be passed to polynomial multiplication. This decision reduces the probability of failure to

$$
1 - (\text{probability of having 5 good inputs}) - (\text{probability of having 4 good inputs}) = 
1 - (1 - \text{rejection\_rate})^5 - \text{rejection\_rate} \cdot 
\binom{5}{4} \cdot (1 - \text{rejection\_rate})^4 = 0.00000998≈10^{-5}
$$

Adding a FIFO to rejection sampling unit can store the remaining unused coefficients and increase the probability of having 4 appropriate coefficients to match polynomial multiplication throughput. The architecture is as follows:

![A diagram of a machineDescription automatically generated](./images/MLDSA/image17.png)

There are 5 rejection sampler circuits corresponding to each 24-bit input. The controller checks if each of these coefficients should be rejected or not. The valid input coefficients can be stored into the FIFO. While maximum 5 coefficients can be fed into FIFO, there are four more entries for the remaining coefficients from the previous cycle. There are several scenarios for the proposed balanced throughput architecture:

1) At the very first cycle, or whenever the FIFO is empty, rejection sampling unit may not provide all 4 coefficients for polynomial multiplication unit. We reduce the failure probability of this scenario by feeding 5 coefficients, however, it may happen. So, for designing efficient architecture, instead of reducing the failure probability by adding more hardware cost, we use a VALID output that stops polynomial multiplier until all 4 required coefficients are sampled.  
2) If all 5 inputs are valid, they are going to be stored into FIFO. The first 4 coefficients will be sent to polynomial multiplication unit, while the remaining coefficients will be shifted to head of FIFO and be used for the next cycle with the first 3 valid coefficients from the next cycle.  
3) The maximum depth of FIFO is 9 entries. If all 9 FIFO entries are full, rejection sampling unit can provide the required output for the next cycles too. Hence, it does not accept a new input from Keccak core by raising FULL flag.  
   

| Cycle count | Input from PISO | FIFO valid entries from previous cycle | Total valid samples | output | FIFO remaining for the next cycle |
| :---------- | :-------------- | :------------------------------------- | :------------------ | :----- | :-------------------------------- |
| 0           | 5               | 0                                      | 5                   | 4      | 1                                 |
| 1           | 5               | 1                                      | 6                   | 4      | 2                                 |
| 2           | 5               | 2                                      | 7                   | 4      | 3                                 |
| 3           | 5               | 3                                      | 8                   | 4      | 4                                 |
| 4           | 5               | 4                                      | 9                   | 4      | 5 (FULL)                          |
| 5           | 0               | 5                                      | 5                   | 4      | 1                                 |
| 6           | 5               | 1                                      | 6                   | 4      | 2                                 |

   

4) If there is not FULL condition for reading from Keccak, all PISO data can be read in 12 cycles, including 11 cycles with 5 coefficients and 1 cycle for the 56th coefficient. This would be match with Keccak throughput that generates 56 coefficients per 12 cycles.  
5) The maximum number of FULL conditions is when there are no rejected coefficients for all 56 inputs. In this case, after 5 cycles with 5 coefficients, there is one FULL condition. After 12 cycles, 50 coefficients are processed by rejection sampling unit, and there are still 6 coefficients inside PISO. To maximize the utilization factor of our hardware resources, Keccak core will check the PISO status. If PISO contains 5 coefficients or more (the required inputs for rejection sampling unit), EMPTY flag will not be set, and Keccak will wait until the next cycle. Hence, rejection sampling unit takes 13 cycles to process 55 coefficients, and the last coefficients will be combined with the next Keccak round to be processed.

![A diagram of a diagramDescription automatically generated](./images/MLDSA/image18.png)

### Performance of SampleRejq

For processing each round of Keccak using rejection sampling unit, we need 12 to 13 cycles that result in 60-65 cycles for each polynomial with 256 coefficients. 

For a complete rejection sampling for Dilithium ML-DSA-87 with 8\*7=56 polynomials, 3360 to 3640 cycles are required using sequential operation. However, our design can be duplicated to enable parallel sampling for two different polynomials. Having two parallel design results in 1680 to 1820 cycles, while three parallel design results in 1120 to 1214 cycles at the cost of more resource utilization.

## INTT architecture

A merged-layer INTT technique uses two pipelined stages with two parallel cores in each stage level, making 4 butterfly cores in total. The parallel pipelined butterfly cores enable us to perform Radix-4 INTT operation with 4 parallel coefficients. 

However, INTT requires a specific memory pattern that may limit the efficiency of the butterfly operation. For Dilithium use case, there are n=256 coefficients per polynomial that requires log n=8 layers of INTT operations. Each butterfly unit takes two coefficients while difference between the indexes is 2i-1 in ith stage. That means for the first stage, the given indexes for each butterfly unit are (2\*k, 2\*k+1):

Stage 1 input indexes: {(0, 1), {2, 3), (4, 5), …, (254, 255)}

Stage 2 input indexes: {(0, 2), {1, 3), (4, 6), …, (61, 63), (64, 66), (65, 67), …, (253, 255)}

…

Stage 8 input indexes: {(0, 128), {1, 129), (2, 130), …, (127, 255)}

There are several considerations for that:

- We need access to 4 coefficients per cycle to match the throughput into 2×2 butterfly units.  
- An optimized architecture provides a memory with only one reading port, and one writing port.  
- Based on the previous two notes, each memory address contains 4 coefficients.  
- The initial coefficients are stored sequentially by NTT. Specifically, they begin with 0 and continue incrementally up to 255\. Hence, at the very beginning cycle, the memory contains (0, 1, 2, 3\) in the first address, (4, 5, 6, 7\) in second address, and so on.  
- The cost of in-place memory relocation to align the memory content is not negligible. Particularly, it needs to be repeated for each stage.

While memory bandwidth limits the efficiency of the butterfly operation, we use a specific memory pattern to store four coefficients per address.  

We propose a pipeline architecture the read memory in a particular pattern and using a set of buffers, the corresponding coefficients are fed into INTT block. 

The initial memory contains the indexes as follows:

| Address | Initial Memory Content |     |     |     |
| ------- | ---------------------- | --- | --- | --- |
|         |                        |     |     |     |
| 0       | 0                      | 1   | 2   | 3   |
| 1       | 4                      | 5   | 6   | 7   |
| 2       | 8                      | 9   | 10  | 11  |
| 3       | 12                     | 13  | 14  | 15  |
| 4       | 16                     | 17  | 18  | 19  |
| 5       | 20                     | 21  | 22  | 23  |
| 6       | 24                     | 25  | 26  | 27  |
| 7       | 28                     | 29  | 30  | 31  |
| 8       | 32                     | 33  | 34  | 35  |
| 9       | 36                     | 37  | 38  | 39  |
| 10      | 40                     | 41  | 42  | 43  |
| 11      | 44                     | 45  | 46  | 47  |
| 12      | 48                     | 49  | 50  | 51  |
| 13      | 52                     | 53  | 54  | 55  |
| 14      | 56                     | 57  | 58  | 59  |
| 15      | 60                     | 61  | 62  | 63  |
| 16      | 64                     | 65  | 66  | 67  |
| 17      | 68                     | 69  | 70  | 71  |
| 18      | 72                     | 73  | 74  | 75  |
| 19      | 76                     | 77  | 78  | 79  |
| 20      | 80                     | 81  | 82  | 83  |
| 21      | 84                     | 85  | 86  | 87  |
| 22      | 88                     | 89  | 90  | 91  |
| 23      | 92                     | 93  | 94  | 95  |
| 24      | 96                     | 97  | 98  | 99  |
| 25      | 100                    | 101 | 102 | 103 |
| 26      | 104                    | 105 | 106 | 107 |
| 27      | 108                    | 109 | 110 | 111 |
| 28      | 112                    | 113 | 114 | 115 |
| 29      | 116                    | 117 | 118 | 119 |
| 30      | 120                    | 121 | 122 | 123 |
| 31      | 124                    | 125 | 126 | 127 |
| 32      | 128                    | 129 | 130 | 131 |
| 33      | 132                    | 133 | 134 | 135 |
| 34      | 136                    | 137 | 138 | 139 |
| 35      | 140                    | 141 | 142 | 143 |
| 36      | 144                    | 145 | 146 | 147 |
| 37      | 148                    | 149 | 150 | 151 |
| 38      | 152                    | 153 | 154 | 155 |
| 39      | 156                    | 157 | 158 | 159 |
| 40      | 160                    | 161 | 162 | 163 |
| 41      | 164                    | 165 | 166 | 167 |
| 42      | 168                    | 169 | 170 | 171 |
| 43      | 172                    | 173 | 174 | 175 |
| 44      | 176                    | 177 | 178 | 179 |
| 45      | 180                    | 181 | 182 | 183 |
| 46      | 184                    | 185 | 186 | 187 |
| 47      | 188                    | 189 | 190 | 191 |
| 48      | 192                    | 193 | 194 | 195 |
| 49      | 196                    | 197 | 198 | 199 |
| 50      | 200                    | 201 | 202 | 203 |
| 51      | 204                    | 205 | 206 | 207 |
| 52      | 208                    | 209 | 210 | 211 |
| 53      | 212                    | 213 | 214 | 215 |
| 54      | 216                    | 217 | 218 | 219 |
| 55      | 220                    | 221 | 222 | 223 |
| 56      | 224                    | 225 | 226 | 227 |
| 57      | 228                    | 229 | 230 | 231 |
| 58      | 232                    | 233 | 234 | 235 |
| 59      | 236                    | 237 | 238 | 239 |
| 60      | 240                    | 241 | 242 | 243 |
| 61      | 244                    | 245 | 246 | 247 |
| 62      | 248                    | 249 | 250 | 251 |
| 63      | 252                    | 253 | 254 | 255 |

Suppose memory is read in the regular pattern:

Reading Addr: 0, 1, 2, 3, 4, …, 62, 63

The input goes to the butterfly architecture. The input values contain the required coefficients for our butterfly units in the next stage, i.e., (0, 1\) and (2, 3). Since we merged the first and second layers of INTT stages, the output of the first parallel butterfly units need to exchange one coefficient and then the required input for the second parallel set of butterfly units is ready, i.e., (0, 2\) and (1, 3).

![A diagram of a computer systemDescription automatically generated](./images/MLDSA/image21.png)

To prepare the results for the next stages, the output needs to be stored into the customized buffer architecture as follows:

|  0  |  →  |     |     |     |     |     |     |     |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
|  1  |     |     |     |     |     |     |     |     |
|  2  |     |     |     |     |     |     |     |     |
|  3  |     |     |     |     |     |     |     |     |

Cycle 0 after butterfly reading address 0

|  4  |  →  |     |     |     |  0  |     |     |     |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
|  5  |     |     |     |  1  |     |     |     |     |
|  6  |     |     |  2  |     |     |     |     |     |
|  7  |     |  3  |     |     |     |     |     |     |

Cycle 0 after butterfly reading address 1

|  8  |  →  |     |     |     |  4  |  0  |     |     |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
|  9  |     |     |     |  5  |  1  |     |     |     |
| 10  |     |     |  6  |  2  |     |     |     |     |
| 11  |     |  7  |  3  |     |     |     |     |     |

Cycle 2 after butterfly reading address 2

| 12  |  →  |     |     |     |  8  |  4  |  0  |     |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 13  |     |     |     |  9  |  5  |  1  |     |     |
| 14  |     |     | 10  |  6  |  2  |     |     |     |
| 15  |     | 11  |  7  |  3  |     |     |     |     |

Cycle 3 after butterfly reading address 3

| 16  |  →  |     |     |     | 12  |  8  |  4  |  0  |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 17  |     |     |     | 13  |  9  |  5  |  1  |     |
| 18  |     |     | 14  | 10  |  6  |  2  |     |     |
| 19  |     | 15  | 11  |  7  |  3  |     |     |     |

Cycle 4 after butterfly reading address 4

| 20  |  →  |     |     |     | 16  | 12  |  8  |  4  |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 21  |     |     |     | 17  | 13  |  9  |  5  |  1  |
| 22  |     |     | 18  | 14  | 10  |  6  |  2  |     |
| 23  |     | 19  | 15  | 11  |  7  |  3  |     |     |

Cycle 5 after butterfly reading address 5

The highlighted value in the first buffer contains the required coefficients for our butterfly units in the next stage, i.e., (0, 4\) and (8, 12). 

However, we need to write the output in a particular pattern as follows:

Writing Addr: 0, 16, 32, 48, 1, 17, 33, 49, …, 15, 31, 47, 63

After completing the first round of operation including INTT stage 1 and 2, the memory contains the following data:

| Address | Memory Content after 1&2 stages |     |     |     |
| ------- | ------------------------------- | --- | --- | --- |
|         |                                 |     |     |     |
| 0       | 0                               | 4   | 8   | 12  |
| 1       | 16                              | 20  | 24  | 28  |
| 2       | 32                              | 36  | 40  | 44  |
| 3       | 48                              | 52  | 56  | 60  |
| 4       | 64                              | 68  | 72  | 76  |
| 5       | 80                              | 84  | 88  | 92  |
| 6       | 96                              | 100 | 104 | 108 |
| 7       | 112                             | 116 | 120 | 124 |
| 8       | 128                             | 132 | 136 | 140 |
| 9       | 144                             | 148 | 152 | 156 |
| 10      | 160                             | 164 | 168 | 172 |
| 11      | 176                             | 180 | 184 | 188 |
| 12      | 192                             | 196 | 200 | 204 |
| 13      | 208                             | 212 | 216 | 220 |
| 14      | 224                             | 228 | 232 | 236 |
| 15      | 240                             | 244 | 248 | 252 |
| 16      | 1                               | 5   | 9   | 13  |
| 17      | 17                              | 21  | 25  | 29  |
| 18      | 33                              | 37  | 41  | 45  |
| 19      | 49                              | 53  | 57  | 61  |
| 20      | 65                              | 69  | 73  | 77  |
| 21      | 81                              | 85  | 89  | 93  |
| 22      | 97                              | 101 | 105 | 109 |
| 23      | 113                             | 117 | 121 | 125 |
| 24      | 129                             | 133 | 137 | 141 |
| 25      | 145                             | 149 | 153 | 157 |
| 26      | 161                             | 165 | 169 | 173 |
| 27      | 177                             | 181 | 185 | 189 |
| 28      | 193                             | 197 | 201 | 205 |
| 29      | 209                             | 213 | 217 | 221 |
| 30      | 225                             | 229 | 233 | 237 |
| 31      | 241                             | 245 | 249 | 253 |
| 32      | 2                               | 6   | 10  | 14  |
| 33      | 18                              | 22  | 26  | 30  |
| 34      | 34                              | 38  | 42  | 46  |
| 35      | 50                              | 54  | 58  | 62  |
| 36      | 66                              | 70  | 74  | 78  |
| 37      | 82                              | 86  | 90  | 94  |
| 38      | 98                              | 102 | 106 | 110 |
| 39      | 114                             | 118 | 122 | 126 |
| 40      | 130                             | 134 | 138 | 142 |
| 41      | 146                             | 150 | 154 | 158 |
| 42      | 162                             | 166 | 170 | 174 |
| 43      | 178                             | 182 | 186 | 190 |
| 44      | 194                             | 198 | 202 | 206 |
| 45      | 210                             | 214 | 218 | 222 |
| 46      | 226                             | 230 | 234 | 238 |
| 47      | 242                             | 246 | 250 | 254 |
| 48      | 3                               | 7   | 11  | 15  |
| 49      | 19                              | 23  | 27  | 31  |
| 50      | 35                              | 39  | 43  | 47  |
| 51      | 51                              | 55  | 59  | 63  |
| 52      | 67                              | 71  | 75  | 79  |
| 53      | 83                              | 87  | 91  | 95  |
| 54      | 99                              | 103 | 107 | 111 |
| 55      | 115                             | 119 | 123 | 127 |
| 56      | 131                             | 135 | 139 | 143 |
| 57      | 147                             | 151 | 155 | 159 |
| 58      | 163                             | 167 | 171 | 175 |
| 59      | 179                             | 183 | 187 | 191 |
| 60      | 195                             | 199 | 203 | 207 |
| 61      | 211                             | 215 | 219 | 223 |
| 62      | 227                             | 231 | 235 | 239 |
| 63      | 243                             | 247 | 251 | 255 |

The same process can be applied in the next round to perform INTT stage 3 and 4\.

|  0  |  →  |     |     |     |     |     |     |     |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
|  4  |     |     |     |     |     |     |     |     |
|  8  |     |     |     |     |     |     |     |     |
| 12  |     |     |     |     |     |     |     |     |

Cycle 0 after butterfly reading address 0

| 16  |  →  |     |     |     |  0  |     |     |     |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 20  |     |     |     |  4  |     |     |     |     |
| 24  |     |     |  8  |     |     |     |     |     |
| 28  |     | 12  |     |     |     |     |     |     |

Cycle 1 after butterfly reading address 1

| 32  |  →  |     |     |     | 16  |  0  |     |     |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 36  |     |     |     | 20  |  4  |     |     |     |
| 40  |     |     | 24  |  8  |     |     |     |     |
| 44  |     | 28  | 12  |     |     |     |     |     |

Cycle 2 after butterfly reading address 2

| 48  |  →  |     |     |     | 32  | 16  |  0  |     |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 52  |     |     |     | 36  | 20  |  4  |     |     |
| 56  |     |     | 40  | 24  |  8  |     |     |     |
| 60  |     | 44  | 28  | 12  |     |     |     |     |

Cycle 3 after butterfly reading address 3

| 64  |  →  |     |     |     | 48  | 32  | 16  |  0  |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 68  |     |     |     | 52  | 36  | 20  |  4  |     |
| 72  |     |     | 56  | 40  | 24  |  8  |     |     |
| 76  |     | 60  | 44  | 28  | 12  |     |     |     |

Cycle 4 after butterfly reading address 4

| 80  |  →  |     |     |     | 64  | 48  | 32  | 16  |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| 84  |     |     |     | 68  | 52  | 36  | 20  |  4  |
| 88  |     |     | 72  | 56  | 40  | 24  |  8  |     |
| 92  |     | 76  | 60  | 44  | 28  | 12  |     |     |

Cycle 5 after butterfly reading address 5

After completing all stages, the memory contents would be as follows:

| Address | Memory Content after Stage 7&8 |     |     |     |
| ------- | ------------------------------ | --- | --- | --- |
|         |                                |     |     |     |
| 0       | 0                              | 1   | 2   | 3   |
| 1       | 4                              | 5   | 6   | 7   |
| 2       | 8                              | 9   | 10  | 11  |
| 3       | 12                             | 13  | 14  | 15  |
| 4       | 16                             | 17  | 18  | 19  |
| 5       | 20                             | 21  | 22  | 23  |
| 6       | 24                             | 25  | 26  | 27  |
| 7       | 28                             | 29  | 30  | 31  |
| 8       | 32                             | 33  | 34  | 35  |
| 9       | 36                             | 37  | 38  | 39  |
| 10      | 40                             | 41  | 42  | 43  |
| 11      | 44                             | 45  | 46  | 47  |
| 12      | 48                             | 49  | 50  | 51  |
| 13      | 52                             | 53  | 54  | 55  |
| 14      | 56                             | 57  | 58  | 59  |
| 15      | 60                             | 61  | 62  | 63  |
| 16      | 64                             | 65  | 66  | 67  |
| 17      | 68                             | 69  | 70  | 71  |
| 18      | 72                             | 73  | 74  | 75  |
| 19      | 76                             | 77  | 78  | 79  |
| 20      | 80                             | 81  | 82  | 83  |
| 21      | 84                             | 85  | 86  | 87  |
| 22      | 88                             | 89  | 90  | 91  |
| 23      | 92                             | 93  | 94  | 95  |
| 24      | 96                             | 97  | 98  | 99  |
| 25      | 100                            | 101 | 102 | 103 |
| 26      | 104                            | 105 | 106 | 107 |
| 27      | 108                            | 109 | 110 | 111 |
| 28      | 112                            | 113 | 114 | 115 |
| 29      | 116                            | 117 | 118 | 119 |
| 30      | 120                            | 121 | 122 | 123 |
| 31      | 124                            | 125 | 126 | 127 |
| 32      | 128                            | 129 | 130 | 131 |
| 33      | 132                            | 133 | 134 | 135 |
| 34      | 136                            | 137 | 138 | 139 |
| 35      | 140                            | 141 | 142 | 143 |
| 36      | 144                            | 145 | 146 | 147 |
| 37      | 148                            | 149 | 150 | 151 |
| 38      | 152                            | 153 | 154 | 155 |
| 39      | 156                            | 157 | 158 | 159 |
| 40      | 160                            | 161 | 162 | 163 |
| 41      | 164                            | 165 | 166 | 167 |
| 42      | 168                            | 169 | 170 | 171 |
| 43      | 172                            | 173 | 174 | 175 |
| 44      | 176                            | 177 | 178 | 179 |
| 45      | 180                            | 181 | 182 | 183 |
| 46      | 184                            | 185 | 186 | 187 |
| 47      | 188                            | 189 | 190 | 191 |
| 48      | 192                            | 193 | 194 | 195 |
| 49      | 196                            | 197 | 198 | 199 |
| 50      | 200                            | 201 | 202 | 203 |
| 51      | 204                            | 205 | 206 | 207 |
| 52      | 208                            | 209 | 210 | 211 |
| 53      | 212                            | 213 | 214 | 215 |
| 54      | 216                            | 217 | 218 | 219 |
| 55      | 220                            | 221 | 222 | 223 |
| 56      | 224                            | 225 | 226 | 227 |
| 57      | 228                            | 229 | 230 | 231 |
| 58      | 232                            | 233 | 234 | 235 |
| 59      | 236                            | 237 | 238 | 239 |
| 60      | 240                            | 241 | 242 | 243 |
| 61      | 244                            | 245 | 246 | 247 |
| 62      | 248                            | 249 | 250 | 251 |
| 63      | 252                            | 253 | 254 | 255 |

The proposed method saves the time needed for shuffling and reordering, while using only a little more memory.

### INTT shuffling countermeasure

Similar to NTT operation, INTT requires shuffling the order of execution of coefficients in order to mitigate SCA attacks. Refer to section 5.3.3 for details on NTT shuffling. In INTT mode, the chunks are split in the following pattern into 16 chunks:

| Address |     | 1&2 |     |     |     |
| ------- | --- | --- | --- | --- | --- |
|         |     |     |     |     |     |
| 0       |     | 0   | 1   | 2   | 3   |
| 1       |     | 4   | 5   | 6   | 7   |
| 2       |     | 8   | 9   | 10  | 11  |
| 3       |     | 12  | 13  | 14  | 15  |
| 4       |     | 16  | 17  | 18  | 19  |
| 5       |     | 20  | 21  | 22  | 23  |
| 6       |     | 24  | 25  | 26  | 27  |
| 7       |     | 28  | 29  | 30  | 31  |
| 8       |     | 32  | 33  | 34  | 35  |
| 9       |     | 36  | 37  | 38  | 39  |
| 10      |     | 40  | 41  | 42  | 43  |
| 11      |     | 44  | 45  | 46  | 47  |
| 12      |     | 48  | 49  | 50  | 51  |
| 13      |     | 52  | 53  | 54  | 55  |
| 14      |     | 56  | 57  | 58  | 59  |
| 15      |     | 60  | 61  | 62  | 63  |
| 16      |     | 64  | 65  | 66  | 67  |
| 17      |     | 68  | 69  | 70  | 71  |
| 18      |     | 72  | 73  | 74  | 75  |
| 19      |     | 76  | 77  | 78  | 79  |
| 20      |     | 80  | 81  | 82  | 83  |
| 21      |     | 84  | 85  | 86  | 87  |
| 22      |     | 88  | 89  | 90  | 91  |
| 23      |     | 92  | 93  | 94  | 95  |
| 24      |     | 96  | 97  | 98  | 99  |
| 25      |     | 100 | 101 | 102 | 103 |
| 26      |     | 104 | 105 | 106 | 107 |
| 27      |     | 108 | 109 | 110 | 111 |
| 28      |     | 112 | 113 | 114 | 115 |
| 29      |     | 116 | 117 | 118 | 119 |
| 30      |     | 120 | 121 | 122 | 123 |
| 31      |     | 124 | 125 | 126 | 127 |
| 32      |     | 128 | 129 | 130 | 131 |
| 33      |     | 132 | 133 | 134 | 135 |
| 34      |     | 136 | 137 | 138 | 139 |
| 35      |     | 140 | 141 | 142 | 143 |
| 36      |     | 144 | 145 | 146 | 147 |
| 37      |     | 148 | 149 | 150 | 151 |
| 38      |     | 152 | 153 | 154 | 155 |
| 39      |     | 156 | 157 | 158 | 159 |
| 40      |     | 160 | 161 | 162 | 163 |
| 41      |     | 164 | 165 | 166 | 167 |
| 42      |     | 168 | 169 | 170 | 171 |
| 43      |     | 172 | 173 | 174 | 175 |
| 44      |     | 176 | 177 | 178 | 179 |
| 45      |     | 180 | 181 | 182 | 183 |
| 46      |     | 184 | 185 | 186 | 187 |
| 47      |     | 188 | 189 | 190 | 191 |
| 48      |     | 192 | 193 | 194 | 195 |
| 49      |     | 196 | 197 | 198 | 199 |
| 50      |     | 200 | 201 | 202 | 203 |
| 51      |     | 204 | 205 | 206 | 207 |
| 52      |     | 208 | 209 | 210 | 211 |
| 53      |     | 212 | 213 | 214 | 215 |
| 54      |     | 216 | 217 | 218 | 219 |
| 55      |     | 220 | 221 | 222 | 223 |
| 56      |     | 224 | 225 | 226 | 227 |
| 57      |     | 228 | 229 | 230 | 231 |
| 58      |     | 232 | 233 | 234 | 235 |
| 59      |     | 236 | 237 | 238 | 239 |
| 60      |     | 240 | 241 | 242 | 243 |
| 61      |     | 244 | 245 | 246 | 247 |
| 62      |     | 248 | 249 | 250 | 251 |
| 63      |     | 252 | 253 | 254 | 255 |

(0, 1, 2, 3\) addresses are chunk0, (4,5,6,7) are chunk1, etc. Chunk addresses are in order since for INTT, reads are in order and writes are out of order. Similar to NTT, two levels of randomization are used:

1. Starting chunk is randomized  
2. Start address within each chunk is randomized

With this technique, the search space is 16 ×416=236. For example, if chunk 5 is selected as the starting chunk, and start address is 1, the order of execution is (21, 22, 23, 20). When next chunk is selected (chunk 6), start address is again randomized. For example, next order can be (27, 24, 25, 26\) and so on.

The output buffer in INTT mode is configured as below. The buffer write pointer is aligned with the start address of the selected chunk and wraps around. In the given example, buffer write pointer increments as (1, 2, 3, 0\) and the outputs of butterfly2x2 are stored in the buffer in locations (1, 2, 3, 0\) in the order shown by superscript in the table below. This ensures the correct data is written back to memory to the correct addresses. In INTT mode, memory reads are randomized and memory writes will be in order.

| 1110 | 1100 | 1090 | 1080 |
| :--- | :--- | :--- | :--- |
| 1073 | 1063 | 1053 | 1043 |
| 1032 | 1022 | 1012 | 1002 |
| 991  | 981  | 971  | 961  |
| 952  | 942  | 932  | 922  |
| 911  | 901  | 891  | 881  |
| 870  | 860  | 850  | 840  |
| 833  | 823  | 813  | 803  |

While the next chunk starts, the data in the bottom half of the buffer is written to memory. Since every cycle there is a write to memory and write to the other half of the buffer, this incurs no latency overhead.

Memory read and write addresses are calculated as shown

for i in range (0, 4):

    Read address \= (chunk\*4) \+ (rand\_index \* INTT\_RD\_STEP)

Write address \= chunk \+ (i \* INTT\_WR\_STEP)

Where rand\_index is the randomized start index of execution order for an NTT operation

E.g. if selected chunk is 5, and rand\_index is 2

    Order of execution is 2, 3, 0, 1

    Read address \= 5\*4 \+ (2\*1), 5\*4 \+ (3\*1), 5\*4+(0\*1), 5\*4+(1\*1) \= 22, 23, 20, 21

    Write address \= 5 \+ (2\*16), 5 \+ (3\*16), 5 \+ (0\*16), 5 \+ (1\*16) \= 37, 53, 5, 21

## Point-wise Multiplication architecture

Polynomial in NTT domain can be performed using point-wise multiplication (PWM). Considering the current architecture with 4 butterfly units, there are 4 modular multiplications that can be reused in point-wise multiplication operation. This approach enhances the design from an optimization perspective by resource sharing technique. \`

There are 2 memories containing polynomial f and g, with 4 coefficients per each memory address. The parallel butterfly cores enable us to perform 4 point-wise multiplication operations with 4 parallel coefficients as follows:

![](./images/MLDSA/image22.png)

The proposed NTT method preserves the memory contents in sequence without needing to shuffle and reorder them, so the point-wise multiplication can be sped up by using consistent reading/writing addresses from both memories.

## PWM and INTT masking countermeasure

Adams-Bridge implements an **architectural-level arithmetic masking** countermeasure: every secret coefficient `x` is represented as a pair of additive shares `(share0, share1)` such that `share0 + share1 ≡ x (mod q)`, where `q` is the algorithm prime (`MLDSA_Q = 8380417` for ML-DSA-87, `MLKEM_Q = 3329` for ML-KEM-1024). The two shares travel through two parallel, cycle-aligned NTT engines on disjoint storage, and are recombined only at the boundary of any unmasked downstream consumer. No masking logic exists *inside* the NTT engine itself — the engine is an unchanged datapath that operates on whatever value is in memory.

The countermeasure is fully configurable via the top-level `MASKING_EN` parameter (see [`abr_params_pkg.sv`](../src/abr_top/rtl/abr_params_pkg.sv) and [`abr_top.sv`](../src/abr_top/rtl/abr_top.sv)). When `MASKING_EN = 0`, all `MASKED_*` opcodes degrade to their unmasked equivalents, the fused-recombine consumer opcodes (`*_R` variants) behave identically to their non-fused counterparts (the recombine path is tied off), and the masked memory instances are not generated.

### Share generation — `abr_splitter`

Shares are produced at every point where secret data enters the memory subsystem: the sampler (rejection / rejection-bounded / CBD / SampleInBall / `exp_mask`), `skdecode`, and `decompress`. The [`abr_splitter.sv`](../src/abr_libs/rtl/abr_splitter.sv) module is a 2-cycle pure pipeline stage that takes a 96-bit producer word containing 4 coefficients in 24-bit lanes (23 bits used for MLDSA, 12 bits used for MLKEM; the remaining lane bits are zero-padded) plus 96 random bits per cycle from the masking PRNG (see [Dual-NTT execution](#dual-ntt-execution)), and emits two 96-bit shares:

- `share0_o = r`  (the per-coefficient mask delayed two cycles, becomes share 0)
- `share1_o = (data − r) mod q`  (computed by `abr_add_sub_mod`)

The mask `r` is the coefficient's 24-bit random lane `R` mapped to `[0, q)`:

- MLKEM: `r = (R · q) >> 24` over the full 24-bit lane. Every `r` is reached by 5039 or 5040 of the 2^24 lane values.
- MLDSA: the low 23 bits `R23`, reduced with one conditional subtraction (`R23` or `R23 − q`).

`r` is registered, so the mask applied to the data word of cycle *t* comes from the random word of cycle *t − 1*; the two-cycle latency is unchanged. The assertion `SplitMaskBelowQ_A` checks `r < q` on every enabled cycle.

`share0` is written to the *regular* memory instance and `share1` to the corresponding *masked* memory instance (`mem_inst*_masked`, see [`abr_mem_top.sv`](../src/abr_top/rtl/abr_mem_top.sv) — only instantiated when `MASKING_EN = 1`).

### Dual-NTT execution

The NTT random sources are banks of 64-bit `FIB_XNOR` LFSRs. Each of the
two NTT random streams uses two instances (128 state bits) and supplies bits
`[101:96]` to shuffling.

When `MASKING_EN = 1`, the splitter masks come from a separate masking PRNG
([`abr_mlkem_mask_prng`](../src/mlkem_masking/rtl/abr_mlkem_mask_prng.sv)): a
Trivium stream cipher with an 80-bit key and 80-bit IV, unrolled 576 steps per
cycle, so every cycle delivers 576 fresh keystream bits (the width of the masked
ML-KEM CBD bank, `CBD_MASK_RAND_W`). Bits `[95:0]` feed the
sampler, `decompress` and the first `skdecode` splitter; bits `[191:96]` feed
the second `skdecode` splitter. The PRNG is re-seeded together with the LFSRs
and is cleared by zeroize. After the seed-load cycle it runs 1152 warm-up
steps (two cycles) and then registers its first output, so `ready_o` rises
four cycles after the seed-load cycle. The splitter registers the mask one
cycle later, so a splitter may take its first input word five cycles after the
seed-load cycle at the earliest; `MaskPrngReadyOnSplit_A` checks this in
simulation.

With SHA3 masking enabled, the masked Keccak core draws its randomness from
three free-running Trivium stream ciphers
([`abr_prim_trivium`](../src/abr_prim/rtl/abr_prim_trivium.sv)), each seeded with
its full 288-bit state and producing 289 keystream bits per cycle. The 867-bit
keystream is registered and split into disjoint slices: 800 DOM multiplier
bits, one auxiliary bit, and the 64-bit message mask (two bits are unused).
Every cycle delivers fresh, non-overlapping keystream to all three consumers.

Every reseed prologue, including signing retries and the ML-KEM entry points,
keeps the existing two SHAKE256 derivations of `entropy || counter` before
loading the LFSRs and Trivium instances together. The free-running counter changes between
derivations. Pass 1 refreshes the 512-bit entropy pool (bits `[511:0]`) and
supplies the 256 NTT seed bits (`[767:512]`); pass 2, keyed by the refreshed
pool, supplies the 864 Trivium state seed bits (`[863:0]`) and the 160-bit
masking-PRNG key and IV (`[1023:864]`). Only rate bits are consumed, and no
output bit is shared between destinations. An all-zero 288-bit Trivium state
seed is replaced by the instance's distinct reset state. These
generators do not by themselves establish side-channel resistance.

The focused [`abr_lfsr_tb`](../src/abr_top/tb/abr_lfsr_tb.sv) testbench checks
the 64-bit recurrence, reset/hold/reseed/lockup behavior, seed budget, and all
six reseed prologues. It also checks the Trivium instance configuration against
an independent bit-serial reference written from the specification, which is
itself checked against the specification's known-answer vector (set 1, vector
0), across reset, full-state reseeds and lockup recovery. Its standalone file
list is `src/abr_top/config/abr_lfsr_tb.vf`. Runtime `+LFSR_FAULT=actual`,
`expected`, `missing`, or `unknown`, and `+PRNG_FAULT=` with the same values or
`kat`, deliberately corrupt one checked channel; each control must fail the
same checker. Top-level assertions additionally check widths, seed routing,
Trivium seed loading and per-cycle freshness, and seed readiness during normal
UVM ML-DSA/ML-KEM regressions.

When `MASKING_EN = 1`, [`abr_top.sv`](../src/abr_top/rtl/abr_top.sv) instantiates `ABR_NUM_NTT = 2` identical NTT engines:

| Engine    | Reads from        | Writes to         | Operand               |
|-----------|-------------------|-------------------|-----------------------|
| `NTT[0]`  | Regular SRAMs     | Regular SRAMs     | `share0`              |
| `NTT[1]`  | Masked SRAMs      | Masked SRAMs      | `share1`              |

Both engines receive the same opcode and the same logical address sequence but independent `shuffling_rand` slices, so they execute the same arithmetic on different shares with different per-cycle physical address orderings. Engine `NTT[1]` is enabled only when the current opcode has `masking_en = 1`; otherwise it idles. The sequencer ([`abr_seq.sv`](../src/abr_top/rtl/abr_seq.sv)) issues `MASKED_*` variants of every NTT opcode that touches secret data, including:

- `ABR_UOP_MASKED_NTT`, `ABR_UOP_MASKED_INTT`
- `ABR_UOP_MASKED_PWM`, `ABR_UOP_MASKED_PWA`
- `ABR_UOP_REJS_MASKED_PWM`, `ABR_UOP_REJS_MASKED_PWMA` (sampler-fed)
- `ABR_UOP_MASKED_REJB`, `ABR_UOP_MASKED_EXP_MASK`, `ABR_UOP_MASKED_CBD`, `ABR_UOP_MASKED_SKDECODE`, `ABR_UOP_MASKED_DECOMPRESS`
- ML-KEM mirrors: `ABR_UOP_MLKEM_MASKED_*`

### Special case: shared public input — `MASKED_NTT_NOSHUF`

For the `NTT(c)` step in signing, the operand `c` is a public challenge polynomial produced by SampleInBall. Both NTTs must produce the *same* result at the *same* memory address so that subsequent masked PWMs against `c` work correctly. The dedicated [`ABR_UOP_MASKED_NTT_NOSHUF`](../src/abr_top/rtl/abr_ctrl_pkg.sv) opcode (`masking_en = 1, shuffling_en = 0`) drives both engines through cycle-aligned identical schedules so that `NTT[0]` and `NTT[1]` arrive at the same `C_NTT` polynomial in their respective memories. SIB read data is broadcast to both engines from `NTT[0]`'s shared read port.

### Recombination — fused-consumer model

Every unmasked consumer that needs a recombined value (signature encoding, public-key encoding, hashing for `μ`, decompose, norm-check, makehint, compress, power-of-2 round, sk-encode) uses a dedicated fused opcode (suffixed `_R`) that performs the recombination on the fly while feeding the consumer. The fused-consumer opcodes currently used by the sequencer are:

- `ABR_UOP_PWS_R`, `ABR_UOP_PWA_R`, `ABR_UOP_NORMCHK_R`, `ABR_UOP_SIGENCODE_R`, `ABR_UOP_COMPRESS_R`, `ABR_UOP_DECOMPOSE_R`, `ABR_UOP_SKENCODE_R`, `ABR_UOP_PWR2RND_R`

When such an opcode is issued, the shared [`abr_recombiner.sv`](../src/abr_libs/rtl/abr_recombiner.sv) primitive reads `share0` from the regular memory and `share1` from the masked memory at the same address, computes `(share0 + share1) mod q`, and forwards the result on the consumer-side read port — no in-place writeback and no separate sequencer pass. When `MASKING_EN = 0`, the recombine input from the masked memory is tied to zero and the consumer reads the regular memory directly, making the `_R` opcode behaviorally identical to its non-fused variant.

## RejBounded architecture

This unit takes data from the output of SHAKE-256 stored in a PISO buffer. The required cycles for this unit are variable due to the non-deterministic pattern of sampling. However, at least 1 Keccak round is required to provide 256 coefficients.

This unit takes 4 bits from Keccak output. For ML-DSA-87 scheme, the only rejected sample is input data equal to 15 which means the probability of rejection is 116 .

| b (4-bit Input) | b mod 5 | 2-(b mod 5\) | valid/invalid | Output mod q |
| :-------------: | :-----: | :----------: | :-----------: | :----------: |
|        0        |    0    |      2       |     valid     |      2       |
|        1        |    1    |      1       |     valid     |      1       |
|        2        |    2    |      0       |     valid     |      0       |
|        3        |    3    |     \-1      |     valid     |   8380416    |
|        4        |    4    |     \-2      |     valid     |   8380415    |
|        5        |    0    |      2       |     valid     |      2       |
|        6        |    1    |      1       |     valid     |      1       |
|        7        |    2    |      0       |     valid     |      0       |
|        8        |    3    |     \-1      |     valid     |   8380416    |
|        9        |    4    |     \-2      |     valid     |   8380415    |
|       10        |    0    |      2       |     valid     |      2       |
|       11        |    1    |      1       |     valid     |      1       |
|       12        |    2    |      0       |     valid     |      0       |
|       13        |    3    |     \-1      |     valid     |   8380416    |
|       14        |    4    |     \-2      |     valid     |   8380415    |
|       15        |    0    |      2       |    invalid    |   invalid    |

In our optimized architecture, this unit works in parallel with the Keccak core. Therefore, the latency for RejBounded sampling is absorbed within the latency for a concurrently running Keccak core. 

Our proposed NTT can perform on four coefficients per cycle that also helps to avoid memory access challenges and make the control logic too complicated. This implies that the optimal speed of the RejBounded sampling module is to sample four coefficients without rejection in one cycle.

On the output side, as the RejBouned sampling might fail, the rejection rate for each input is:

$$rejection\_rate=1/16=0.0625$$

Hence, the probability of failure to provide 4 appropriate coefficients from 4 inputs would be:

$$1-(1-rejection\_rate)^4=0.2275$$

To reduce the failure probability and avoid any wait cycle in polynomial multiplication, 5 coefficients are fed into rejection while only 4 of them will be passed to polynomial multiplication. This decision reduces the probability of failure to

$$
1 - (\text{probability of having 5 good inputs}) - (\text{probability of having 4 good inputs}) = 
1 - (1 - \text{rejection\_rate})^5 - \text{rejection\_rate} \cdot 
\binom{5}{4} \cdot (1 - \text{rejection\_rate})^4 = 0.0344
$$


The following is the probability of failure for a design that has 4 samplings per cycle:

| Sample number in input | Failure probability of 4 valid output |
| :--------------------- | :------------------------------------ |
| 4                      | 0.2275238037109375                    |
| 5                      | 0.034404754638671875                  |
| 6                      | 0.004229903221130371                  |
| 7                      | 0.0004580467939376831                 |
| 8                      | 4.549999721348286e-05                 |

The following is the probability of failure for a high-throughput design that has 8 samplings per cycle:

| Sample number in input | Failure probability of 8 valid output |
| :--------------------- | :------------------------------------ |
| 8                      | 0.4032805261667818                    |
| 9                      | 0.10492078925017267                   |
| 10                     | 0.021007113242376363                  |
| 11                     | 0.003525097407418798                  |
| 12                     | 0.0005203759357854665                 |
| 13                     | 6.966771504046676e-05                 |

Adding a FIFO to RejBounded sampling unit can store the remaining unused coefficients and increase the probability of having 4 appropriate coefficients to match polynomial multiplication throughput. The architecture is as follows:

![A diagram of a machineDescription automatically generated](./images/MLDSA/image23.png)

There are 8 rejection sampler circuits corresponding to each 4-bit input. The controller checks if each of these coefficients should be rejected or not. The valid input coefficients will be processes and a result between \[-η, η\] ( is 2 for ML-DSA-87) will be stored into the FIFO. While maximum 8 coefficients can be fed into FIFO, there are four more entries for the remaining coefficients from the previous cycle. There are several scenarios for the proposed balanced throughput architecture:

1) At the very first cycle, or whenever the FIFO is empty, RejBounded sampling unit may not provide all 4 coefficients for polynomial multiplication unit. We reduce the failure probability of this scenario by feeding 8 coefficients, however, it may happen. So, for designing efficient architecture, instead of reducing the failure probability by adding more hardware cost, we use a VALID output that stops polynomial multiplier until all 4 required coefficients are sampled.  
2) If more than 4 inputs are valid, they are going to be stored into FIFO. The first 4 coefficients will be sent to polynomial multiplication unit, while the remaining coefficients will be shifted to head of FIFO and be used for the next cycle with the valid coefficients from the next cycle.  
3) The maximum depth of FIFO is 12 entries. The input needs 8 entities that are ready to use, and we know that 4 entities will be released in each cycle by sending the output. Hence, if more than 8 FIFO entries are full, RejBounded sampling unit does not accept a new input from Keccak core by raising FULL flag. However, it has the required valid samples to provide the required output for the next cycle.  
   

| Cycle count | Input from PISO | FIFO valid entries from previous cycle | Total valid samples | output | FIFO remaining for the next cycle |
| :---------- | :-------------- | :------------------------------------- | :------------------ | :----- | :-------------------------------- |
| 0           | 8               | 0                                      | 8                   | 4      | 4                                 |
| 1           | 8               | 4                                      | 12                  | 4      | 8                                 |
| 2           | 8               | 8                                      | 16                  | 4      | 12 (FULL)                         |
| 3           | 0               | 12                                     | 12                  | 4      | 8                                 |
| 4           | 8               | 8                                      | 16                  | 4      | 12 (FULL)                         |
| 5           | 0               | 12                                     | 12                  | 4      | 8                                 |
| 6           | 8               | 8                                      | 16                  | 4      | 12 (FULL)                         |
| 7           | 0               | 12                                     | 12                  | 4      | 8                                 |
| 8           | 7               | 8                                      | 15                  | 4      | 11 (FULL)                         |
| 9           | 0               | 11                                     | 11                  | 4      | 7                                 |
| 10          | 6               | 7                                      | 13                  | 4      | 9 (FULL)                          |

   

4) PISO contains 1088/4=272 coefficients. If there is not FULL condition for reading from Keccak, all PISO data can be read in 34 cycles. This would be match with Keccak throughput that generates 56 coefficients per 12 cycles. To maximize the utilization factor of our hardware resources, Keccak core will check the PISO status. If PISO contains 8 coefficients or more (the required inputs for RejBounded sampling unit), EMPTY flag will not be set, and Keccak will wait until the next cycle.   
5) The maximum number of FULL conditions is when there are no rejected coefficients for all inputs. In this case, after 2 cycles with 16 coefficients, there is one FULL condition. After 64 cycles, all 256 required coefficients are processed by RejBouned sampling unit.  
6) To maximize the utilization factor of our hardware resources, Keccak core will check the PISO status. If PISO contains 8 coefficients or more (the required inputs for RejBounded sampling unit), EMPTY flag will not be set, and Keccak will wait until the next cycle.

![A diagram of a computer componentDescription automatically generated](./images/MLDSA/image24.png)

### Masked-Keccak PISO stall (constant-time)

When `Sha3EnMasking = 1`, one masked SHAKE squeeze permutation takes
`K_masked ≈ 109` sampler cycles instead of ~12 unmasked. If RejBounded
consumed PISO at full rate the moment the first squeeze completes, the
downstream `data_valid_o` could de-assert mid-stream while waiting for
Keccak_2 — a seed-correlated stall that leaks the acceptance pattern
of the current polynomial.

To prevent this, `abr_sampler_top` stalls PISO reads to RejBounded for
`REJB_MASKED_KECCAK_HOLD_MASKED` sampler cycles on the FIRST
`sha3_state_dv` rising edge of each RejBounded activation. Keccak_2
gets a head start against the sampler drain, and by the time PISO_1
is empty PISO_2 is ready with overwhelming probability (see sizing
below). The stall applies only once per activation — subsequent
Keccak states do not need it because the FIFO is already primed.

**Sizing.** Failure = FIFO underruns during the parallel window
`[HOLD, K_masked − 1]`. In that window, 8-sampler accepts per cycle
follow `Bin(8, 15/16)` while downstream demand is `4/cycle`.
Equivalent condition:

$$
\Pr[\text{underrun}] \;=\;
\Pr\!\bigl[\mathrm{Bin}\bigl(8 \cdot \min(K_\mathrm{masked}-\mathrm{HOLD}, 34),\, 15/16\bigr)
\;<\; 4(K_\mathrm{masked}-\mathrm{HOLD})\bigr]
$$

Evaluated exactly (verified by 200 k-seed Monte-Carlo, agreement to
3 significant figures):

| HOLD | Pr[underrun] | log₂ Pr | verdict |
|-----:|:------------:|:-------:|---------|
|  45  | 1.9 × 10⁻¹  |  −2.4   | unsafe (18% failure) |
|  47  | 3.7 × 10⁻³  |  −8.1   | weak |
|  49  | 8.2 × 10⁻⁶  | −16.9   | marginal — ~2⁻¹³ per keygen (15 rejb polys), real leak |
|  55  | 2.4 × 10⁻¹⁸ | −58.5   | 2⁻⁵⁹ |
| **59** | **1.0 × 10⁻²⁹** | **−96** | **chosen — 2⁻⁹² per keygen** |
|  65  | 1.8 × 10⁻⁵⁰ | −165    | 2⁻¹⁶⁵ |
|  75  | 2.3 × 10⁻⁸⁶ | −284    | mathematical optimum |

**Why 59.** Each cycle of HOLD adds ≈ 7 bits of safety headroom until
75. HOLD = 49 gives per-op Pr ≈ 2⁻¹³ (an exploitable stall roughly
once per 8 k keygens); HOLD = 59 gives per-op Pr ≈ 2⁻⁹²
(negligible). Values above 75 shrink the PISO_1 drain window below 34
cycles, so safety decreases. HOLD = 59 saves 16 cycles per polynomial
versus 75 while sitting comfortably in the negligible-probability
constant-time regime, and is empirically confirmed to yield exactly
237-cycle RejBounded loops (spread = 0) across all seeds.

#### eta = 4 (ML-DSA-65)

The analysis above is specific to `eta = 2`. FIPS 204 Algorithm 15
accepts a half byte `b` only when `b < 15` at `eta = 2` (and returns
`2 - (b mod 5)`) or `b < 9` at `eta = 4` (and returns `4 - b`), so the
acceptance probability is **15/16 at eta = 2 but only 9/16 at eta = 4**. Reusing the
category-5 sizing at ML-DSA-65 would void the constant-time argument, so
the `eta = 4` bank is sized separately. Two independent conditions have
to hold.

**(a) Steady-state supply margin.** The downstream sink is a hard
`COEFF_PER_CLK = 4` coefficients per clock for the whole 64-cycle output
of a polynomial. If the sampler bank cannot beat that rate by a
comfortable margin, the drain is *supply* limited rather than *demand*
limited, and the loop length tracks the number of rejections in the
secret `s1`/`s2` sampling stream, for the entire polynomial and not just
inside the HOLD window.

| bank | lanes | accepts / clk | margin over 4 / clk |
|------|------:|--------------:|--------------------:|
| eta = 2 (category 5) | 8  | 7.50  | 1.875x |
| eta = 4, 8 lanes (naive reuse) | 8  | 4.50  | **1.125x - fails** |
| eta = 4, 12 lanes | 12 | 6.75  | 1.688x (below category 5) |
| eta = 4, 16 lanes | 16 | 9.00  | 2.250x |
| **eta = 4, 20 lanes (chosen)** | **20** | **11.25** | **2.812x** |
| eta = 4, 24 lanes | 24 | 13.50 | 3.375x (see below) |

A cycle-accurate Monte-Carlo of PISO + RejBounded + `abr_sample_buffer` +
the 4-coefficient sink (`tools/scripts/rejb_model.py`) confirms the table
for the unpadded loop. At 8 lanes and the category-5 HOLD of 59, 400 seeds
already spread the loop length over **16 cycles** (129 - 145). Over 150 k
seeds per point, the probability that the internal write trace departs
from its modal shape is 5.7e-3 at 16 lanes, 3.0e-4 at 20 lanes and 1.5e-4
at 24 lanes; the 10^6-seed run in (d) puts 20 lanes at 3.7e-4.
Twenty-four lanes cut the one-cycle start-up and sparse-beat shifts by
about an order of magnitude, but in whole 24-half-byte beats two Keccak
states yield only 528 usable half bytes instead of 540, so the third-state
shift of about 70 cycles rises about ninefold (exactly 1.4e-4 against
1.5e-5) and becomes the dominant term. The total only halves, while the
shifts that remain grow from one cycle to seventy. The pad in (c) fixes
the observable length at either count, so
`REJB_NUM_SAMPLERS_ETA4 = 20` keeps the smaller bank.

**(b) HOLD window underrun.** The closed form from the previous section
applies with `p = 9/16`. The PISO hands the lanes whole beats of `NS`
half bytes, so the window supply is capped at the whole beats one Keccak state
holds - `floor(272/NS)*NS`, which is 260 half bytes at 20 lanes (the other 12
carry into the next state). Beyond about 12 lanes this term is therefore
governed mainly by HOLD:

| HOLD | Pr[underrun], 20 lanes | log2 Pr | verdict |
|-----:|:----------------------:|:-------:|---------|
| 59 (category-5 value) | 1.0        |   0   | **unsafe - always underruns** |
| 70   | 8.8 x 10^-1 |  -0.2  | unsafe |
| 80   | 6.5 x 10^-5 | -13.9  | marginal |
| **85** | **1.3 x 10^-10** | **-32.9** | **chosen** |
| 90   | 3.8 x 10^-19 | -61.2  | more margin, 5 more cycles |
| 95   | 6.4 x 10^-31 | -100.3 | diminishing |

`REJB_MASKED_KECCAK_HOLD_ETA4 = 85` mirrors the category-5 style of
taking the marginal value (80) and adding a few cycles of margin, exactly
as 49 -> 59 was done for `eta = 2`. An underrun at `HOLD = 85` cannot reach
the observable length, which the pad in (c) fixes; it can only move internal
write beats, and at `2^-32.9` per polynomial it is far smaller than the other
internal-trace terms listed in (d).

**Measured result.** `abr_sampler_top` carries a simulation-only profiler
(enabled with the `+abr_rejb_profile` plusarg) that times every RejBounded
activation and prints `ABR_REJB_LEN`. It reports two lengths:

* `nat` - `sampler_start_i` to `sampler_done`, the natural length of the
  sampling loop;
* `len` - `sampler_start_i` to `sampler_busy_o` falling, the **observable**
  length, which is what the sequencer and any external observer see. This is
  the one the constant-time claim rests on, and `min`/`max`/`spread` track it.

At `eta = 2` the two are the same. At `eta = 4` the `ABR_SAMPLER_PAD` state
described under (c) below makes `len` constant at `REJB_ETA4_FIXED_LEN` while
`nat` remains the un-padded loop length. Against the KAT suites, measuring the
natural loop length:

| parameter set | eta | lanes | HOLD | activations | loop length | spread |
|---------------|----:|------:|-----:|------------:|------------:|-------:|
| ML-DSA-87 (category 5) | 2 | 8  | 59 | 45 | 234 | **0** |
| ML-DSA-65              | 4 | 20 | 85 | 22 | 260 | **0** |

Both sets measure exactly `175 + HOLD` cycles in every activation. The
175-cycle constant is the fixed FSM and first-masked-squeeze latency, and no
measured activation stalled the drain - had one stalled, its length would
exceed `175 + HOLD`. That is a measurement over the activations the suites
happen to contain, not a guarantee: (d) lists the rare accept patterns that do
lengthen the loop, by one cycle or, at `eta = 4`, by a masked permutation.
Category-5 keygen latency is unchanged, so the 234 here and the 237-cycle figure quoted earlier in this
section describe the same loop measured between different start and end
events.

The KAT suites use fixed seeds. The randomized keygen+sign+verify tests
(`ML_DSA_{44,65,87}_randomized_kg_sign_verify_test`) repeat the measurement on
random seeds, which is the case a timing argument actually rests on, and
reproduce it exactly:

| test | eta | activations | loop length | spread |
|------|----:|------------:|------------:|-------:|
| `ML_DSA_44_randomized_kg_sign_verify` | 2 | 24 | 234 | **0** |
| `ML_DSA_65_randomized_kg_sign_verify` | 4 | 33 | 260 | **0** |
| `ML_DSA_87_randomized_kg_sign_verify` | 2 | 45 | 234 | **0** |

These are natural loop lengths (`nat`). The observable length (`len`) runs two
cycles longer in every case - the FSM spends one cycle in `ABR_SAMPLER_DONE`
and one more before `sampler_busy_o` falls - so the measured observable lengths
are **236** at `eta = 2` (`234 + 2`) and a constant **481** at `eta = 4`
(`REJB_ETA4_FIXED_LEN + 2 = 479 + 2`), both with `spread = 0`. That the `+2`
tail is identical at both parameter sets and across every activation is the
measurement that retires the one structural assumption in this argument, namely
that the `splitter_en | splitter_ready` term folded into `sampler_busy_o` has a
fixed, data-independent tail.

Re-run the measurement after any change to `REJB_NUM_SAMPLERS_*`,
`REJB_MASKED_KECCAK_HOLD_*`, the PISO width, or the masked Keccak latency: run
`ML_DSA_65_keygen_KATs_test` with the `+abr_rejb_profile` plusarg and check that
every `ABR_REJB_LEN` line in the simulation log reports `spread=0`.

**(c) Whole-polynomial supply, and the `ABR_SAMPLER_PAD` state.** Conditions
(a) and (b) make the *drain* demand-limited in steady state, but the loop only
finishes on time **if the resident Keccak states supply the 256 coefficients
the polynomial needs**. That proviso is a third condition, and at `eta = 4` it
is the one that moves the observable length.

`hold_o` back-pressures the PISO, so at most two Keccak states are resident
when the drain begins. Two states hold 544 half bytes, of which the 20 lanes
see 540 in whole beats (the other 4 carry into the third state), and at
`p = 9/16`

$$
\Pr\!\bigl[\mathrm{Bin}(540,\,9/16) < 256\bigr] \;=\; 1.546 \times 10^{-5}
$$

so roughly one polynomial in 64 700 needs a third squeeze and runs about a
masked permutation long. At `eta = 2` the same figure is `5.3e-194`, which is
why category 5 never had to address this.

**Raising HOLD does not close it** - the third state cannot be accommodated
however long the first drain is delayed. **Growing the PISO does not close it
either:** the binding constraint is not buffer depth but the masked permutation
*rate*. Keccak state *n* is not available before

$$
111 + 109\,(n-1) \ \text{sampler cycles}
$$

whatever the buffer depth, while the drain has ended by cycle 260. State 3
arrives at about cycle 329 into a loop that finished 69 cycles earlier. A
deeper PISO would let state 3 be *stored* sooner, not *produced* sooner.

The only closure is therefore **time**. `abr_sampler_top` gives the `eta = 4`
RejBounded activation a compile-time constant observable length: when the
sampling loop completes, the FSM moves to a new `ABR_SAMPLER_PAD` state and
keeps `sampler_busy_o` asserted until `REJB_ETA4_FIXED_LEN` cycles have
elapsed since `sampler_start_i`. Because `abr_ctrl` gates sequencer advance on
`~sampler_busy_i`, this is the length an external observer actually sees.

**Sizing the pad.** The pad has to cover the longest activation over every
placement of the accepts, not the typical one. `tools/scripts/rejb_model.py`
searches placements - it rejects every half byte of a prefix and then accepts
at a fixed rate, which pushes the 256th accept as late as the states allow, and
cross-checks that with a randomized hill climb over arbitrary per-beat accept
counts. Grouped by the number of Keccak states the 256 accepts need, the worst
observable lengths are:

| states needed | half bytes in whole beats | worst observable length |
|---:|---:|---:|
| 2 | 540 | 285 |
| 3 | 800 | 393 |
| 4 | 1080 | 503 |

Each further state adds about one masked permutation, `K_masked = 109`, as the
arrival bound above predicts. `REJB_ETA4_FIXED_LEN = 479` therefore covers
every activation whose accepts fit in three states, with 86 cycles of margin.
It does **not** cover every activation that needs a fourth state, which can
run to 503 cycles. The residual is the probability that three states fall
short (`tools/scripts/rejb_exact.py`):

| pad covers | half bytes | Pr[short] | log2 | per ML-DSA-65 keygen (11 polys) |
|---|---:|:--|--:|--:|
| 2 states (no pad) | 540 | 1.5e-5 | -16.0 | 2^-12.5 |
| **3 states (`REJB_ETA4_FIXED_LEN = 479`)** | **800** | **5.7e-44** | **-143.6** | **2^-140.2** |
| 4 states (would need 503) | 1080 | 1.0e-105 | -348.7 | 2^-345.3 |

The category-5 `HOLD = 59` choice targets `2^-92` per keygen, so `2^-140.2` is
well below the bar this design already accepted. Growing the pad to cover
the four-state row as well would cost a further 24 cycles per polynomial for
margin the design does not need, so the pad stays at 479. If an activation
ever does need a fourth state and outlasts the pad,
`ERR_REJB_ETA4_PAD_UNDERSIZED` fires in simulation.

**Cost.** 260 -> 479 cycles per RejBounded polynomial, about +2.4 k cycles per
ML-DSA-65 keygen. RejBounded is used **only in keygen** - signing reads `s1`
and `s2` from the secret key and never samples them - so signature and
verification latency are completely unchanged, and no other parameter set is
affected at all. At `eta = 2` the pad is inactive: `rejb_pad_hold` is gated by
`mldsa_eta4_i`, so `ABR_SAMPLER_PAD` is never entered and the category-5 timing
is untouched.

**(d) What the pad does not equalise, and how the residual could be reduced.**
The pad fixes the *observable* length. The internal trace - the cycles on which
the 64 sample-memory write beats land, and the number of masked Keccak
permutations - can still differ between activations. A cycle model of the
drain (`tools/scripts/rejb_model.py`, 10^6 random polynomials per `eta`) and
exact evaluation where a closed form exists give:

| mechanism | effect on the internal trace | eta = 4, per polynomial | eta = 2, per polynomial |
|---|---|:-:|:-:|
| start-up underrun: the first beat after HOLD has fewer than 4 accepts, so the sample buffer cannot issue the first write | first and last write one cycle late | 1.8e-4 (exact) | 4.6e-5 (exact) |
| sparse beat: a later beat with one or two accepts while the buffer holds five entries | last write one cycle late | 1.6e-4 | 1.1e-5 |
| third Keccak state needed, (c) | one extra masked permutation, last write about 70 cycles late | 1.5e-5 (exact) | 5.3e-194 (exact) |
| HOLD-window underrun, (b) | write beats move | 1.3e-10 (closed form) | 1.0e-29 (closed form) |
| **any of the above (Monte Carlo)** | | **3.7e-4** | **5.9e-5** |

The number of write beats is always 64. At `eta = 4` none of these reach the
observable length, which the pad holds at 479; about `4e-3` of ML-DSA-65 keygens
contain one such activation. The profiler's `ABR_REJB_WTRACE` line reports, for
every `eta = 4` activation, `beats = 64` with the first write at cycle 198 and the
last at 261, and `firstspread = lastspread = beatspread = 0` across every seed
in the randomized suite - consistent with the table, since a regression of a
few dozen activations is expected to contain none of these cases.

The `eta = 2` column is the category-5 path, which this change leaves as it is
and which ML-DSA-44 shares. It has the same start-up and sparse-beat cases, and
because there is no pad at `eta = 2` they lengthen the *observable* activation by
one cycle as well, at about `5.9e-5` per polynomial (about `9e-4` per ML-DSA-87
keygen). Its two-state supply shortfall of `5.3e-194` is why `eta = 2` never
needed a pad; it does not make the internal trace constant.

All of these effects depend only on *which* half bytes were rejected, never on
the values of the accepted ones: an accepted half byte is uniform over the
accepted range whatever the rejection pattern, so the coefficients of `s1` and
`s2` are independent of it. What the trace exposes is the rejection pattern of
the SHAKE stream derived from the secret seed, which is why it is recorded here
for the side-channel review rather than dismissed.

The third-state row can be removed by making the squeeze count itself a
compile-time constant: always perform three squeezes at `eta = 4` instead of
stopping at two whenever the polynomial happens to be satisfied. Three squeezes
supply 800 half bytes in whole beats; the mean number of accepts is 450 with
`sigma ~ 14.0`, so 256 sits at about `-13.8 sigma` and the probability of still
falling short is `5.7e-44`. That would cost **no additional observable cycles**,
because every three-state activation already fits in `REJB_ETA4_FIXED_LEN = 479`.
It would not remove the one-cycle rows, which come from the sample buffer issuing
its first write as soon as it holds four entries; removing those needs the
writes decoupled from the arrival of accepts - for example a start threshold or
a deeper buffer so that the drain runs from a fixed cycle - and that would change
the `eta = 2` timing too.

Neither is done in this change. Forcing the squeeze count is not local to the
pad: three coupled edits would be required, and one of them is a correctness
hazard:

1. `sampler_done` is combinational (`coeff_cnt == ABR_COEFF_CNT/4`) and drives
   `zeroize_rejb`, `zeroize_sha3` and `zeroize_piso` in the same cycle. Those
   interlocks would have to be deferred to the end of the forced squeeze
   sequence, which moves a zeroize of masked state.
2. The same `sampler_done` resets `coeff_cnt` and `dest_addr` to zero. If the
   sampler bank keeps producing `rejb_dv` during the forced extra squeeze,
   `sampler_mem_dv_pre` stays asserted and the extra coefficients are written
   back over the **start of the polynomial**. Memory writes would have to be
   gated independently of the squeeze control.
3. The `ABR_SAMPLER_RUN` / `ABR_SAMPLER_WAIT` handshake stops asserting
   `sha3_run` as soon as `sampler_done`, so the squeeze counter and its
   terminal condition are new state in the sampler FSM.

Both are changes to the masked datapath, and the buffer change also to the
category-5 timing, so each needs its own SCA review and its own assertions
rather than riding along with a parameter-set change. They are recorded here as
the identified closures for the internal-trace residual.

**Guard rails.** Four assertions protect the sizing:

* `ERR_REJB_ETA4_PAD_UNDERSIZED` - if the natural `sampler_done` ever lands
  after the pad has already expired, the activation escapes through the
  unpadded path and the length becomes secret-dependent again. This fires
  immediately if `REJB_ETA4_FIXED_LEN` is ever undersized, for example after a
  change to `K_masked`, the lane count, HOLD or the PISO width.
* `ERR_REJB_PAD_AT_ETA2` - the pad must never be entered at `eta = 2`, which
  pins the category-5 timing.
* `ERR_REJB_ETA4_EARLY_DONE` - an `eta = 4` RejBounded activation must not be
  able to reach `ABR_SAMPLER_DONE`, and therefore must not be able to drop
  `sampler_busy_o`, before the pad has expired. This is the direct statement of
  the constant observable length; `ERR_REJB_ETA4_PAD_UNDERSIZED` only says that
  the natural completion lands inside the pad window.
* `ERR_REJB_START_DURING_PAD` - a start pulse must never land in the pad. The
  sequencer gates a new start on `~sampler_busy_i` so it cannot, but if it ever
  did it would reset the pad counter without launching an operation.

**What the claim covers, and what it does not.** The pad equalises
`sampler_busy_o`, which is the only thing `abr_ctrl` and therefore anything
outside Adams-Bridge can observe: `ABR_CTRL_DONE` advances the sequencer on
`~sampler_busy_i`, so the whole keygen schedule downstream of a RejBounded
activation now moves on a fixed cycle. It does **not** equalise the *internal*
activity trace: in about `3.7e-4` of `eta = 4` polynomials the
`sampler_mem_dv_o` write beats to the sample memory move - by one cycle in most
of them, and by about `K_masked` cycles, with an extra masked Keccak
permutation, in the `1.5e-5` that need a third state - inside a busy window that
is now constant. That difference is invisible architecturally - the sample
memory is internal to `abr_top` - but it is a power and EM difference, and it is
called out here rather than hidden so that the side-channel review has it in
scope.

The activity inside `abr_sampler_top` that produces those writes is not
constant either, and it varies far more often. The number of half bytes each
beat accepts sets the RejBounded back-pressure (`data_hold_o`), and through it
the cycles on which the PISO refills and the masked Keccak starts its next
permutation. Those cycles differ between activations in nearly every
polynomial, at `eta = 4` and on the `eta = 2` path alike; the `eta = 2` path is
not changed here and has always behaved this way. Like the write trace, this
timing never reaches `sampler_busy_o`, but it is a power and EM difference
inside the sampler and is in scope for the same side-channel review.

The category-5 path has the same one-cycle internal cases but no pad, so there
they reach the observable length as well; (d) gives the rates. At `eta = 4` the
external length is fixed except with probability `2^-143.6` per polynomial,
while the sample-memory write trace differs with probability about `3.7e-4`
and the sampler-internal timing above differs in nearly every polynomial; only
the external one could be closed without restructuring the datapath. The profiler
therefore measures both: `ABR_REJB_LEN` reports the observable length and
`ABR_REJB_WTRACE` reports the first beat, last beat and beat count of the write
trace, so that the write trace is measured over the whole regression rather
than assumed.

**Residual leak surface after the pad.** What remains in the observable length
is `2^-140.2` per ML-DSA-65 keygen, below the `2^-92` bound the category-5 HOLD
was sized against; the internal-trace cases in (d) and the sampler-internal
timing described above remain for the side-channel review. For completeness,
the same class of residual exists in `rej_sampler` (ExpandA) and is not padded
there - deliberately, because ExpandA samples the
*public* matrix **A** from the *public* seed rho, so a seed-dependent length
leaks nothing secret. RejBounded is padded precisely because it samples the
secret `s1`/`s2`.

**Implementation.** The two banks are physically separate
(`rej_bounded_ctrl`): the category-5 path keeps 8 `rej_bounded2` lanes
and a 3-bit `abr_sample_buffer`, and the `eta = 4` path adds 20
`rej_bounded4` lanes and a 4-bit buffer. The
input valid of each bank is gated by `eta4_i` so the inactive bank never
fills, and the outputs are muxed on `eta4_i`, which is the public
parameter set and never secret material. Splitting the banks (rather than
widening the shared one) keeps the category-5 buffer at exactly
3 bits. `abr_sampler_top` selects the
matching PISO output rate through the new `ABR_REJB4_MODE`, so the PISO
hands over 20 half bytes per cycle instead of 8.

## SampleInBall architecture

SampleInBall is a procedure that uses the SHAKE256 of a seed ρ to produce a random element of Bτ. The procedure uses the Fisher-Yates shuffle method. The signs of the nonzero entries of c are determined by the first 8 bytes of H(ρ), and the following bytes of H(ρ) are used to determine the locations of those nonzero entries.

We propose an architecture to remove the cost of memory access from Keccak to SampleInBall, and from SampleInBall to NTT. This requires a specific pattern of coefficients for NTT that prevents excessive buffering or interference between them. It also lowers the rejection rate and speeds up SampleInBall while maintaining small and efficient architecture.

High-level architecture is illustrated as follows:

![A diagram of a sign-building processDescription automatically generated](./images/MLDSA/image25.png)

### Keccak interface to SampleInBall

Keccak is used in SHAKE-256 configuration for SampleInBall operation. Hence, it will take the input seed  with 256-bit and generates 1088-bit output after each round. 

The first τ bits (τ \= 60 in the case of ML-DSA-87) in the first 8 bytes of this random stream are interpreted as τ random sign bits si ∈ {0, 1}, i \= 0, . . . , τ − 1\. The remaining 64 − τ bits are discarded. 

The remaining random bits are used for sampling. Since each 8-bit is used for one sample, the first round of Keccak output provides (1088-64)/8=128 samples. The number of valid samples needed is 60\. Because this is a sampling operation that is non-deterministic, if more samples are required, Keccak will run again and produce 1088/8=136 additional samples. Hence, there are two paths for Keccak input. While the input seed  can be set by controller for each new polynomial c, the loop path is used to rerun Keccak for completing the previous polynomial.

SampleInBall cannot take all samples parallelly since it makes hardware architecture too costly and complex. Therefore, we propose a parallel-input serial-output (PISO) unit in between to store the Keccak output and feed SampleInBall unit sequentially.

### SampleInBall

This unit takes data from the output of SHAKE-256 stored in a PISO buffer. The required cycles for this unit are variable due to the non-deterministic pattern of sampling. But this operation can only be finished with 60 valid samples.

In our optimized architecture, this unit works in parallel with the Keccak core. Therefore, the latency for Keccak sampling (for the second round and next) is absorbed within the latency for a concurrently running SampleInBall core. 

The NTT unit needs to take four coefficients per cycle. This implies that the output contains four samples per each address as follows:

![A screenshot of a gameDescription automatically generated](./images/MLDSA/image26.png)

SampleInBall algorithm is as follows:
```cpp
1) Initialize c = c0 c1 . . . c255 = 0 0 . . . 0   
2) for i := 256 − τ to 255   
3)     j ← {0, 1, . . . , i}   
4)     s ← {0, 1}   
5)     ci := cj   
6)     cj := (−1)s   
7) return c
```
SampleInBall includes three main operations:

1) Check the validity of input samples respect to parameter i (line 3 of algorithm)  
2) Store the sign s (line 4 of algorithm)  
3) Shuffle the stored polynomial c respect to parameter i, j, and s (line 5 and 6 of algorithm)

To recall, for ML-DSA-87 with τ \= 60, 60 valid samples are required. 

Validity check on the input sample depends on the iteration number i while a sample greater than i will be rejected. Hence, the probability of failure for each round would be:

![A graph with a lineDescription automatically generated](./images/MLDSA/image27.png)

*Rejection rate for each round of SampleInBall operation*

To reduce the failure probability and avoid any wait cycle in polynomial multiplication, 4 samples are fed into SampleInBall while only 1 of them will be passed to shuffling unit. This decision reduces the probability of failure to:

$probability of having 4 rejected inputs=(rejection rate)^4$

In the worst case scenario (the first iteration with i=196), the failure probability is:

$(0.23046)^4=0.00282$

The unused coefficients will be processed in the next cycle when i increments. The architecture is as follows:

![A diagram of a computer programDescription automatically generated](./images/MLDSA/image28.png)

*Sampling phase of SampleInBall architecture*

The first 2 cycles is used to store the sign bits into the sign buffer. After that, each 32 bits of input will be divided into 4 samples. Each sample is compared to i and the first valid sample is passed into the shuffling step.

Controller uses a counter to manage i value. The counter starts at 196 (for ML-DSA-87) and goes up after a valid coefficient is found.

When a valid coefficient is found, valid flag will be set and the chosen sample (known by j), i, and s will be transferred to shuffling unit. Then, the counter is incremented, and the remaining samples will be compared to the new i value. 

The architecture of shuffling unit is as follows:

![A diagram of a computerDescription automatically generated](./images/MLDSA/image29.png)

*Shuffling phase of SampleInBall architecture*

A polynomial c is stored in a memory that has four coefficients for each address. This pattern is needed for NTT operation that works on the output of SampleInBall. The memory has two ports that can read or write data.

Each input sample needs two cycles. In the first cycle, the memory reads the two addresses that have i and j, and in the second cycle, the memory saves the new coefficients.

The read data from address j will be updated with 1 or q-1 based on the s value, while the original value of j is transferred to address i using a multiplexer and demultiplexer.

When i and j have the same address, both ports try to write to the same location in the second cycle. To avoid this, the red path is used to turn off port a for address j. But then, j will be changed in the same buffer that has i (port b) and will be saved into memory.

## Decompose Architecture

Decompose unit is used in signing operation of Dilithium. It decomposes r into (r1,r0) such that r ≡ r1(2γ2)+r0 mod q. The output of decompose has two parts. While r0 will be stored into memory, r1 will be encoded and then be stored into Keccak SIPO input buffer to run SHAKE256. 

![A diagram of a processDescription automatically generated](./images/MLDSA/image19.png)

There are k polynomials (k=8 for ML-DSA-87) that needs to be decomposed as follows:

$$
w=
\begin{bmatrix}
w_0  \\
\vdots \\
w_{k-1}
\end{bmatrix}
$$

Due to our memory configuration that stores 4 coefficients per address, we need 4 parallel cores for decompose and encode units to match the throughout between these modules.

![A diagram of a computer programDescription automatically generated](./images/MLDSA/image20.png)


Decompose algorithm plays a crucial role by breaking down the coefficients of a polynomial into smaller parts. Decompose calculates high and low bits r1 and r0 such that:

$$
r = r_1  · 2 γ_2  + r_0   {mod} q
$$

where:

$$
-γ2 < r0 \leq γ2
$$

except for the border case when r \- r0=q – 1. In the border case, the high bits r1 are made zero, and the low bits r0 are reduced by one.

**Definition:**

* mod α:  If α is a positive integer and m ∈ Z or m ∈ Zα, then m mod α denotes the unique element m ′∈ Z in the range 0 ≤ m ′ \< α such that m and m ′ are congruent modulo α.    
* mod± α:  If α is a positive integer and m ∈ Z or m ∈ Zα, then m mod± α denotes the unique element m ′∈ Z in the range −α/2 \< m ′ ≤ α/2 such that m and m ′ are congruent modulo α.

High-level architecture is illustrated as follows:

![A diagram of a block diagramDescription automatically generated](./images/MLDSA/image30.png)

The modular reduction architecture is as follows:

 ![](./images/MLDSA/image31.png)

| r0 mod 22 down limit | r0 mod 22 Up limit |            r0             |
| :------------------: | :----------------: | :-----------------------: |
|          0           |         γ2         |        r0 mod 2 γ2        |
|        γ2\+1         |       2γ2\-1       | (r0 mod 2 γ2) \+ (q-2 γ2) |

Our suggested design calculates two shares of r0 and r1 at the same time. We use a lookup table with 16 parallel comparisons to find the value of r1 from r based on the following graph:

![](./images/MLDSA/image32.png)

*r1 value based on the given r*

| r down limit | r Up limit | r1  |
| :----------: | :--------: | :-: |
|      0       |     γ2     |  0  |
|    γ2\+1     |    3γ2     |  1  |
|    3γ2\+1    |    5γ2     |  2  |
|    5γ2\+1    |    7γ2     |  3  |
|    7γ2\+1    |    9γ2     |  4  |
|    9γ2\+1    |    11γ2    |  5  |
|   11γ2\+1    |    13γ2    |  6  |
|   13γ2\+1    |    15γ2    |  7  |
|   15γ2\+1    |    17γ2    |  8  |
|   17γ2\+1    |    19γ2    |  9  |
|   19γ2\+1    |    21γ2    | 10  |
|   21γ2\+1    |    23γ2    | 11  |
|   23γ2\+1    |    25γ2    | 12  |
|   25γ2\+1    |    27γ2    | 13  |
|   27γ2\+1    |    29γ2    | 14  |
|   29γ2\+1    |    31γ2    | 15  |
|   31γ2\+1    |    q-1     |  0  |

To compute r0 mod± 2γ2, at the same time with r1 computation, a modular reduction operation will be applied to the input value r with respect to 2γ2 to compute r0 mod 2γ2. The result can be mapped into mod± 2γ2 range by subtracting 2γ2 when the result is greater than γ2. However, at the end all shares should be modulus q. For that, instead of subtracting 2γ2, we perform an addition with q-2γ2 to the results.

The expected r0 for different values of r is illustrated as follows:

![A graph with lines and numbersDescription automatically generated](./images/MLDSA/image33.png)

*r0 value based on the given r (without considering boarder case)*

Using this technique, we could achieve r0 and r1 for all cases expect the border case where r \- r0=q – 1. This case can be detected inside r1 decompose architecture shown by red. In this case, the lookup table sets the value of 0 for r1, while r1 will be set as follows:

r0=r0-1=r-q+1-1=r-q≡r mod q

![A graph with a line graphDescription automatically generated](./images/MLDSA/image34.png)

*r0 value based on the given r considering boarder case*

### Performance of Decompose

There are k polynomials with 256 coefficients for each that need to be fed into decompose unit in pipeline method. After having 1088-bit input into SIPO, Keccak will be enabled parallel with decompose and encode units.  However, the last round of Keccak will be performed after processing all coefficients. Each round of Keccak takes 12 cycles which allows processing of 48 coefficients. Since the output length of each encode unit is 4 bits, Keccak works faster than decompose/encode units and SIPO will not have overflow issue.

For a complete decompose/encode/hash operation for Dilithium ML-DSA-87 with 8 polynomials, 8\*256/4 \+ 12 \= 524 cycles are required using pipelined architecture.

## MakeHint Architecture

The basic approach of the MakeHint(z, r) function involves decomposing both r and r+z into two parts: (r1, r0) for r and (rz1, rz0) for r+z. It then proceeds to evaluate whether r1 and rz1 are identical. In the event that r1 does not match rz1, it indicates that a hint is necessary to proceed. This process is essential for determining when additional information is required to resolve discrepancies between the compared segments.

However, decompose function is expensive on hardware to be implemented. Furthermore, performing a sequential decompose function using a shared hardware resource requires more latency.

The process of implementing the decompose function is notably resource-intensive and can incur significant costs when executed on hardware. Additionally, the sequential execution of this function, particularly when it relies on a common hardware resource, tends to introduce increased latency. This is due to the fact that shared resources often necessitate additional time to manage concurrent operations, which can result in delays and reduced efficiency.

The following architecture shows Dilithium algorithm to compute h=MakeHint(−ct0, w − cs2 \+ ct0). There are several decompose operations embedded into HighBits, LowBits, and MakeHint functions, shown by red.

![A diagram of a block diagramDescription automatically generated](./images/MLDSA/image35.png)

As an alternative and more efficient way, we can use a method to realize where hint needs to be generated as follows:

To compute h=MakeHint(−ct0, w − cs2 \+ ct0), first note is that instead of computing (r1, r0) \= Decomposeq (w−cs2, α) and checking whether ‖r0‖\<2 \- β and r1 \= w1, it is equivalent to just check that ‖w0-cs2‖\<2\-β, where w0 is the low part of w. If this check passes, w0 − cs2 is the low part of w − cs2. Next, recall that by the definition of the MakeHint function, a coefficient of a polynomial in h as computed is non-zero precisely if the high parts of the corresponding coefficients of w − cs2 and w − cs2 \+ ct0 differ. Now, we have already computed the full decomposition w \= αw1 \+ w0 of w, and we know that αw1 \+ (w0 −cs2) is the correct decomposition of w−cs2. But then, αw1 \+ (w0 −cs2 \+ct0) is the correct decomposition of w − cs2 \+ ct0 (i.e. the high part is w1) if and only if each coefficient of w0 − cs2 \+ ct0 lies in the interval (−γ2, γ2\], or, when some coefficient is −γ2 and the corresponding coefficient of w1 is zero. The last condition is due to the border case in the Decompose function. On the other hand, if these conditions are not true, then the high parts must differ, and it then follows that for computing the hint vector h it suffices to just check these conditions on the coefficients of w0 − cs2 \+ ct0. This algorithm is shown as follows:

![A diagram of a block diagramDescription automatically generated](./images/MLDSA/image36.png)

The alternative algorithm reduces the decompose cost by modifying the MakeHint to enhance the efficiency of the architecture. We propose efficient architecture for performing the alternative MakeHint operation on hardware platform and accelerate this operation using a pipeline architecture. 

High-level architecture is illustrated as follows:

![A diagram of a computer programDescription automatically generated](./images/MLDSA/image37.png)

### Hint Sum and Hint BitPack

In Dilithium signing algorithm, the output of Makehint (hint output) is further processed to generate the encoded ‘h’ component of the signature. Additionally, one of the validity checks in signing algorithm uses hint sum to determine validity of the generated signature. These post-processing steps can be embedded into the Makehint architecture to avoid latency overhead while maintaining low complexity. The following figure shows the embedded logic into Makehint to generate the required outputs.

![A diagram of a machineDescription automatically generated](./images/MLDSA/image38.png)

Hint Sum:

In the pipelined architecture, as 4 hints are generated every cycle, they are accumulated every cycle for all 8 polynomials. 

{if hintsum\> ω invalid\_h=1 else invalid\_h=0 

Hint BitPack:

The output of hint bitpack is a byte string ‘y’ of which \[ω\-1:0\] bytes are the indices at which the generated hint is non-zero. \[ω\+k-1 : ω\] bytes are the total number of indices per polynomial at which the hint is non-zero. If the number of non-zero hints is \< ω, the rest of the entries of y are filled with 0s. If the number of non-zero hints is \> ω, Makehint flow continues for the remaining coefficients and the ‘y’ array is overwritten with the subsequent values. In this case, the ‘h’ component is invalid and the signature is discarded.

The following table shows an example of construction of y array per polynomial based on generated hints.

| Polynomial | Hint\[3:0\] | Index\[3:0\]\[7:0\] | y\[ω\-1:0\]                     |
| :--------- | :---------- | :------------------ | :------------------------------ |
| 0          | 1-1-0-0     | 3-2-1-0             | 3-2                             |
| 0          | 0-1-0-1     | 7-6-5-4             | 6-4-3-2                         |
| 0          | 0-0-1-0     | 11-10-9-8           | 9-6-4-3-2                       |
| …          | …           | …                   | …-9-6-4-3-2                     |
| 1          | 1-1-1-0     | 3-2-1-0             | 3-2-1-…-9-6-4-3-2               |
| 1          | 0-1-1-0     | 7-6-5-4             | 6-5-3-2-1-…-9-6-4-3-2           |
| …          | …           | …                   | …-6-5-3-2-1-…-9-6-4-3-2         |
| 2          | 0-0-0-0     | 3-2-1-0             | …-6-5-3-2-1-…-9-6-4-3-2         |
| 2          | 0-0-0-1     | 7-6-5-4             | 4-…-6-5-3-2-1-…-9-6-4-3-2       |
| 2          | 1-1-0-0     | 11-10-9-8           | 11-10-4-…-6-5-3-2-1-…-9-6-4-3-2 |
| …          | …           | …                   | …                               |

To optimize area, 1 dword of ‘y’ buffer is written directly to the register API. The buffer generates a valid signal after accumulating 1 dword worth of data which can be used as a write enable for the register API. To protect the signature from intermittent firmware reads, the signature register is lockable. The lock is asserted during signing flow and is only unlocked after the entire flow has been completed.

At the end of all polynomials, the hintsum is written to the register API to construct the y\[ω\+k-1:ω\] locations of the byte string.

It is possible that during the last cycle of the last polynomial, the index buffer contains \< 1 dword of index values to be written to the reg API. To accommodate this scenario, the controller flushes out the buffer at the end of the last polynomial and writes the remaining data to the register API.

## W1Encode Architecture

The signer’s commitment is shown by w, while this value needs to be decomposed into two shares to provide the required hint as a part of signature. The output of decompose is shown by (w1, w0) which presents the higher and lower parts of the given input. While w0 can be stored into the memory, the value of w1 is required to compute commitment hash using SHAKE256 operation. The following equation shows this operation:

c=H(μ||w1Encodew1)

Where  is a 512-bit value computed based on the message and || means the concatenation between these two parts.

In ML-DSA-87 algorithm, there are 8 polynomials for w shown by w0 to w7. Furthermore, higher parts of each coefficient of these polynomials, shown by w1, is a value in \[0:15\] range that can be presented by 4 bits. Based on this, the total input size for performing SHAKE256 is:

inputsize=512size of μ+8poly number\*256coeff per poly\*4higher bit per coeff=8,704 bits

Since SHAKE256 takes only 1088 bits per each round, we have to feed these values sequentially. However, due to the prefix value of , and also the SHAKE256 input size does not divide evenly by each polynomial w1 size (which is 256\*4=1024 bits), the pattern of feeding decompose results into hashing buffer is challenging.

There are k polynomials (k=8 for ML-DSA-87) that needs to be decomposed as follows:

$$
w=
\begin{bmatrix}
w_0  \\
\vdots \\
w_{k-1}
\end{bmatrix}
$$

Due to our memory configuration that stores 4 coefficients per address, we need 4 parallel cores for decompose and encode units to match the throughout between these modules.

![A diagram of a computer programDescription automatically generated](./images/MLDSA/image39.png)

To optimize the performance and remove the cost of memory, we use a pipeline architecture for encode that processes the input values and feed them into Keccak buffer. The following figure shows the optimized architecture for W1Encoder.

![A diagram of a computer programDescription automatically generated](./images/MLDSA/image40.png)

In the suggested design, every cycle, 4 coefficients for w1 are calculated from the decompose unit and then sent to the encode unit. Each coefficient is represented by 4 bits, making a total of 16 bits. However, the Keccak buffer only accepts input in 64-bit chunks. Therefore, a shift register is used to store the coefficients and pass a 64-bit chunk every 4 cycles to the Keccak SIPO buffer. An internal counter is used to control when the Keccak SIPO buffer takes this 64-bit chunk every 4 cycles.

Meanwhile, Keccak SIPO buffer can store 1088 bits of data and then activate Keccak to process it. The internal counter counts the number of writes on Keccak SIPO, and when it reaches 17 (17\*64 \= 1088 bits), Keccak enable is triggered. Because of Keccak architecture, SIPO can keep buffering a new input while Keccak works on the previous stored data. 

The very first iteration of Keccak contains a 512-bit value shown by , which the high-level controller puts in Keccak SIPO buffer before decompose/encode process. So, only 576 bits of SIPO are left for encoding output. We suggest starting with a counter value of 8 to deal with this edge case in the first Keccak round. The other rounds have 17 SIPO write enable.

The following figure shows the counter architecture. The first two bits is used to enable SIPO buffer, while the remaining bits of \[6:2\] is used to enable Keccak process. 

![A diagram of a numberDescription automatically generated](./images/MLDSA/image41.png)

The following table reports the SIPO input for different Keccak rounds.

| Keccak SHAKE256 Round | Buffer input  | Bits |
| :-------------------- | :------------ | :--- |
| 1                     | μ             | 512  |
|                       | w0\[143:0\]   | 576  |
| 2                     | w0\[255:144\] | 448  |
|                       | w1\[159:0\]   | 640  |
| 3                     | w1\[255:160\] | 384  |
|                       | w2\[175:0\]   | 704  |
| 4                     | w2\[255:176\] | 320  |
|                       | w3\[191:0\]   | 768  |
| 5                     | w3\[255:192\] | 256  |
|                       | w4\[207:0\]   | 832  |
| 6                     | w4\[255:208\] | 192  |
|                       | w5\[223:0\]   | 896  |
| 7                     | w5\[255:224\] | 128  |
|                       | w6\[239:0\]   | 960  |
| 8                     | w6\[255:240\] | 64   |
|                       | w7\[255:0\]   | 1024 |
| 9                     | padding       | 1088 |

When the whole polynomials are done in the first 8 rounds of Keccak and Keccak done signal is asserted, the encode done signal is asserted and the high-level controller resumes control and adds the necessary padding to SIPO to finish the SHAKE256 process.

## Norm Check Architecture

The figure provided illustrates the finite field range for polynomial coefficients. It indicates that each coefficient is an integer ranging from 0 to q-1:

![A circle with numbers and equationsDescription automatically generated](./images/MLDSA/image42.png)

The infinity norm is defined as follows:

For an element w ∈ Z , $∥w∥∞ = |w|$, the absolute value of w. For an element $w ∈ Z_q$,$∥w∥∞ = w mod^ ±  q$ . For an element *w* of *R* or *Rq*, $∥w∥∞ = max0≤i<256 ∥wi∥∞$ . For a length-*m* vector w with entries from *R* or *Rq*, $∥w∥∞ = max0≤i<m ∥w[i]∥∞$ . 

In the context of norm definition within a finite field, when a value for the bound is provided, the norm check determines whether the coefficient falls below the bound or exceeds the q-bound, which is highlighted in red in the following figure. 

![A circle with a red triangle in centerDescription automatically generated](./images/MLDSA/image43.png)

There are three different validity checks with different bounds during signing operations as follows:

1) $$	|(|z|)|_∞  ≥ γ1 -β $$  
2) $$	|(|r0|)|_∞  ≥ γ2 -β $$  
3) $$ 	|⟨⟨ct0⟩⟩|_∞  ≥ γ2 $$

Vector z contains l polynomials  (l=7 for ML-DSA-87) and r0 and ct0 contains k polynomials (k=8 for ML-DSA-87) that needs to be evaluated by norm check operation. 

Due to our memory configuration that stores 4 coefficients per address, we need 4 parallel cores for norm check unit to match the throughput between these modules. To optimize the performance and remove the cost of memory, we use a pipeline architecture for norm check that processes the input values. 

![](./images/MLDSA/image44.png)

In the proposed design, during each cycle, 4 norm check coefficients are computed from stored data. This provides a performance improvement since this block only needs to read from memory and does not perform any writes to memory. Every coefficient is expressed using 24 bits, culminating in a combined total of 96 bits. A norm check is executed on each of these coefficients to produce a invalid output. The invalid outputs for all coefficients across all polynomials must be collectively ORed to yield the ultimate INVALID signal. This INVALID signal is asserted when any coefficient fails to meet the predetermined norm check criteria within the specified bound. 

The proposed design is configurable and accepts different bounds to reduce the required hardware resources. The following table shows the latency requirements for these three norm checks.

| Input polynomials | Number of polynomials | Total coefficients | Latency for ML-DSA-87 |
| :---------------- | :-------------------- | :----------------- | :-------------------- |
| z                 | L                     | L\*256             | 448 (for 4\)          |
| r0                | K                     | K\*256             | 512 (for 4\)          |
| ct0               | k                     | K\*256             | 512 (for 4\)          |

## skDecode Architecture

The given sk to the core for performing a signing operation has been encoded, and skDecode is responsible to reverse the encoding procedure to divide sk to the appropriate portions. The initial segments within sk should be allocated to variables p, K, and tr, corresponding to sizes of 256 bits, 256 bits, and 512 bits, respectively, without necessitating any modifications.

The remaining part of sk stores the packed form of s1, s2, and t0, respectively. For s1 and s2, each coefficient is represented by η bits and needs to be unpacked as follows:

coefficient \= η – data\[η\_size-1:0\]

where η\_size \= bitlen(2\*η).

For t0, each coefficient is represented by d bits and needs to be unpacked as follows:

coefficient \= 2d-1 – data\[d-1:0\]

| sk part | poly size | coeff size | Total size                        | Latency for ML-DSA-87                                                   |
| :------ | :-------- | :--------- | :-------------------------------- | :---------------------------------------------------------------------- |
| s1      | l=7       | η\_size=3  | l\*256\*η\_size=7\*256\*3= 5376   | 224 cycles                                                              |
| s2      | k=8       | η\_size=3  | k\*256\*η\_size \=8\*256\*3= 6144 | 256 cycles                                                              |
| t0      | K=8       | d=13       | k\*256\*d=8\*256\*13= 26624       | 256 cycles (using 8 parallel cores) 512 cycles (using 4 parallel cores) |

The skDecode architecture reads 8 values from the register API, based on the memory pattern that has 4 coefficients for each address. It then maps them to modulo q value using the given equation. Then it stores the mapped value in the memory with two parallel write operations.

The high-level architecture for skDecode is as follows:

![](./images/MLDSA/image45.png)

For s1 and s2 unpacking, the decode architecture is as follows:

![A diagram of a diagramDescription automatically generated](./images/MLDSA/image46.png)

In case a\[2:0\] is greater than ‘h4, the sk is considered out of range. skDecode block triggers an error interrupt to the RV core and the algorithm is aborted.

For t0 unpacking, the decode architecture is shown below:

![](./images/MLDSA/image47.png)

Since key sizes are large, a key memory is used to interface with FW and skDecode module to avoid routing and timing issues. Assuming a memory interface of two 32-bit RW ports, s1s2 unpacking can be done with 8 parallel cores. This requires 24-bits per cycle to be processed which can be accommodated with a single key memory read per cycle (32-bits) and accumulating remaining bits in a sample buffer. Once next read occurs, bits are appended to the previous ones and the values are fed from buffer to the unpack module.

In case of t0 unpacking, since 13-bits are required per core, 4 parallel cores can be used instead of 8 to support the 32-bit memory interface. Two memory reads are done per cycle (64-bits) and 52 bits are processed per cycle (13\*4). Remaining bits are accumulated in the sample buffer and read out.

The s1/s2 buffer can hold up to 32+24 bits of data. To avoid data conflict within s1/s2 buffer, the following memory access pattern is used:

S1, s2 unpack:

Cycle 0 🡪 read 1 addr (buffer \= 32 bits)

Cycle 1 🡪 read 1 addr (buffer \= 32 \+ 8 bits)

Cycle 2 🡪 read 1 addr (buffer \= 32 \+ 16 bits)

Cycle 3 🡪 stall and read buffer contents (24 bits)

T0 unpack:

In case of t0 unpack, the t0 sample buffer can hold up to 64+52 \= 116 bits of data. The buffer generates a full signal that is used to stall key memory reads for a cycle before continuing to write to the buffer.

## sigEncode\_z Architecture

The sigEncode\_z operation converts a signature into a sequence of bytes. This operation has three distinct parts, namely c, z, and h. The first part simply writes the c into the register API as it is. The last part also uses the MakeHint structure to combine the MakeHint outputs into register API. However, the middle part, that is z, requires encoding.

Every coefficient of z is between \[-γ1+1, γ1\], but its value mod q is kept in memory. To encode it, this equation is needed on the non-modular value:

Encoded z \= γ1 – z

The high-level architecture processes each coefficient of z in this way:

![A diagram of a diagramDescription automatically generated](./images/MLDSA/image48.png)

The modular and non-modular value are equal when the z is in the interval \[0, γ1\]. The first branch in this architecture shows this. But for the negative range, we need to remove q from the difference results. In this case, we get γ1 – (z mod q) \= γ1 – (q \+ z) \= γ1 – z – q. So, the second branch adds q to the result to finish the encoding.

Using two parallel read ports, 8 encoding units read 8 coefficients from the memory and write the encoded values to the register API as follows:

![A diagram of a machineDescription automatically generated](./images/MLDSA/image49.png)

## Power2Round Architecture

Power2Round function is used to split each coefficient of vector t to two parts (similar to decompose unit). Power2Round calculates high and low bits r1 and r0 such that:

r \= r1 · 2d \+r0  mod q

where:

$-2^(d-1)<r_0≤2^(d-1)$

**Definition:**

* mod α:  If α is a positive integer and m ∈ Z or m ∈ Zα, then m mod α denotes the unique element m ′∈ Z in the range 0 ≤ m ′ \< α such that m and m ′ are congruent modulo α.    
* mod± α:  If α is a positive integer and m ∈ Z or m ∈ Zα, then m mod± α denotes the unique element m ′∈ Z in the range −α/2 \< m ′ ≤ α/2 such that m and m ′ are congruent modulo α.

The power2round process yields two outputs, t0 and t1. The value of t0 must be processed using skEncode and then placed in the API register. Meanwhile, t1 is to be processed with pkEncode and then fed into the register API. This is depicted in the high-level architecture diagram.

![A diagram of a computer codeDescription automatically generated with medium confidence](./images/MLDSA/image50.png)

The goal is to create a pipeline architecture for skEncode and pkEncode that minimizes memory overhead costs. Therefore, these operations will be executed simultaneously with power2round, and the outcomes will be directly stored into the API.

Power2Round reads 2 addresses of memory containing 8 coefficients.

The expected r1 and r0 for different values of given r is illustrated as follows:

![](./images/MLDSA/image51.png)

![](./images/MLDSA/image52.png)

The diagram illustrates the structure of the power2round mechanism integrated with the skEncode arrangement. However, pkEncode is the process of saving the t1 values into the register API.

![A diagram of a computerDescription automatically generated](./images/MLDSA/image53.png)

## skEncode Architecture

The SkEncode operation requires multiple inputs (skEncode(ρ, K, tr, s1, s2, t0)). But ρ, K, tr, and t0 have been preloaded into the API through different operations. In terms of s1 and s2, SkEncode serves as a conversion tool that maps the values of these coefficients using the following equation:

data\[η\_size-1:0\] \= η – coefficient

For ML-DSA-87 with η=2, there are only 5 possible values for the s1 and s2 coefficients, and the following architecture converts their modular presentation into the packed format:

![A diagram of a computer programDescription automatically generated](./images/MLDSA/image54.png)

## pkDecode Architecture

During the verification process, the provided pk must be decoded. The initial 256 bits of pk include ρ exactly as it is. The bits that follow consist of t1 polynomials. According to ML-DSA-87 protocol, each set of 10 bits represents a single coefficient. Therefore, these 10 bits need to be read, shifted left by 13 bits, and the outcome should be saved into memory.

The architecture is as follows:

![A diagram of a computer codeDescription automatically generated](./images/MLDSA/image55.png)

## sigDecode\_z Architecture

The sigDecode operation reverses the sigEncode. This operation has three distinct parts, namely c, z, and h. The first part simply writes the c from the register API as it is. The last part also uses the HintBitUnpack structure to combine the MakeHint outputs into register API. However, the middle part, that is z, requires decoding.

Every coefficient of z is presented by 20 bits, but its value mod q is required to be stored into memory. To decode it, this equation is needed:

Decoded z \= γ1 – z

However, because the decoded value falls within \[-γ1+1, γ1\], we must convert it to its equivalent modular q value.

The high-level architecture is as follows:

![A diagram of a machineDescription automatically generated](./images/MLDSA/image56.png)

## sigDecode\_h Architecture

The sigDecode function reverses sigEncode and is composed of three separate segments: c, z, and h. The h part uses the HintBitUnpack structure to decode given Hint and store it into memory.

We must reconstruct k polynomials (with k being 8 in the case of ML-DSA-87) using the decoding process provided. The total number of non-zero indices of each polynomial can be found in the range of bytes \[ω: ω+k-1\] (where ω is set to 75 for ML-DAS-87). Therefore, the initial step to reconstruct each hi involves reading the byte at position ω+i for each polynomial (where 0≤i\<k), shown by HINTSUM\_i. 

HINTSUM\_i indicates how many bytes to read from \[ω\-1:0\] byte range for the current polynomial from the register API. To keep the API constant and avoid any complexity in storing hints for the next polynomial, the decode module always reads 4 bytes from the register API and an internal vector, current polynomial map (curr\_poly\_map), is used to indicate which of the 4 bytes belongs to the current polynomial. For example, if the HINTSUM is 3, the curr\_poly\_map is updated to 0-1-1-1 to indicate that bytes \[2:0\] are valid. Byte\[3\] is processed as part of the next polynomial. Once the required bytes are identified, a 256-bit vector is updated with 1s in the positions indicated by these input bytes. After the first cycle, the first 4 bits of the bitmap are ready to be written to the memory. 

To keep the throughput as storing 4 coefficients per cycle into internal memory, hints are processed every cycle and the bitmap is updated every cycle. To store data into memory, each coefficient, which might either be a 0 or a 1, is represented using 24 bits.

Since a non-zero hint can occur in any position of the 256-bit vector, it takes 64 cycles (4 coeffs/cycle) to write all 256 coefficients to memory irrespective of the value of the coefficient. For example, if the last 1 recorded is in index 35, the decode module continues to write the rest of the coefficients (36, 37, etc) to memory.

![A diagram of a computer programDescription automatically generated](./images/MLDSA/image57.png)

Example hint processing:

| Cycle  | Polynomial | Hintsum | Hintsum\_curr | Remaining hintsum | Byte select of reg API | Curr\_poly\_map |
| :----- | :--------- | :------ | :------------ | :---------------- | :--------------------- | :-------------- |
| 0      | 0          | 5       | 5             | 5                 | 3-2-1-0                | 1-1-1-1         |
| 1      | 0          | 5       | 5             | 5-4 \= 1          | 7-6-5-4                | 0-0-0-1         |
| 2-63   | 0          | 5       | 5             | 0                 | \-                     | 0-0-0-0         |
| 64     | 1          | 11      | 11-5 \= 6     | 6                 | 8-7-6-5                | 1-1-1-1         |
| 65     | 1          | 11      | 6             | 6-4 \= 2          | 12-11-10-9             | 0-0-1-1         |
| 66-127 | 1          | 11      | 6             | 0                 | \-                     | 0-0-0-0         |
| 128    | 2          | 25      | 25-11 \= 14   | 14                | 14-13-12-11            | 1-1-1-1         |
| 129    | 2          | 25      | 14            | 14-4 \= 10        | 18-17-16-15            | 1-1-1-1         |
| 130    | 2          | 25      | 14            | 10-4 \= 6         | 22-21-20-19            | 1-1-1-1         |
| 131    | 2          | 25      | 14            | 6-4 \= 2          | 26-25-24-23            | 0-0-1-1         |

In each cycle, the positions indicated by y\[rd\_ptr\] are flipped to 1 in the bitmap. Once a polynomial is finished, the bitmap, read pointer, current polynomial map, etc are all reset to prepare for the next polynomial. In this way, sigdecode\_h takes (64\*8 \= 512\) cycles to finish writing all coefficients to the internal memory (a few additional cycles are required for control state transitions). 

### Hint rules
The hint (h segment of the signature) must follow a specific pattern. Any violation of these rules renders the hint (and signature) invalid. In such cases, the sigDecode_h architecture raises an error, causing the verification process to fail. The structure of h is as follows:

| Byte 0  | Byte 1  | Byte 2  | ... | Byte ω-1  | Byte ω     | Byte ω+1   | ... | Byte ω+k-1   |
|---------|---------|---------|-----|-----------|------------|------------|-----|--------------|
| Hint\_0 | Hint\_1 | Hint\_2 | ... | Hint\_ω-1 | HINTSUM\_0 | HINTSUM\_1 | ... | HINTSUM\_k-1 |


- HINTSUM_0 represents the number of non-zero coefficients in poly_0.

- For subsequent polynomials (poly\_i, where i > 0), the number of non-zero coefficients is determined by HINTSUM\_i - HINTSUM\_(i-1).

The rules for a valid hint are as follows:

1) The HINTSUM\_i values must be in ascending order. Repeated values are allowed, meaning a polynomial may have no non-zero coefficients.
2) The maximum allowable value for HINTSUM_i is ω. Since the values must be in ascending order, if HINTSUM\_i = ω for any i < k-1, then all subsequent HINTSUM values must also be ω.
3) Within each polynomial, non-zero coefficient indices must be unique and arranged in ascending order.
4) If HINTSUM\_(k-1) is less than ω, all hint values from Hint\_(HINTSUM\_(k-1)) to Hint\_(ω-1) must be zero.

## UseHint Architecture

To reconstruct the signer's commitment, it is necessary to update the approximate computed value labeled as w' by utilizing the provided hint. Hence, the value of w’ should be decomposed, and its higher part should be altered if the related hint equals 1 for that coefficient. Subsequently, the higher part requires encoding through the W1Encode operation and must be stored into the Keccak SIPO.

The procedure is similar to the Decompose and W1Encode steps in the signing process, but it differs since there's no need to store the lower segment in memory. Moreover, the UseHint operation occurs between Decompose and W1Encode, adjusting the upper portion of the Decompose output utilizing h. 

The Decompose and W1Encode stages of the signing procedure are depicted below (with the gray components being inactive):

![A diagram of a networkDescription automatically generated](./images/MLDSA/image58.png)

The UseHint operation in the verifying operation is as follows (with the gray components being inactive):

![A diagram of a computerDescription automatically generated](./images/MLDSA/image59.png)

For w0 condition we have:

- if w0=0 or w0 > γ_2:  w1←w1-1 mod 16 
- else:                 w1←w1+1 mod 16 

# High-Level architecture

In our proposed architecture, we define specific instructions for various submodules, including SHAKE256, SHAKE128, NTT, INTT, etc. Each instruction is associated with an opcode and operands. By customizing these instructions, we can tailor the engine's behavior to different security levels.

To execute the required instructions, a high-level controller acts as a sequencer, orchestrating a precise sequence of operations. Within the architecture, several memory blocks are accessible to submodules. However, it's the sequencer's responsibility to provide the necessary memory addresses for each operation. Additionally, the sequencer handles instruction fetching, decoding, operand retrieval, and overall data flow management.

The high-level architecture of Adams Bridge controller is illustrated as follows:

![A diagram of a diagramDescription automatically generated](./images/MLDSA/image3.png)

## Sequencer

High-Level controller works as a sequencer to perform a specific sequence of operations. There are several blocks of memory in the architecture that can be accessed by sub-modules. However, the sequencer would be responsible for passing the required addresses for each operation. 

As an example, an NTT operation needs to take three base addresses as follows:

NTT(initialvalue\_base\_address, intermediatevalue\_base\_address, result\_base\_address)

So, for performing a=NTT(b), the sequencer needs to be:

NTT(a\_base\_address, temp\_base\_address, b\_base\_address)

The following table lists different operations used in the high-level controller.

**Keccak and samplers Opcodes:**

| Instruction             | Description                                                                      |
| :---------------------- | :------------------------------------------------------------------------------- |
| RST\_Keccak             | Reset the Keccak SIPO buffer                                                     |
| EN\_Keccak              | Enable the Keccak                                                                |
| LDKeccak\_MEM src, len  | Load Keccak SIPO buffer at memory address src in len \-width                     |
| LDKeccak\_REG src, len  | Load Keccak SIPO buffer at register ID src in len \-width                        |
| RDKeccak\_MEM dest, len | Read Keccak PISO buffer and store it at memory address dest in len \-width       |
| RDKeccak\_REG dest, len | Read Keccak PISO buffer and store it at register ID dest in len \-width          |
| REJBOUND\_SMPL dest     | Start Keccak and RejBounded sampler and store the results at memory address dest |
| REJ\_SMPL               | Start Keccak and rejection sampler (results is used by PWM)                      |
| SMPL\_INBALL            | Start Keccak and SampleInBall (results is stored in SampleInBall memory)         |
| EXP\_MASK dest          | Start Keccak and ExpandMask sampler and store the results at memory address dest |

**NTT/INTT/PWO Opcodes:**

| Instruction                | Description                                                                                                                                       |
| :------------------------- | :------------------------------------------------------------------------------------------------------------------------------------------------ |
| NTT src, temp, dest        | Perform NTT on data at memory address src and store the results at address dest                                                                   |
| INTT src, temp, dest       | Perform INTT on data at memory address src and store the results at address dest                                                                  |
| PWM src0, src1, dest       | Perform PWM on data at memory address src0 and src1 and store the results at address dest (dest \= src0\*src1)                                    |
| PWM\_SMPL src, dest        | Perform PWM on data from sampler and at memory address src and store the results at address dest (dest \= smpl\*src)                              |
| PWM\_ACCU src0, src1, dest | Perform PWM in accumulation mode on data at memory address src0 and src1 and store the results at address dest (dest \= src0\*src1+dest)          |
| PWM\_ACCU\_SMPL src, dest  | Perform PWM in accumulation mode on data from sampler and at memory address src and store the results at address dest (dest \= smpl\*src \+ dest) |
| PWA src0, src1, dest       | Perform PWA on data at memory address src0 and src1 and store the results at address dest (dest \= src0+src1)                                     |
| PWS src0, src1, dest       | Perform PWS on data at memory src0 and src1 and store the results at address dest (dest \= src0-src1)                                             |

**Other Opcodes:**

| Instruction                   | Description                                                                                                                                                     |
| :---------------------------- | :-------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| MAKEHINT src, dest            | Perform MakeHint on data at memory address src and store the results at register API address dest                                                               |
| USEHINT src0, src1            | Perform Decompose on w data at memory address src0 considering the hint data at memory address src1, and perform W1Encode on w1 and store them into Keccak SIPO |
| NORM\_CHK src, mode           | Perform NormCheck on data at memory address src with mode configuration                                                                                         |
| SIG\_ENCODE src0, src1, dest  | Perform sigEncode on data at memory address src0 and src1 and store the results at register API address dest                                                    |
| DECOMP\_SIGN src, dest        | Perform Decompose on w data at memory address src and store w0 at memory address dest, and perform W1Encode on w1 and store them into Keccak SIPO               |
| UPDATE\_κ                     | The value of κ will be updated as κ+l                                                                                                                           |
| POWER2ROUND src, dest0, dest1 | Perform Power2Round on t data at memory address src and store t0 at register API address dest0 and t1 at register API address dest1                             |
| SIG\_DECODE\_Z src, dest      | Perform sigDecode\_z on data at register API address src and store the results at memory address dest                                                           |
| SIG\_DECODE\_H src, dest      | Perform sigDecode\_h on data at register API address src and store the results at memory address dest                                                           |

## Keygen Operation:

The algorithm for keygen is presented below. We will explain the specifics of each operation in the following subsections.

![A screenshot of a computer programDescription automatically generated](./images/MLDSA/image60.png)

### (p,p',K)= H(ξ||K||L ,1024)

Keygen starts with running Keccak operation on seed to derive three different values. Seed is a value stored in register API, and we need to perform SHAKE256 with 256-bit inputs to generate 1024 bits output.

| Operation             | opcode       | operand | operand  | operand |
| :-------------------- | :----------- | :------ | :------- | :------ |
| (p,p',K)=Keccak(seed) | Keccak\_SIPO | seed    | 32 bytes |         |
|                       | Keccak\_SIPO | K       | 1 byte   |         |
|                       | Keccak\_SIPO | L       | 1 byte   |         |
|                       | Keccak\_PISO | p       | 32 bytes |         |
|                       | Keccak\_PISO | p'      | 64 bytes |         |
|                       | Keccak\_PISO | K       | 32 bytes |         |

Firstly, we need to fill Keccak input buffer with seed and then run the Keccak core. After that, the Keccak output stored in PISO is used to set the p, p’, and K values.

### (s1,s2)←ExpandS(ρ′)

We use the previous step's p' as the input for the Keccak and run the rejbounded sampler. For each polynomial, we need to feed the Keccak input buffer with p' and a constant value of length 16 bits. To do this, we first feed the 512-bit p' into SIPO, and then we add a 16 bits value (which acts as a counter from 0 to 14\) to the end of the fed p' and then padding starts from there. 

Rejbounded opcode enables both Keccak and sampler and shows the destination of output into the memory.

Then we run the rejbounded sampler 15 times with the shake256 mode. We can mask the latency of SIPO, the Keccak\_SIPO can be invoked when rejbounded is handling the previous data. However, the Keccak will not be enabled until rejbounded is done.

| Operation  | opcode       | operand | operand    | operand |
| :--------- | :----------- | :------ | :--------- | :------ |
| s1=expandS | Keccak\_SIPO | p'      | 0 (2bytes) |         |
|            | rejbounded   | s1\_0   |            |         |
|            | Keccak\_SIPO | p'      | 1          |         |
|            | rejbounded   | s1\_1   |            |         |
|            | …            |         |            |         |
|            | Keccak\_SIPO | p'      | 6          |         |
|            | rejbounded   | s1\_6   |            |         |
| s2=expandS | Keccak\_SIPO | p'      | 7          |         |
|            | rejbounded   | s2\_0   |            |         |
|            | …            |         |            |         |
|            | Keccak\_SIPO | p'      | 14         |         |
|            | rejbounded   | s2\_7   |            |         |

### NTT(s1)

We need to call NTT for s1 by passing three addresses. Temp address can be the same for all NTT calls while init and destination are different.

| Operation | opcode | operand | operand | operand    |
| :-------- | :----- | :------ | :------ | :--------- |
| NTT(s1)   | NTT    | s1\_0   | temp    | s1\_0\_ntt |
|           | NTT    | s1\_1   | temp    | s1\_1\_ntt |
|           | …      |         |         |            |
|           | NTT    | s1\_6   | temp    | s1\_6\_ntt |

### Aˆ ←ExpandA(ρ) AND Aˆ ◦NTT(s1)

We perform rejection sampling and PWM simultaneously. This step takes p from the first step and appends two bytes of Keccak SIPO to the end of the given p and then starts padding from there. We run the rejection sampler 56 times with shake128 mode, where k \* l=56.

Each polynomial requires p and the necessary constants to fill SIPO. Then Rejection\_sample opcode activates both Keccak and sampler. The output of rejection sampler goes straight to PWM unit. Then, the pwm opcode turns on pwm core, which can check the input from rejection sampler for a valid input. 

There are two different opcodes for PWM: regular PWM and PWM\_ACCU that indicates different modes for PWM units.

We can mask the latency of SIPO, the Keccak\_SIPO can be invoked when PWM/Rejection\_sampler is handling the previous data. However, the Keccak will not be enabled until PWM is done.

| Operation              | opcode             | operand  | operand    | operand    |
| :--------------------- | :----------------- | :------- | :--------- | :--------- |
| As1\_0=PWM(A, NTT(s1)) | Keccak\_SIPO       | p        | 0 (1 byte) | 0 (1 byte) |
|                        | Rejection\_sampler |          |            |            |
|                        | pwm                | DONTCARE | s1\_0\_ntt | As0        |
|                        | Keccak\_SIPO       | p        | 0          | 1          |
|                        | Rejection\_sampler |          |            |            |
|                        | pwm\_accu          | DONTCARE | s1\_1\_ntt | As0        |
|                        | Keccak\_SIPO       | p        | 0          | 2          |
|                        | Rejection\_sampler |          |            |            |
|                        | pwm\_accu          | DONTCARE | s1\_2\_ntt | As0        |
|                        | …                  |          |            |            |
|                        | Keccak\_SIPO       | p        | 0          | 6          |
|                        | Rejection\_sampler |          |            |            |
|                        | pwm\_accu          | DONTCARE | s1\_6\_ntt | As0        |
| As1\_1=PWM(A, NTT(s1)) | Keccak\_SIPO       | p        | 1          | 0          |
|                        | Rejection\_sampler |          |            |            |
|                        | pwm                | DONTCARE | s1\_0\_ntt | As1        |
|                        | Keccak\_SIPO       | p        | 1          | 1          |
|                        | Rejection\_sampler |          |            |            |
|                        | pwm\_accu          | DONTCARE | s1\_1\_ntt | As1        |
|                        | …                  |          |            |            |
|                        | Keccak\_SIPO       | p        | 1          | 6          |
|                        | Rejection\_sampler |          |            |            |
|                        | pwm\_accu          | DONTCARE | s1\_6\_ntt | As1        |
| As1\_7=PWM(A, NTT(s1)) | …                  |          |            |            |
|                        | Keccak\_SIPO       | p        | 7          | 6          |
|                        | Rejection\_sampler |          |            |            |
|                        | pwm\_accu          | DONTCARE | s1\_6\_ntt | As7        |

### NTT−1(Aˆ ◦NTT(s1))

We need to call INTT for As1 by passing three addresses. Temp address can be the same for all INTT calls while init and destination are different.

| Operation | opcode | operand | operand | operand   |
| :-------- | :----- | :------ | :------ | :-------- |
| INTT(As1) | INTT   | As0     | temp    | As0\_intt |
|           | INTT   | As1     | temp    | As1\_intt |
|           | …      |         |         |           |
|           | INTT   | As7     | temp    | As7\_intt |

### t ←NTT−1(Aˆ ◦NTT(s1))+s2

We need to call point-wise addition for As1 results and s2 by passing three addresses. 

| Operation      | opcode | operand   | operand | operand |
| :------------- | :----- | :-------- | :------ | :------ |
| t=INTT(As1)+s2 | PWA    | As0\_intt | s2\_0   | t0      |
|                | PWA    | As1\_intt | s2\_1   | t1      |
|                | …      |           |         |         |
|                | PWA    | As7\_intt | s2\_7   | t7      |

### (t1,t0)←Power2Round(t,*d*) AND *pk* ←pkEncode(ρ,t1) AND *sk* ←skEncode(t0)

We need to call power2round for t results from the previous step, and the results are stored in two different addresses to API for sk and pk. 

| Operation                  | Opcode      | operand | operand | operand |
| :------------------------- | :---------- | :------ | :------ | :------ |
| (t1,t0)←Power2Round(t,*d*) | POWER2ROUND | t       | t0 (sk) | t1 (pk) |

NOTE: The value of ρ needs to be also stored into register API for pk.

### *tr* ←H(BytesToBits(*pk*),512)

The value of pk from register API needs to be read and stored into Keccak SIPO to perform SHAKE256. Due to long size of pk, 20 rounds of Keccak is required to executed to generate 512-bit tr.

| Operation     | opcode       | operand | operand    | operand |
| :------------ | :----------- | :------ | :--------- | :------ |
| tr=Keccak(pk) | Keccak\_SIPO | pk      | 2592 bytes |         |
|               | Keccak\_PISO | tr      | 64 bytes   |         |

### *sk* ←skEncode(ρ,*K*,*tr*,s1,s2,t0)

The value of ρ, *K* needs to be stored into register API, while *tr* and *t0* are already stored by previous steps. 

We need to call skEncode for s1 and s2 coefficients and the results are stored into API for sk. 

| Operation          | opcode   | operand | operand | operand |
| :----------------- | :------- | :------ | :------ | :------ |
| *sk* ←skEncode(s1) | skEncode | s1      | sk      |         |
| *sk* ←skEncode(s2) | skEncode | S2      | sk      |         |

## Signing

Signing operation is the most challenging operation for ML-DSA. From a high-level perspective, the required operation for performing a signing operation can be shown as follows:

![](./images/MLDSA/image61.png)

The are some initial processes to decode private key. The loop between challenge generation and validity check should be continued until validity check passed the results and then, the signature will be generated and published. 

In our optimized design, the next challenge is generated in advance, so that it can be used if the validity check of the current round fails. Therefore, we use two sequencers to support parallel operations.

The algorithm for signing is presented below. We will explain the specifics of each operation in the following subsections.

![](./images/MLDSA/image62.png)

The following table shows the operations for each sequencer:

| Sequencer 1          |                               |
| -------------------- | :---------------------------- |
| Challenge Generation | μ ←H(*tr* \|\|*M*,512)        |
|                      | ρ′←H(*K*\|\|*rnd*\|\|μ,512)   |
|                      | y ←ExpandMask(ρ′ ,κ)          |
|                      | w ←NTT−1(Aˆ ◦NTT(y))          |
|                      | (w1,w0) ←Decompose(w)         |
|                      | *c*˜←H(μ \|\|w1Encode(w1),2λ) |
|                      | *c* ←SampleInBall(*c*˜)       |
|                      | *κ ←κ \+ℓ*                    |



| Sequencer 2          |                                                 |
| :------------------- | :---------------------------------------------- |
| Initial steps        | (ρ,*K*,*tr*,s1,s2,t0)←skDecode(*sk*)            |
|                      | sˆ1 ←NTT(s1)                                    |
|                      | sˆ2 ←NTT(s2)                                    |
|                      | ˆt0 ←NTT(t0)                                    |
| Validity Checks      | *c*ˆ ←NTT(*c*)                                  |
|                      | \⟨\⟨*c*s1\⟩\⟩←NTT−1(*c*ˆ◦ sˆ1)              |
|                      | ⟨⟨*c*s2⟩⟩←NTT−1(*c*ˆ◦ sˆ2)                  |
|                      | z ←y \+⟨⟨*c*s1⟩⟩                            |
|                      | r0 ←(w0 −⟨⟨*c*s2⟩⟩)                         |
|                      | ⟨⟨*c*t0⟩⟩←NTT−1(*c*ˆ◦ tˆ0)                  |
|                      | h ←MakeHint(w1, w0−⟨⟨*c*s2⟩⟩+⟨⟨*c*t0⟩⟩) |
|                      | \|\|z\|\|∞ ≥ γ1 −β                              |
|                      | \|\|r0 \|\|∞ ≥ γ2 −β                            |
|                      | \|\|⟨⟨*c*t0⟩⟩\|\|∞ ≥ γ2                     |
| Signature Generation | σ ←sigEncode(*c*˜,z mod±*q*,h)                  |

### (ρ,*K*,*tr*,s1,s2,t0)←skDecode(*sk*)

We need to call skDecode for s1, s2, and t0 by passing the required addresses. 

| Operation    | opcode   | operand | operand | operand |
| :----------- | :------- | :------ | :------ | :------ |
| skDecode(s1) | skDecode | s1      | s1      |         |
| skDecode(s2) | skDecode | s2      | s2      |         |
| skDecode(t0) | skDecode | t0      | t0      |         |

### sˆ1 ←NTT(s1)

We need to call NTT for s1 by passing three addresses. Temp address can be the same for all NTT calls while init and destination are different.

| Operation | opcode | operand | operand | operand    |
| :-------- | :----- | :------ | :------ | :--------- |
| NTT(s1)   | NTT    | s1\_0   | temp    | s1\_0\_ntt |
|           | NTT    | s1\_1   | temp    | s1\_1\_ntt |
|           | …      |         |         |            |
|           | NTT    | s1\_6   | temp    | s1\_6\_ntt |

### sˆ2 ←NTT(s2)

We need to call NTT for t0 by passing three addresses. Temp address can be the same for all NTT calls while init and destination are different.

| Operation | opcode | operand | operand | operand    |
| :-------- | :----- | :------ | :------ | :--------- |
| NTT(s2)   | NTT    | t0\_0   | temp    | t0\_0\_ntt |
|           | NTT    | t0\_1   | temp    | t0\_1\_ntt |
|           | …      |         |         |            |
|           | NTT    | t0\_7   | temp    | t0\_7\_ntt |

### ˆt0 ←NTT(t0)

We need to call NTT for s2 by passing three addresses. Temp address can be the same for all NTT calls while init and destination are different.

| Operation | opcode | operand | operand | operand    |
| :-------- | :----- | :------ | :------ | :--------- |
| NTT(s2)   | NTT    | s2\_0   | temp    | s2\_0\_ntt |
|           | NTT    | s2\_1   | temp    | s2\_1\_ntt |
|           | …      |         |         |            |
|           | NTT    | s2\_7   | temp    | s2\_7\_ntt |

### *c*ˆ ←NTT(*c*)

This is the part where two sequencers sync up. Sequencer 1 will pause until the second sequencer finishes the SampleInBall operation and the ready flag from SampleInBall tells the first sequencer to go on. 

We need to call NTT for c by passing three addresses. Temp address can be the same for all NTT calls while init and destination are different.

| Operation | opcode | operand | operand | operand |
| :-------- | :----- | :------ | :------ | :------ |
| NTT(c)    | NTT    | c       | temp    | c\_ntt  |

### ⟨⟨*c*s1⟩⟩←NTT−1(*c*ˆ◦ sˆ1)

We need firstly to call PWM to perform point-wise multiplication between c and s1.

| Operation      | opcode | operand | operand    | operand     |
| :------------- | :----- | :------ | :--------- | :---------- |
| cs1=PWM(c, s1) | PWM    | c\_ntt  | s1\_0\_ntt | cs1\_0\_ntt |
|                | PWM    | c\_ntt  | s1\_1\_ntt | cs1\_1\_ntt |
|                | …      |         |            |             |
|                | PWM    | c\_ntt  | s1\_6\_ntt | cs1\_6\_ntt |

Then, we need to call INTT for cs1 by passing three addresses. Temp address can be the same for all INTT calls while init and destination are different.

| Operation | opcode | operand     | operand | operand |
| :-------- | :----- | :---------- | :------ | :------ |
| INTT(cs1) | INTT   | cs1\_0\_ntt | temp    | cs1\_0  |
|           | INTT   | cs1\_1\_ntt | temp    | cs1\_1  |
|           | …      |             |         |         |
|           | INTT   | cs1\_6\_ntt | temp    | cs1\_6  |

### ⟨⟨*c*s2⟩⟩←NTT−1(*c*ˆ◦ sˆ2)

We need first to call PWM to perform point-wise multiplication between c and s2.

| Operation      | opcode | operand | operand    | operand     |
| :------------- | :----- | :------ | :--------- | :---------- |
| cs2=PWM(c, s2) | PWM    | c\_ntt  | s2\_0\_ntt | cs2\_0\_ntt |
|                | PWM    | c\_ntt  | s2\_1\_ntt | cs2\_1\_ntt |
|                | …      |         |            |             |
|                | PWM    | c\_ntt  | s2\_7\_ntt | cs2\_7\_ntt |

Then, we need to call INTT for cs2 by passing three addresses. Temp address can be the same for all INTT calls while init and destination are different.

| Operation | opcode | operand     | operand | operand |
| :-------- | :----- | :---------- | :------ | :------ |
| INTT(cs2) | INTT   | cs2\_0\_ntt | temp    | cs2\_0  |
|           | INTT   | cs2\_1\_ntt | temp    | cs2\_1  |
|           | …      |             |         |         |
|           | INTT   | cs2\_7\_ntt | temp    | cs2\_7  |

### z ←y \+⟨⟨*c*s1⟩⟩

We need to call PWA to perform point-wise addition between cs1 and y.

| Operation     | opcode | operand | operand | operand |
| :------------ | :----- | :------ | :------ | :------ |
| z=PWA(y, cs1) | PWA    | y\_0    | cs1\_0  | z\_0    |
|               | PWA    | y\_1    | cs1\_1  | z\_1    |
|               | …      |         |         |         |
|               | PWA    | y\_6    | cs1\_6  | z\_6    |

### r0 ←(w0 −⟨⟨*c*s2⟩⟩)

We need to call PWS to perform point-wise subtraction between w0 and cs2.

| Operation       | opcode | operand | operand | operand |
| :-------------- | :----- | :------ | :------ | :------ |
| r0=PWS(w0, cs2) | PWS    | w0\_0   | cs2\_0  | r0\_0   |
|                 | PWS    | w0\_1   | cs2\_1  | r0\_1   |
|                 | …      |         |         |         |
|                 | PWS    | w0\_7   | cs2\_7  | r0\_7   |

### ⟨⟨*c*t0⟩⟩←NTT−1(*c*ˆ◦ tˆ0)

We need first to call PWM to perform point-wise multiplication between c and t0.

| Operation      | opcode | operand | operand    | operand     |
| :------------- | :----- | :------ | :--------- | :---------- |
| ct0=PWM(c, t0) | PWM    | c\_ntt  | t0\_0\_ntt | ct0\_0\_ntt |
|                | PWM    | c\_ntt  | t0\_1\_ntt | ct0\_1\_ntt |
|                | …      |         |            |             |
|                | PWM    | c\_ntt  | t0\_7\_ntt | ct0\_7\_ntt |

Then, we need to call INTT for ct0 by passing three addresses. Temp address can be the same for all INTT calls while init and destination are different.

| Operation | opcode | operand     | operand | operand |
| :-------- | :----- | :---------- | :------ | :------ |
| INTT(ct0) | INTT   | ct0\_0\_ntt | temp    | ct0\_0  |
|           | INTT   | ct0\_1\_ntt | temp    | ct0\_1  |
|           | …      |             |         |         |
|           | INTT   | ct0\_7\_ntt | temp    | ct0\_7  |

### h ←MakeHint(w1,r0+⟨⟨*c*t0⟩⟩)

We need to call PWA to perform point-wise addition between r0 and ct0.

| Operation            | opcode | operand    | operand | operand |
| :------------------- | :----- | :--------- | :------ | :------ |
| hint\_r=PWA(r0, ct0) | PWA    | hint\_r\_0 | r0\_0   | ct0\_0  |
|                      | PWA    | hint\_r\_1 | r0\_1   | ct0\_1  |
|                      | …      |            |         |         |
|                      | PWA    | hint\_r\_7 | r0\_7   | ct0\_7  |

Then, we need to call MakeHint for hint\_r. It will process the entire hint\_r polynomials, i.e., from hint\_r\_0 to hint\_r\_7.

| Operation            | opcode   | operand    | operand | operand |
| :------------------- | :------- | :--------- | :------ | :------ |
| hint\_r=PWA(r0, ct0) | MAKEHINT | hint\_r\_0 | h       |         |

### ||z||∞ ≥ γ1 −β

We need to call Norm\_Check to perform validity check on z. The output will be stored as an individual flag in the high-level architecture.

| Operation          | opcode  | operand | operand | operand |
| :----------------- | :------ | :------ | :------ | :------ |
| Valid=NormCheck(z) | NormChk | z       | mode    |         |

### ||r0||∞ ≥ γ2 −β

We need to call Norm\_Check to perform validity check on r0. The output will be stored as an individual flag in the high-level architecture.

| Operation           | opcode  | operand | operand | operand |
| :------------------ | :------ | :------ | :------ | :------ |
| Valid=NormCheck(r0) | NormChk | r       | mode    |         |

### ||⟨⟨*c*t0⟩⟩||∞ ≥ γ2

We need to call Norm\_Check to perform validity check on ct0. The output will be stored as an individual flag in the high-level architecture.

| Operation            | opcode  | operand | operand | operand |
| :------------------- | :------ | :------ | :------ | :------ |
| Valid=NormCheck(ct0) | NormChk | ct0     | mode    |         |

### σ ←sigEncode(*c*˜,z mod±*q*,h)

This step writes the final signature into the register API. Before that, the high-level design will check all four flags coming from:

1) MakeHint  
2) NormChk on z  
3) NormChk on r0  
4) NormChk on ct0

If all checks show the successful signature, then the sigEncode unit will be called. The value of h is already stored by MakeHint unit into the register API. Hence, only two remaining parts will be passed to this unit.

| Operation        | opcode    | operand | operand | operand |
| :--------------- | :-------- | :------ | :------ | :------ |
| σ=sigEncode(c,z) | sigEncode | c       | z       | σ       |

### μ ←H(*tr*||*M*,512)

The other sequencer starts with running Keccak operation on tr and the given message. tr and the message are stored in register API as inputs, and we need to perform SHAKE256 with to generate 512 bits output.  

| Operation           | opcode       | operand | operand  | operand |
| :------------------ | :----------- | :------ | :------- | :------ |
| μ\=Keccak(tr\|\| M) | Keccak\_SIPO | tr      | 64 bytes |         |
|                     | Keccak\_SIPO | 0       | 2 bytes  |         |
|                     | Keccak\_SIPO | Message | 64 bytes |         |
|                     | Keccak\_PISO | μ       | 64 bytes |         |


### ρ′←H(*K*||*rnd*||μ,512)

We need to run Keccak operation on K, rnd, and μ values. K and rnd are stored in register API as inputs, and μ is stored in an internal register. we need to perform SHAKE256 with to generate 512 bits output.

| Operation                     | opcode       | operand   | operand       | operand |
| :---------------------------- | :----------- | :-------- | :------------ | :------ |
| ρ′\=Keccak(K \|\| rnd \|\| μ) | Keccak\_SIPO | K         | 4 (x64 words) |         |
|                               | Keccak\_SIPO | sign\_rnd | 4 (x64 words) |         |
|                               | Keccak\_SIPO | μ         | 8 (x64 words) |         |
|                               | Keccak\_PISO | ρ′        | 8 (x64 words) |         |

Firstly, we need to fill Keccak input buffer with K and then concatenate it with sign\_rnd and μ. Then we run the Keccak core, and the Keccak output stored in PISO is used to set the ρ′ value into a special register.

### y ←ExpandMask(ρ’ ,κ)

We use the previous step's p' as the input for the Keccak and run the ExpandMask sampler. For each polynomial, we need to feed the Keccak input buffer with p' and a register value of length 16 bits. To do this, we first feed the 512-bit p' into SIPO, and then we add a 16 bits value (which acts as a counter from 0 to 6\) to the end of the fed p' and then padding starts from there. 

ExpandMask opcode enables both Keccak and sampler and shows the destination of output into the memory.

Then we run the ExpandMask sampler 7 times with the shake256 mode. We can mask the latency of SIPO, the Keccak\_SIPO can be invoked when ExpandMask is handling the previous data. However, the Keccak will not be enabled until ExpandMask is done.

| Operation           | opcode    | operand | operand  | operand |
| :------------------ | :-------- | :------ | :------- | :------ |
| y=ExpandMask(ρ’ ,κ) | LDKeccak  | p'      | 64 bytes |         |
|                     | LDKeccak  | κ       | 2 bytes  |         |
|                     | Exp\_Mask | y\_0    |          |         |
|                     | LDKeccak  | p'      | 1 bytes  |         |
|                     | LDKeccak  | κ+1     | 2 bytes  |         |
|                     | Exp\_Mask | y\_1    |          |         |
|                     | …         |         |          |         |
|                     | LDKeccak  | p'      | 64 bytes |         |
|                     | LDKeccak  | κ \+6   | 2 bytes  |         |
|                     | Exp\_Mask | y\_6    |          |         |

### NTT(y)

We need to call NTT for s1 by passing three addresses. Temp address can be the same for all NTT calls while init and destination are different.

| Operation | opcode | operand | operand | operand   |
| :-------- | :----- | :------ | :------ | :-------- |
| NTT(y)    | NTT    | y\_0    | temp    | y\_0\_ntt |
|           | NTT    | y\_1    | temp    | y\_1\_ntt |
|           | …      |         |         |           |
|           | NTT    | y\_6    | temp    | y\_6\_ntt |

### Aˆ ←ExpandA(ρ) AND Aˆ ◦NTT(y)

We perform rejection sampling and PWM simultaneously. This step takes p from and appends two bytes of Keccak SIPO to the end of the given p and then starts padding from there. We run the rejection sampler 56 times with shake128 mode, where k \* l=56.

Each polynomial requires p and the necessary constants to fill SIPO. Then Rejection\_sample opcode activates both Keccak and sampler. The output of rejection sampler goes straight to PWM unit. Then, the pwm opcode turns on pwm core, which can check the input from rejection sampler for a valid input. 

There are two different opcodes for PWM: regular PWM and PWM\_ACCU that indicates different modes for PWM units.

We can mask the latency of SIPO, the Keccak\_SIPO can be invoked when PWM/Rejection\_sampler is handling the previous data. However, the Keccak will not be enabled until PWM is done.

| Operation          | opcode             | operand  | operand   | operand |
| :----------------- | :----------------- | :------- | :-------- | :------ |
| Ay0=PWM(A, NTT(y)) | LDKeccak           | p        | 32 bytes  |         |
|                    | LDKeccak           | 0        | 1 byte    |         |
|                    | LDKeccak           | 0        | 1 byte    |         |
|                    | Rejection\_sampler |          |           |         |
|                    | pwm                | DONTCARE | y\_0\_ntt | Ay0     |
|                    | LDKeccak           | p        | 32 bytes  |         |
|                    | LDKeccak           | 0        | 1 byte    |         |
|                    | LDKeccak           | 1        | 1 byte    |         |
|                    | Rejection\_sampler |          |           |         |
|                    | pwm\_accu          | DONTCARE | y\_1\_ntt | Ay0     |
|                    | LDKeccak           | p        | 32 bytes  |         |
|                    | LDKeccak           | 0        | 1 byte    |         |
|                    | LDKeccak           | 2        | 1 byte    |         |
|                    | Rejection\_sampler |          |           |         |
|                    | pwm\_accu          | DONTCARE | y\_2\_ntt | Ay0     |
|                    | …                  |          |           |         |
|                    | LDKeccak           | p        | 32 bytes  |         |
|                    | LDKeccak           | 0        | 1 byte    |         |
|                    | LDKeccak           | 6        | 1 byte    |         |
|                    | Rejection\_sampler |          |           |         |
|                    | pwm\_accu          | DONTCARE | y\_6\_ntt | Ay0     |
| Ay1=PWM(A, NTT(y)) | LDKeccak           | p        | 32 bytes  | 0       |
|                    | LDKeccak           | 1        | 1 byte    |         |
|                    | LDKeccak           | 0        | 1 byte    |         |
|                    | Rejection\_sampler |          |           |         |
|                    | pwm                | DONTCARE | y\_0\_ntt | Ay1     |
|                    | LDKeccak           | p        | 32 bytes  |         |
|                    | LDKeccak           | 1        | 1 byte    |         |
|                    | LDKeccak           | 1        | 1 byte    |         |
|                    | Rejection\_sampler |          |           |         |
|                    | pwm\_accu          | DONTCARE | y\_1\_ntt | Ay1     |
|                    | …                  |          |           |         |
|                    | LDKeccak           | p        | 32 bytes  |         |
|                    | LDKeccak           | 1        | 1 byte    |         |
|                    | LDKeccak           | 6        | 1 byte    |         |
|                    | Rejection\_sampler |          |           |         |
|                    | pwm\_accu          | DONTCARE | y\_6\_ntt | Ay1     |
| Ay7=PWM(A, NTT(y)) | …                  |          |           |         |
|                    | LDKeccak           | p        | 32 bytes  |         |
|                    | LDKeccak           | 7        | 1 byte    |         |
|                    | LDKeccak           | 6        | 1 byte    |         |
|                    | Rejection\_sampler |          |           |         |
|                    | pwm\_accu          | DONTCARE | y\_6\_ntt | Ay7     |

### w ←NTT−1(Aˆ ◦NTT(y))

We need to call INTT for Ay by passing three addresses. Temp address can be the same for all INTT calls while init and destination are different.

| Operation | opcode | operand | operand | operand |
| :-------- | :----- | :------ | :------ | :------ |
| INTT(Ay)  | INTT   | Ay0     | temp    | w\_0    |
|           | INTT   | Ay1     | temp    | w\_1    |
|           | …      |         |         |         |
|           | INTT   | Ay7     | temp    | w\_7    |

### (w1,w0) ←Decompose(w) AND *c*˜←H(μ||w1Encode(w1),2λ)

The decompose unit takes w from memory and splits it into two parts. It saves w0 in memory and sends w1 to the Keccak SIPO for SampleInBall. However, SIPO requires the μ prefix before receiving the w1 values. Therefore, the high-level controller should provide μ before using decompose. After completing the decompose operation, the high-level controller needs to add the necessary padding for H(μ||w1Encode(w1),2λ). Then, by activating the SampleInBall, the Keccak will start and the data in the SIPO will be processed.

| Operation                 | opcode      | operand          | operand  | operand |
| :------------------------ | :---------- | :--------------- | :------- | :------ |
| H(μ \|\| w1Encode(w1),2λ) | LDKeccak    | μ                | 64 bytes |         |
| (w1,w0) ←Decompose(w)     | Decomp\_Enc | w                | w0       |         |
| H(μ                       |             | w1Encode(w1),2λ) | LDKeccak | padding |

### *c* ←SampleInBall(*c*˜)

We take the SIPO value from the last step as the Keccak input and run SampleInBall. The output stays in the SampleInBall memory.

| Operation                | opcode       | operand | operand | operand |
| :----------------------- | :----------- | :------ | :------ | :------ |
| *c* ←SampleInBall(*c*˜1) | SMPL\_INBALL |         |         |         |

### κ ←κ \+ℓ

High-level controller increases the value of κ by l.

| Operation | opcode    | operand | operand | operand |
| :-------- | :-------- | :------ | :------ | :------ |
| κ ←κ \+ℓ  | Update\_k |         |         |         |

## Verifying

The algorithm for verifying is presented below. We will explain the specifics of each operation in the following subsections.

![A screenshot of a computer programDescription automatically generated](./images/MLDSA/image63.png)

### (ρ,t1)←pkDecode(*pk*)

We need to call pkDecode to decode the given pk for t1 values.

| Operation         | opcode   | operand | operand | operand |
| :---------------- | :------- | :------ | :------ | :------ |
| *t1←pkDecode(pk)* | pkDecode | *pk*    | t1      |         |

### (*c*˜,z,h)←sigDecode(σ) 

We need to call sigDecode to decode the given signature for z and h values.

| Operation          | opcode       | operand | operand | operand |
| :----------------- | :----------- | :------ | :------ | :------ |
| (z,h)←sigDecode(σ) | sigDecode\_z | *σ\_z*  | z       |         |
|                    | sigDecode\_h | *σ\_h*  | h       |         |

### ||z||∞ ≥ γ1 −β

We need to call Norm\_Check to perform validity check on the given z. The output will be stored as an individual flag in the high-level architecture.

| Operation          | opcode  | operand | operand | operand |
| :----------------- | :------ | :------ | :------ | :------ |
| Valid=NormCheck(z) | NormChk | z       | mode    |         |

### \[\[number of 1’s in h is ≤ ω\]\]

We need to call HintSum to perform validity check on the given h. The output will be stored as an individual flag in the high-level architecture.

| Operation        | opcode  | operand | operand | operand |
| :--------------- | :------ | :------ | :------ | :------ |
| Valid=HintSum(h) | HINTSUM | h       |         |         |

### z ←NTT(z)

We need to call NTT for z by passing three addresses. Temp address can be the same for all NTT calls while init and destination are different.

| Operation | opcode | operand | operand | operand   |
| :-------- | :----- | :------ | :------ | :-------- |
| NTT(z)    | NTT    | z\_0    | temp    | z\_0\_ntt |
|           | NTT    | z\_1    | temp    | z\_1\_ntt |
|           | …      |         |         |           |
|           | NTT    | z\_6    | temp    | z\_6\_ntt |

### Aˆ ←ExpandA(ρ) AND Aˆ ◦NTT(z)

We perform rejection sampling and PWM simultaneously. This step takes p from the register API and appends two bytes of Keccak SIPO to the end of the given p and then starts padding from there. We run the rejection sampler 56 times with shake128 mode, where k \* l=56.

Each polynomial requires p and the necessary constants to fill SIPO. Then Rejection\_sample opcode activates both Keccak and sampler. The output of rejection sampler goes straight to PWM unit. Then, the pwm opcode turns on pwm core, which can check the input from rejection sampler for a valid input. 

There are two different opcodes for PWM: regular PWM and PWM\_ACCU that indicates different modes for PWM units.

We can mask the latency of SIPO, the Keccak\_SIPO can be invoked when PWM/Rejection\_sampler is handling the previous data. However, the Keccak will not be enabled until PWM is done.

| Operation            | opcode             | operand  | operand    | operand    |
| :------------------- | :----------------- | :------- | :--------- | :--------- |
| Az\_0=PWM(A, NTT(z)) | Keccak\_SIPO       | p        | 0 (1 byte) | 0 (1 byte) |
|                      | Rejection\_sampler |          |            |            |
|                      | pwm                | DONTCARE | z\_0\_ntt  | Az0        |
|                      | Keccak\_SIPO       | p        | 0          | 1          |
|                      | Rejection\_sampler |          |            |            |
|                      | pwm\_accu          | DONTCARE | z\_1\_ntt  | Az0        |
|                      | Keccak\_SIPO       | p        | 0          | 2          |
|                      | Rejection\_sampler |          |            |            |
|                      | pwm\_accu          | DONTCARE | z\_2\_ntt  | Az0        |
|                      | …                  |          |            |            |
|                      | Keccak\_SIPO       | p        | 0          | 6          |
|                      | Rejection\_sampler |          |            |            |
|                      | pwm\_accu          | DONTCARE | z\_6\_ntt  | Az0        |
| Az\_1=PWM(A, NTT(z)) | Keccak\_SIPO       | p        | 1          | 0          |
|                      | Rejection\_sampler |          |            |            |
|                      | pwm                | DONTCARE | z\_0\_ntt  | Az1        |
|                      | Keccak\_SIPO       | p        | 1          | 1          |
|                      | Rejection\_sampler |          |            |            |
|                      | pwm\_accu          | DONTCARE | z\_1\_ntt  | Az1        |
|                      | …                  |          |            |            |
|                      | Keccak\_SIPO       | p        | 1          | 6          |
|                      | Rejection\_sampler |          |            |            |
|                      | pwm\_accu          | DONTCARE | z\_6\_ntt  | Az1        |
| Az\_7=PWM(A, NTT(z)) | …                  |          |            |            |
|                      | Keccak\_SIPO       | p        | 7          | 6          |
|                      | Rejection\_sampler |          |            |            |
|                      | pwm\_accu          | DONTCARE | z\_6\_ntt  | Az7        |

### tr ←H(pk,512)

The sequencer runs Keccak operation on pk. pk is stored in register API as input, and we need to perform SHAKE256 with to generate 512 bits output.

| Operation     | opcode       | operand | operand    | operand |
| :------------ | :----------- | :------ | :--------- | :------ |
| tr=Keccak(pk) | Keccak\_SIPO | pk      | 2592 bytes |         |
|               | Keccak\_PISO | tr      | 64 bytes   |         |

### μ ←H(*tr*||*M*,512)

The sequencer starts with running Keccak operation on tr and the given message. tr is stored in an internal register from the previous step, and the message is stored in register API as input, and we need to perform SHAKE256 with to generate 512 bits output.

| Operation            | opcode       | operand | operand  | operand |
| :------------------- | :----------- | :------ | :------- | :------ |
| μ\=Keccak(tr \|\| M) | Keccak\_SIPO | tr      | 64 bytes |         |
|                      | Keccak\_SIPO | 0       | 2 bytes  |         |
|                      | Keccak\_SIPO | Message | 64 bytes |         |
|                      | Keccak\_PISO | μ       | 64 bytes |         |

### *c* ←SampleInBall(*c*˜)

We take the c\~ values from register API as the Keccak input and run SampleInBall. The output stays in the SampleInBall memory.

| Operation               | opcode       | operand | operand  | operand |
| :---------------------- | :----------- | :------ | :------- | :------ |
|                         | Keccak\_SIPO | c\~     | 64 bytes |         |
| *c* ←SampleInBall(*c*˜) | SMPL\_INBALL |         |          |         |

### *c*ˆ ←NTT(*c*)

We need to call NTT for c by passing three addresses. Temp address can be the same for all NTT calls while init and destination are different.

| Operation | opcode | operand | operand | operand |
| :-------- | :----- | :------ | :------ | :------ |
| NTT(c)    | NTT    | c       | temp    | c\_ntt  |

### *c*ˆ ←NTT(*c*)

We need to call NTT for c by passing three addresses. Temp address can be the same for all NTT calls while init and destination are different.

| Operation | opcode | operand | operand | operand |
| :-------- | :----- | :------ | :------ | :------ |
| NTT(c)    | NTT    | c       | temp    | c\_ntt  |

### t1 ←NTT(t1)

We need to call NTT for t1 by passing three addresses. Temp address can be the same for all NTT calls while init and destination are different.

| Operation | opcode | operand | operand | operand    |
| :-------- | :----- | :------ | :------ | :--------- |
| NTT(t1)   | NTT    | t1\_0   | temp    | t1\_0\_ntt |
|           | NTT    | t1\_1   | temp    | t1\_1\_ntt |
|           | …      |         |         |            |
|           | NTT    | t1\_7   | temp    | t1\_7\_ntt |

### NTT(*c*) ◦NTT(t1)

We need to call point-wise multiplication between c and all t1 polynomials in NTT domain. 

| Operation                  | opcode | operand | operand    | operand |
| :------------------------- | :----- | :------ | :--------- | :------ |
| ct1=PWM(NTT(*c*) ◦NTT(t1)) | PWM    | c\_ntt  | t1\_0\_ntt | ct1\_0  |
|                            | PWM    | c\_ntt  | t1\_1\_ntt | ct1\_1  |
|                            | …      |         |            |         |
| .                          | PWM    | c\_ntt  | t1\_7\_ntt | ct1\_7  |

### A ˆ ◦NTT(z*)* −NTT(*c*) ◦NTT(t1)

We need to call point-wise subtraction between Az and ct1 polynomials in NTT domain. 

| Operation                               | opcode | operand | operand | operand    |
| :-------------------------------------- | :----- | :------ | :------ | :--------- |
| Az-ct1=A ˆ ◦NTT(z*)* −NTT(*c*) ◦NTT(t1) | PWS    | Az\_0   | ct1\_0  | Az\_ct1\_0 |
|                                         | PWS    | Az\_1   | ct1\_1  | Az\_ct1\_1 |
|                                         | …      |         |         |            |
| .                                       | PWS    | Az\_7   | ct1\_7  | Az\_ct1\_7 |

### w′ ←NTT-1(A ˆ ◦NTT(z*)* −NTT(*c*) ◦NTT(t1))

We need to call INTT for Az\_ct1 by passing three addresses. Temp address can be the same for all INTT calls while init and destination are different.

| Operation                                   | opcode | operand    | operand | operand |
| :------------------------------------------ | :----- | :--------- | :------ | :------ |
| w′ ←NTT-1(A ˆ ◦NTT(z*)* −NTT(*c*) ◦NTT(t1)) | INTT   | Az\_ct1\_0 | temp    | w’\_0   |
|                                             | INTT   | Az\_ct1\_1 | temp    | w’\_1   |
|                                             | …      |            |         |         |
|                                             | INTT   | Az\_ct1\_7 | temp    | w’\_7   |

### w ′ ←UseHint(h,w ′) AND *c*˜←H(μ||w1Encode(w1),2λ)

In the UseHint phase, the decompose unit retrieves w from memory and divides it into two components. Next, w1 is refreshed through useHint, encoded, and forwarded to the Keccak SIPO. Nonetheless, the μ prefix must precede w1 before SIPO can accept it. Therefore, the high-level controller should provide μ before using decompose. After completing the UseHint operation, the high-level controller needs to add the necessary padding for H(μ||w1Encode(w1),2λ). Then, the Keccak will start and the data in the SIPO will be stored at register API as verification result.

| Operation                  | opcode     | operand             | operand  | operand |
| :------------------------- | :--------- | :------------------ | :------- | :------ |
| H(μ \|\| w1Encode(w1),2λ)  | LDKeccak   | μ                   | 64 bytes |         |
| w ′ ←UseHint(h,w ′)        | USEHINT    | w                   | H        |         |
| H(μ  \|\| w1Encode(w1),2λ) | LDKeccak   | padding             |          |         |
|                            | EN\_Keccak |                     |          |         |
|                            | RDKeccak   | Verification Result |          |         |

## MLDSA Memory Layout (Unmasked, MASKING_EN=0)

> When `MASKING_EN = 1`, each `inst0_bank0` / `inst0_bank1` / `inst1` / `inst2` instance below has a same-dimension mirror instance with the `_masked` suffix that holds `share1` of the same coefficient set; the regular instances hold `share0`. The offset tables apply to both. See [`abr_mem_top.sv`](../src/abr_top/rtl/abr_mem_top.sv) for the gated instantiation.

### Memory Instances
| Instance | Type | Depth | Width | Size |
|----------|------|-------|-------|------|
| inst0 | Banked (2 banks) | 800/bank (1600 total) | 96-bit | 18.75 KB |
| inst1 | Single | 64 | 96-bit | 0.75 KB |
| inst2 | Single | 1536 | 96-bit | 18 KB |
| SIB | Single | - | - | SampleInBall |

Address scheme: top 3 bits select instance (0=inst0, 1=inst1, 2=inst2, 4=SIB).
inst0 bit[0] selects bank. All memories are 1R1W.

---

### KeyGen Memory Layout

#### inst0 (KeyGen)
| Offset | Entries | Name | Notes |
|--------|---------|------|-------|
|    0- 447 | 448 | S1_0..S1_6 | ExpandS output, 7x64 |
|  448- 959 | 512 | S2_0..S2_7 | ExpandS output, 8x64 |
|  960-1471 | 512 | T0..T7 | A*s1+s2 result, 8x64 |
| 1536-1599 |  64 | TEMP0 | NTT scratch |

#### inst1 (KeyGen)
| Offset | Entries | Name | Notes |
|--------|---------|------|-------|
|    0-  63 |  64 | AS0 / AS0_INTT | A*NTT(s1) accumulator, reused per row |

#### inst2 (KeyGen)
| Offset | Entries | Name | Notes |
|--------|---------|------|-------|
|   64- 511 | 448 | S1_0_NTT..S1_6_NTT | NTT(s1) for ExpandA, 7x64 |
| 1472-1535 |  64 | TEMP2 | INTT scratch |

#### KeyGen Data Flow
```
1. ExpandS -> S1[0..6], S2[0..7]                      (inst0)
2. NTT(S1_i) -> S1_i_NTT                              (inst0 -> inst2, temp: inst0/TEMP0)
3. For each row i=0..7:
   a. ExpandA x S1_NTT -> AS0                          (inst2 read, inst1 write)
   b. INTT(AS0) -> AS0_INTT                            (inst1 in-place, temp: inst2/TEMP2)
   c. AS0_INTT + S2_i -> T_i                           (inst1 read + inst0 read -> inst0 write)
4. Power2Round(T) -> t1,t0                             (inst0 read)
5. skEncode(S1, S2, T0)                                (inst0 read)
```

---

### Signing Memory Layout

#### inst0 (Signing)
| Offset | Entries | Name | Notes |
|--------|---------|------|-------|
|    0- 447 | 448 | S1_0..S1_6 | NTT(s1) from skDecode, 7x64 |
|  448- 959 | 512 | S2_0..S2_7 | NTT(s2) from skDecode, 8x64 |
|  960-1471 | 512 | T0..T7 | NTT(t) from skDecode, 8x64 |
| 1472-1535 |  64 | CS1/Z/CS2/R0/AY0/CS_NTT/CT_NTT | Shared scratch (sequential reuse) |
| 1536-1599 |  64 | TEMP0 | NTT scratch |

#### inst1 (Signing)
| Offset | Entries | Name | Notes |
|--------|---------|------|-------|
|    0-  63 |  64 | C_NTT | NTT(c) from SampleInBall |

#### inst2 (Signing)
| Offset | Entries | Name | Notes |
|--------|---------|------|-------|
|    0- 447 | 448 | Y_0..Y_6 | ExpandMask output, 7x64 |
|  448- 959 | 512 | Y_NTT / CT_0..CT_7 / HINT_R_0..HINT_R_7 | NTT(Y) then reused for c*t and hints, 8x64 |
|  960-1471 | 512 | W0_0..W0_7 | INTT(A*Y) decompose input, 8x64 |
| 1472-1535 |  64 | TEMP2 | INTT scratch |

#### Signing Data Flow
```
1. skDecode -> NTT(S1), NTT(S2), NTT(T)               (inst0)
2. ExpandMask -> Y[0..6]                               (inst2)
3. NTT(Y_i) -> Y_i_NTT                                (inst2 in-place, temp: inst2/TEMP2)
4. For each row i=0..7:
   a. ExpandA x Y_NTT -> AY0                           (inst2 read -> inst0/1472 write)
   b. INTT(AY0) -> W0_i                                (inst0 read -> inst2 write, temp: inst2/TEMP2)
5. Decompose(W0) -> w1, w0                             (inst2 read/write)
6. NTT(c) -> C_NTT                                     (SIB -> inst1)
7. For each i=0..6:
   a. C_NTT x S1_i -> CS_NTT                           (inst1 x inst0 -> inst0/1472)
   b. INTT(CS_NTT) -> CS1                              (inst0 in-place, temp: inst2/TEMP2)
   c. Y_i + CS1 -> Z                                   (inst2 + inst0 -> inst0/1472)
   d. NormCheck(Z), SigEncode(Z)
8. For each i=0..7:
   a. C_NTT x T_i -> CT_NTT                            (inst1 x inst0 -> inst0/1472)
   b. INTT(CT_NTT) -> CT_i                             (inst0 -> inst2, temp: inst2/TEMP2)
9. For each i=0..7:
   a. C_NTT x S2_i -> CS_NTT                           (inst1 x inst0 -> inst0/1472)
   b. INTT(CS_NTT) -> CS2                              (inst0 in-place, temp: inst2/TEMP2)
   c. W0_i - CS2 -> R0                                 (inst2 - inst0 -> inst0/1472)
   d. R0 + CT_i -> HINT_R_i                            (inst0 + inst2 -> inst2)
10. MakeHint(HINT_R)                                    (inst2 read)
```

---

### Verify Memory Layout

#### inst0 (Verify)
| Offset | Entries | Name | Notes |
|--------|---------|------|-------|
|    0- 447 | 448 | Z_0..Z_6 / Z_NTT_0..Z_NTT_6 | sigDecode_z output, NTT in-place, 7x64 |
|  448- 959 | 512 | HINT_R (verify) | sigDecode_h output, aliases S2 region, 8x64 |
|  960-1471 | 512 | T0..T7 | pkDecode output, NTT in-place, 8x64 |
| 1472-1535 |  64 | CT_v | C_NTT x T_i scratch |
| 1536-1599 |  64 | TEMP0 | NTT scratch |

#### inst1 (Verify)
| Offset | Entries | Name | Notes |
|--------|---------|------|-------|
|    0-  63 |  64 | C_NTT | NTT(c) from SampleInBall |

#### inst2 (Verify)
| Offset | Entries | Name | Notes |
|--------|---------|------|-------|
|  448- 959 | 512 | AZ0 | A*z accumulator, aliases HINT_R/CT signing slots, 8x64 |
|  960-1471 | 512 | W0_0..W0_7 | A*z-c*t result, 8x64 |

#### Verify Data Flow
```
1. pkDecode -> T0..T7                                  (inst0)
2. sigDecode_z -> Z_0..Z_6                             (inst0, aliases S1 slots)
3. NormCheck(Z)
4. NTT(T_i) in-place                                   (inst0, temp: inst0/TEMP0)
5. NTT(Z_i) -> Z_NTT_i in-place                       (inst0, temp: inst0/TEMP0)
6. NTT(c) -> C_NTT                                     (SIB -> inst1)
7. For each row i=0..7:
   a. ExpandA x Z_NTT -> AZ0                           (inst0 read -> inst2/448 write)
   b. C_NTT x T_i -> CT_v                              (inst1 x inst0 -> inst0/1472)
   c. CT_v - AZ0 -> AZ0                                (inst0 - inst2 -> inst2 in-place)
   d. INTT(AZ0) -> W0_i                                (inst2 -> inst2, temp: inst0/TEMP0)
8. sigDecode_h -> HINT_R                                (inst0/448, aliases S2)
9. UseHint(W0, HINT_R) -> w1                           (inst2 read W0, inst0 read HINT_R)
```

References:

[1] The White House, "National Security Memorandum on Promoting United States Leadership in Quantum Computing While Mitigating Risks to Vulnerable Cryptographic Systems," 2022. [Online]. Available: [White House](https://www.whitehouse.gov/briefing-room/statements-releases/2022/05/04/national-security-memorandum-on-promoting-united-states-leadership-in-quantum-computing-while-mitigating-risks-to-vulnerable-cryptographic-systems/).

[2] NIST, "PQC Standardization Process: Announcing Four Candidates to be Standardized, Plus Fourth Round Candidates," [Online]. Available: [NIST PQC](https://csrc.nist.gov/news/2022/pqc-candidates-to-be-standardized-and-round-4). [Accessed 2022].

[3] NIST, "FIPS 204 Module-Lattice-Based Digital Signature Standard," August 13, 2024.

