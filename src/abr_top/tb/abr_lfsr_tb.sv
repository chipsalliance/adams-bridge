// SPDX-License-Identifier: Apache-2.0
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
// http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

module abr_lfsr_tb;
  timeunit 1ns;
  timeprecision 1ps;
  import abr_ctrl_pkg::*;

  bit clk = 0;
  bit rst_b = 0;
  bit seed_en = 0;
  bit lfsr_en = 0;
  logic [63:0] seed;
  logic [63:0] state;
  logic [ABR_PROG_ADDR_W-1:0] addr;
  abr_seq_instr_t instr;
  int state_checks = 0;
  int rom_checks = 0;
  int samples = 0;
  string fault = "";

  // Keccak mask PRNG, configured as in abr_top.
  localparam abr_prim_trivium_pkg::trivium_lfsr_seed_t PrngRstSeed =
    288'h1445b92e_2933abbf_759eff26_cfc0b7ef_dbcbd6a3_2f50e811_740396f6_e1b56309_691bc865;
  localparam int PrngWords = 64;
  // Trivium specification KAT, set 1 vector 0: key 80000000000000000000
  // (K73 = 1), IV 0. Bit n is keystream bit n (stream[0..63] = 38EB86FF...).
  localparam logic [511:0] TriviumKatZ = {
    256'hf980fc5474efe87bb9626acccc20ff98807fcfce928f6ce0eb21096115f5fbd2,
    256'h649af249c24120550175c86414657bbb0d5420443af18daf9c7a0d73ff86eb38};
  bit prng_seed_en = 0;
  logic [KECCAK_PRNG_STATE_W-1:0] prng_seed;
  logic [KECCAK_PRNG_OUT_W-1:0] prng_key;
  logic prng_err;
  int prng_checks = 0;
  int prng_samples = 0;
  int kat_checks = 0;
  string prng_fault = "";
  bit keyiv_seed_en = 0;
  bit keyiv_seed_ack = 1;
  logic keyiv_seed_req, keyiv_seed_done, keyiv_err;
  logic [63:0] keyiv_key;
  int keyiv_checks = 0;

  always #5 clk = !clk;

  abr_prim_lfsr #(
    .LfsrType("FIB_XNOR"),
    .LfsrDw(ABR_LFSR_W),
    .StateOutDw(ABR_LFSR_W)
  ) dut (
    .clk_i(clk), .rst_b(rst_b),
    .seed_en_i(seed_en), .seed_i(seed),
    .lfsr_en_i(lfsr_en), .entropy_i(8'b0), .state_o(state)
  );

  abr_prim_trivium #(
    .OutputWidth(KECCAK_PRNG_OUT_W),
    .StrictLockupProtection(1),
    .SeedType(abr_prim_trivium_pkg::SeedTypeStateFull),
    .RndCnstTriviumLfsrSeed(PrngRstSeed)
  ) prng (
    .clk_i(clk), .rst_b(rst_b),
    .en_i(1'b1), .allow_lockup_i(1'b0),
    .seed_en_i(prng_seed_en), .seed_done_o(), .seed_req_o(), .seed_ack_i(1'b1),
    .seed_key_i('0), .seed_iv_i('0), .seed_state_full_i(prng_seed),
    .seed_state_partial_i('0), .key_o(prng_key), .err_o(prng_err)
  );

  abr_prim_trivium #(
    .SeedType(abr_prim_trivium_pkg::SeedTypeKeyIv)
  ) keyiv_prng (
    .clk_i(clk), .rst_b(rst_b),
    .en_i(1'b0), .allow_lockup_i(1'b0),
    .seed_en_i(keyiv_seed_en), .seed_done_o(keyiv_seed_done),
    .seed_req_o(keyiv_seed_req), .seed_ack_i(keyiv_seed_ack),
    .seed_key_i(80'b1 << 72), .seed_iv_i('0), .seed_state_full_i('0),
    .seed_state_partial_i('0), .key_o(keyiv_key), .err_o(keyiv_err)
  );

  abr_seq seq (.clk(clk), .en_i(1'b1), .addr_i(addr), .data_o(instr));

  // Independent 64-bit recurrence: taps 64, 63, 61, 60, not the DUT's LUT/helper.
  function automatic logic [63:0] next_state(input logic [63:0] current);
    if (&current) return 64'h1;
    return {current[62:0], ~(current[63] ^ current[62] ^ current[60] ^ current[59])};
  endfunction

  task automatic check_state(input logic [63:0] expected);
    logic [63:0] observed;
    observed = state;
    samples++;
    // These controls corrupt one channel at the checker boundary, not its verdict.
    if (samples == 8) begin
      case (fault)
        "actual": observed[0] = ~observed[0];
        "expected": expected[0] = ~expected[0];
        "unknown": observed[0] = 1'bx;
        default: ;
      endcase
    end
    if (!(fault == "missing" && samples == 8)) begin
      if ($isunknown(observed) || observed !== expected)
        $fatal(1, "LFSR mismatch sample %0d: expected %h observed %h", samples, expected, observed);
      state_checks++;
    end
  endtask

  // Independent bit-serial Trivium reference written from the specification
  // (state s1..s288), not from the DUT's package functions. The DUT holds
  // s(i+1) in state bit i.
  function automatic logic [288:1] trivium_step(input logic [288:1] s, output logic z);
    logic t1, t2, t3;
    t1 = s[66] ^ s[93];
    t2 = s[162] ^ s[177];
    t3 = s[243] ^ s[288];
    z = t1 ^ t2 ^ t3;
    t1 = t1 ^ (s[91] & s[92]) ^ s[171];
    t2 = t2 ^ (s[175] & s[176]) ^ s[264];
    t3 = t3 ^ (s[286] & s[287]) ^ s[69];
    return {s[287:178], t2, s[176:94], t1, s[92:1], t3};
  endfunction

  function automatic logic [KECCAK_PRNG_OUT_W-1:0] trivium_word(inout logic [288:1] s);
    logic [KECCAK_PRNG_OUT_W-1:0] word;
    logic z;
    for (int i = 0; i < KECCAK_PRNG_OUT_W; i++) begin
      s = trivium_step(s, z);
      word[i] = z;
    end
    return word;
  endfunction

  task automatic check_trivium_kat();
    logic [288:1] s = '0;
    logic [511:0] z;
    logic zb;
    s[73] = 1'b1;
    s[288:286] = 3'b111;
    repeat (1152) s = trivium_step(s, zb);
    for (int n = 0; n < 512; n++) begin
      s = trivium_step(s, zb);
      z[n] = zb;
    end
    if (prng_fault == "kat") z[0] = ~z[0];
    if (z !== TriviumKatZ) $fatal(1, "Trivium reference fails the specification KAT");
    kat_checks++;
  endtask

  task automatic check_key_iv(input int ack_delay);
    @(negedge clk);
    keyiv_seed_en = 1;
    keyiv_seed_ack = (ack_delay == 0);
    #1;
    if ({keyiv_seed_req, keyiv_seed_done, keyiv_err} !== 3'b100)
      $fatal(1, "Key/IV seed request not asserted");
    keyiv_checks++;
    @(posedge clk);
    @(negedge clk);
    keyiv_seed_en = 0;
    if (ack_delay != 0) begin
      repeat (ack_delay) begin
        #1;
        if ({keyiv_seed_req, keyiv_seed_done, keyiv_err} !== 3'b100)
          $fatal(1, "Key/IV seed request not retained until acknowledgement");
        keyiv_checks++;
        @(posedge clk);
        @(negedge clk);
      end
      keyiv_seed_ack = 1;
      @(posedge clk);
      @(negedge clk);
    end
    // At the default 64-bit width, 18 updates perform the required 1152 initialization steps.
    for (int update = 0; update < 18; update++) begin
      #1;
      if ({keyiv_seed_req, keyiv_seed_done, keyiv_err} !== {1'b0, (update == 17), 1'b0})
        $fatal(1, "Key/IV initialization handshake mismatch at update %0d", update);
      keyiv_checks++;
      @(posedge clk);
      @(negedge clk);
    end
    repeat (2) begin
      #1;
      if ({keyiv_seed_req, keyiv_seed_done, keyiv_err} !== 3'b000 ||
          keyiv_key !== TriviumKatZ[63:0])
        $fatal(1, "Key/IV initialization did not finish with the specification KAT");
      keyiv_checks++;
      @(posedge clk);
      @(negedge clk);
    end
  endtask

  task automatic check_prng(input logic [KECCAK_PRNG_OUT_W-1:0] expected, input logic expected_err);
    logic [KECCAK_PRNG_OUT_W-1:0] observed;
    observed = prng_key;
    prng_samples++;
    // These controls corrupt one channel at the checker boundary, not its verdict.
    if (prng_samples == 8) begin
      case (prng_fault)
        "actual": observed[0] = ~observed[0];
        "expected": expected[0] = ~expected[0];
        "unknown": observed[0] = 1'bx;
        default: ;
      endcase
    end
    if (!(prng_fault == "missing" && prng_samples == 8)) begin
      if ($isunknown({observed, prng_err}) || observed !== expected || prng_err !== expected_err)
        $fatal(1, "Keccak PRNG mismatch sample %0d: expected %h/%b observed %h/%b",
               prng_samples, expected, expected_err, observed, prng_err);
      prng_checks++;
    end
  endtask

  task automatic check_prologue(input logic [ABR_PROG_ADDR_W-1:0] start_addr);
    abr_seq_instr_t expected;
    for (int step = 0; step < 5; step++) begin
      expected = '{opcode:ABR_UOP_LFSR, imm:'0, length:'0,
                   operand1:ABR_NOP, operand2:ABR_NOP, operand3:ABR_NOP};
      if (step < 4) begin
        if (step % 2 == 0) begin
          expected.opcode = ABR_UOP_LD_SHAKE256;
          expected.length = 64;
          expected.operand1 = ABR_ENTROPY_ID;
        end else begin
          expected.opcode = ABR_UOP_SHAKE256;
          expected.length = 8;
          expected.operand1 = ABR_CNT_ID;
          case (step)
            1: expected.operand3 = ABR_DEST_ENTROPY_REG_ID;
            3: expected.operand3 = ABR_DEST_LFSR_SEED_REG_ID;
            default: $fatal(1, "Invalid prologue step");
          endcase
        end
      end
      @(negedge clk);
      addr = start_addr + ABR_PROG_ADDR_W'(step);
      @(posedge clk);
      #1;
      if (instr !== expected)
        $fatal(1, "Prologue mismatch at address %0d: expected %h observed %h", addr, expected, instr);
      rom_checks++;
    end
  endtask

  initial begin : run
    logic [63:0] expected;
    logic [63:0] seeds [5] = '{64'h0, 64'h1, 64'hffff_ffff_ffff_ffff,
                              64'h3468_d1a3_468d_1a34, 64'h8000_0000_0000_0000};
    logic [KECCAK_PRNG_STATE_W-1:0] prng_seeds [5] = '{
      288'h235f8b53_95f77fa5_8c56177e_c29090e2_7256e99e_75b2b835_08a763aa_386e9d83_540453f3,
      288'h1, {1'b1, 287'b0}, '1, '0};
    logic [288:1] prng_ref;
    logic [KECCAK_PRNG_OUT_W-1:0] prng_expected;
    logic prng_lockup;
    if ($value$plusargs("LFSR_FAULT=%s", fault) &&
        !(fault inside {"actual", "expected", "missing", "unknown"}))
      $fatal(1, "Unsupported LFSR_FAULT=%s", fault);
    if ($value$plusargs("PRNG_FAULT=%s", prng_fault) &&
        !(prng_fault inside {"actual", "expected", "missing", "unknown", "kat"}))
      $fatal(1, "Unsupported PRNG_FAULT=%s", prng_fault);
    if (ABR_LFSR_W != 64 || NTT_LFSR_W != 64 ||
        NTT_NUM_LFSR != 4 || NTT_RAND_W < 102 ||
        KECCAK_PRNG_NUM != 3 || KECCAK_PRNG_STATE_W != 288 ||
        KECCAK_PRNG_OUT_W != 289 || KECCAK_RAND_W < 800 + 1 + 64 ||
        SHAKE256_RATE_W != 1088 || ENTROPY_LSB != 0 || ENTROPY_W != 512 ||
        NTT_SEED_LSB != 512 || NTT_SEED_W != 256 ||
        NTT_SEED_LSB + NTT_SEED_W > SHAKE256_RATE_W ||
        KECCAK_SEED_LSB != 0 || KECCAK_SEED_W != 864 ||
        KECCAK_SEED_LSB + KECCAK_SEED_W > SHAKE256_RATE_W ||
        $bits(abr_lfsr_seed_t) != 1120)
      $fatal(1, "Invalid 64-bit bank or rate-only seed layout");
    check_trivium_kat();
    repeat (2) @(negedge clk);
    if (state !== 64'h1) $fatal(1, "Invalid reset state");
    rst_b = 1;

    // The Keccak PRNG free-runs from its reset state, then every full-state
    // seed load (en_i stays high) restarts the keystream. An all-zero seed
    // locks up for one cycle, is flagged, and restores the reset state.
    prng_ref = PrngRstSeed;
    repeat (4) begin
      prng_expected = trivium_word(prng_ref);
      check_prng(prng_expected, 1'b0);
      @(posedge clk);
      #1;
    end
    foreach (prng_seeds[i]) begin
      @(negedge clk);
      prng_seed = prng_seeds[i];
      prng_seed_en = 1;
      @(posedge clk);
      #1;
      prng_ref = prng_seeds[i];
      repeat (PrngWords) begin
        prng_lockup = (prng_ref == '0);
        prng_expected = trivium_word(prng_ref);
        check_prng(prng_expected, prng_lockup);
        if (prng_lockup) prng_ref = PrngRstSeed;
        @(negedge clk);
        prng_seed_en = 0;
        @(posedge clk);
        #1;
      end
    end

    check_key_iv(0);
    check_key_iv(3);

    check_prologue(MLDSA_KG_S);
    check_prologue(MLDSA_SIGN_S);
    check_prologue(MLDSA_SIGN_LFSR_S);
    check_prologue(MLKEM_KG_S);
    check_prologue(MLKEM_DECAPS_S);
    check_prologue(MLKEM_ENCAPS_S);

    foreach (seeds[i]) begin
      @(negedge clk);
      seed = seeds[i];
      seed_en = 1;
      lfsr_en = 0; // Seed load must take priority even with stepping disabled.
      @(posedge clk);
      #1;
      expected = seeds[i];
      check_state(expected);
      @(negedge clk);
      seed_en = 0;
      @(posedge clk);
      #1;
      check_state(expected);
      @(negedge clk);
      lfsr_en = 1;
      repeat (256) begin
        @(posedge clk);
        #1;
        expected = next_state(expected);
        check_state(expected);
      end
    end
    if (state_checks != 1290 || rom_checks != 30 || prng_checks != 324 || kat_checks != 1 ||
        keyiv_checks != 45)
      $fatal(1, "Incomplete checks: state=%0d/1290 ROM=%0d/30 PRNG=%0d/324 KAT=%0d/1 KEYIV=%0d/45",
             state_checks, rom_checks, prng_checks, kat_checks, keyiv_checks);
    $display("LFSR64 completed: state_checks=%0d rom_checks=%0d prng_checks=%0d kat_checks=%0d keyiv_checks=%0d",
             state_checks, rom_checks, prng_checks, kat_checks, keyiv_checks);
    $display("* TESTCASE PASSED");
    $finish;
  end

  initial begin
    #100000;
    $fatal(1, "LFSR64 test timeout");
  end
endmodule
