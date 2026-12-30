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

module abr_sampler_top
  import abr_sampler_pkg::*;
  import abr_sha3_pkg::*;
  import abr_params_pkg::*;
  import abr_prim_alert_pkg::*;
  #(
    parameter SRAM_LATENCY = 1,
    parameter int ABR_NUM_NTT = 1,
    // Masking of the SHA3/Keccak core. Threaded from the top-level
    // SHA3_MASKING_EN parameter (no longer a package parameter).
    parameter bit Sha3EnMasking = 1,
    localparam int Sha3Share = (Sha3EnMasking) ? 2 : 1,
    localparam int KR_S1_W = 512
  )
  (
  input logic clk,
  input logic rst_b,
  input logic zeroize,

  //input
  input abr_sampler_mode_e sampler_mode_i,
  //eta=4 select for ML-DSA-65 rejection bounded sampling. Public.
  input logic              mldsa_eta4_i,
  input logic              gamma1_17_i,
  //Active ML-KEM parameter set uses eta1 = 3 (ML-KEM-512 only). Public.
  input logic              eta3_i,
  //Number of non-zero challenge coefficients (FIPS 204 tau). Public.
  input logic [7:0]        mldsa_tau_i,

  input logic                    sha3_start_i,
  input logic                    sha3_masked_i,

  input logic                    msg_start_i,
  input logic                    msg_valid_i,
  output logic                   msg_rdy_o,
  input logic [MsgStrbW-1:0]     msg_strobe_i,
  input logic [MsgWidth-1:0]     msg_data_i[Sha3Share],

  input logic                    sampler_start_i,

  input logic [ABR_MEM_ADDR_WIDTH-1:0] dest_base_addr_i,

  //NTT read from sib_mem
  input mem_if_t                                      sib_mem_rd_req_i,
  output logic [COEFF_PER_CLK-1:0][MLDSA_Q_WIDTH-1:0] sib_mem_rd_data_o,

  //output
  output logic                     sampler_busy_o,

  output logic                                        sampler_ntt_dv_o,
  output logic [COEFF_PER_CLK-1:0][MLDSA_Q_WIDTH-1:0] sampler_ntt_data_o,

  output logic                                        sampler_mem_dv_o,
  output logic [ABR_MEM_DATA_WIDTH-1:0]               sampler_mem_data_o [ABR_NUM_NTT],
  output logic [ABR_MEM_ADDR_WIDTH-1:0]               sampler_mem_addr_o,

  // Splitter control
  input  logic                                        split_en_i,
  input  logic [ABR_MEM_DATA_WIDTH-1:0]               rand_i,

  // Masked CBD bank randomness (fresh every cycle; used only when the bank
  // is active, see cbd_masked_q)
  input  logic [CBD_MASK_RAND_W-1:0]                  cbd_rand_i,

  // Masked mu (ML-KEM Decompress_1 of m') on masked CBD lane 0 in message
  // mode (abr_mlkem_masked_mu with EXT_B2A). mu_mode_i is public and held for
  // the whole mu pass; mu_valid_i / mu_b_s0_i / mu_b_s1_i are one row of
  // Boolean-shared message bits (zero outside mu_valid_i). The arithmetic
  // shares (weight (q+1)/2) leave 2 cycles later on mu_s0_o / mu_s1_o.
  // Only used when the masked CBD bank exists (MaskedCbd); zero otherwise.
  input  logic                                        mu_mode_i,
  input  logic                                        mu_valid_i,
  input  logic [CBD_SAMPLE_W-1:0]                     mu_b_s0_i,
  input  logic [CBD_SAMPLE_W-1:0]                     mu_b_s1_i,
  output logic [CBD_SAMPLE_W*MLKEM_Q_WIDTH-1:0]       mu_s0_o,
  output logic [CBD_SAMPLE_W*MLKEM_Q_WIDTH-1:0]       mu_s1_o,

  // Dedicated masked-Keccak randomness (DOM multipliers)
  input  logic                                        keccak_rand_valid_i,
  input  logic                                        keccak_rand_early_i,
  input  logic [abr_sha3_pkg::StateW/2-1:0]           keccak_rand_data_i,
  input  logic                                        keccak_rand_aux_i,

  output logic                                        sampler_state_dv_o,
  output logic [abr_sha3_pkg::StateW-1:0]             sampler_state_data_o,

  // Shared digest output (ML-KEM G -> K', r): while state_shared_i is set the
  // state output carries share 0 only and share 1 leaves on sampler_state_s1_o.
  input  logic                                        state_shared_i,
  output logic [KR_S1_W-1:0]                          sampler_state_s1_o

  );

  `include "abr_prim_assert.sv"

  //Signal Declarations
  logic                    sha3_process;
  logic                    sha3_run;

  logic sha3_squeezing;

  logic sha3_block_processed;

  abr_sha3_pkg::sha3_st_e sha3_fsm;
  abr_sha3_pkg::err_t sha3_err;

  abr_sha3_pkg::sha3_mode_e mode;
  abr_sha3_pkg::keccak_strength_e strength;

  logic sha3_state_dv;
  logic sha3_state_hold;
  logic [abr_sha3_pkg::StateW-1:0] sha3_state_o[Sha3Share];
  logic [abr_sha3_pkg::StateW-1:0] sha3_state;

  logic sha3_state_error;
  logic sha3_count_error;
  logic sha3_rst_storage_err;

  //mldsa rej sampler
  logic                                                        mldsa_rejs_piso_dv;
  logic                                                        mldsa_rejs_piso_hold;

  logic                                            mldsa_rejs_dv;
  logic [REJS_VLD_SAMPLES-1:0][MLDSA_Q_WIDTH-1:0]  mldsa_rejs_data_q;

  //mlkem rej sampler
  logic                                                        mlkem_rejs_piso_dv;
  logic                                                        mlkem_rejs_piso_hold;

  logic                                            mlkem_rejs_dv;
  logic [REJS_VLD_SAMPLES-1:0][MLKEM_Q_WIDTH-1:0]  mlkem_rejs_data_q;

  //common rejs piso data
  logic [MLDSA_REJS_NUM_SAMPLERS-1:0][MLDSA_REJS_SAMPLE_W-1:0] rejs_piso_data;

  //rej bounded
  logic                                               rejb_piso_dv;
  logic                                               rejb_piso_hold;
  logic [REJB_NUM_SAMPLERS_MAX-1:0][REJB_SAMPLE_W-1:0] rejb_piso_data;

  logic                                               rejb_dv;
  logic [REJB_VLD_SAMPLES-1:0][MLDSA_Q_WIDTH-1:0]     rejb_data;

  //exp mask
  logic                                             exp_piso_dv;
  logic                                             exp_piso_hold;
  logic [EXP_NUM_SAMPLERS-1:0][EXP_SAMPLE_W-1:0]    exp_piso_data;

  logic                                             exp_dv;
  logic [EXP_VLD_SAMPLES-1:0][EXP_VLD_SAMPLE_W-1:0] exp_data;

  //sample in ball
  logic                                          sib_piso_dv;
  logic                                          sib_piso_hold;
  logic [SIB_NUM_SAMPLERS-1:0][SIB_SAMPLE_W-1:0] sib_piso_data;

  logic                                          sib_done;

  logic [1:0]                                    sib_mem_cs, sib_mem_cs_mux;
  logic [1:0]                                    sib_mem_we;
  logic [1:0][7:2]                               sib_mem_addr, sib_mem_addr_mux;
  logic [1:0][3:0][1:0]                          sib_mem_wrdata;
  logic [1:0][3:0][1:0]                          sib_mem_rddata;

  //cbd
  logic                                               cbd_piso_dv;
  logic                                               cbd_piso_hold;
  logic [CBD_NUM_SAMPLERS-1:0][CBD_SAMPLE_W_MAX-1:0]  cbd_piso_data;

  logic                                               cbd_dv;
  logic [CBD_VLD_SAMPLES-1:0][MLKEM_Q_WIDTH-1:0]      cbd_data;

  logic [ABR_MEM_ADDR_WIDTH-1:0] dest_addr;
  logic [$clog2(ABR_COEFF_CNT/4):0] coeff_cnt;
  logic vld_cycle;
  logic sampler_done;
  logic rejb_pad_hold;

  logic zeroize_sha3, zeroize_rejb, zeroize_mldsa_rejs, zeroize_sib, zeroize_exp_mask;
  logic zeroize_cbd, zeroize_mlkem_rejs;
  logic zeroize_sib_mem;
  logic zeroize_piso;

  abr_piso_mode_e piso_mode;
  logic sha3_piso_dv;
  logic piso_dv, piso_hold;
  logic [REJS_PISO_OUTPUT_RATE-1:0] piso_data;

  abr_sampler_fsm_state_e sampler_fsm_ps, sampler_fsm_ns;

  logic [COEFF_PER_CLK-1:0][MLDSA_Q_WIDTH-1:0] sampler_ntt_data[SRAM_LATENCY:0];

  // Pre-split signals (before splitter)
  logic                                        sampler_mem_dv_pre;
  logic [COEFF_PER_CLK-1:0][MLDSA_Q_WIDTH-1:0] sampler_mem_data_pre;
  logic [ABR_MEM_ADDR_WIDTH-1:0]               sampler_mem_addr_pre;

  logic splitter_en;
  logic splitter_ready;

  // Masked CBD path (masked Keccak + shared NTT memories): the Keccak state
  // shares are never recombined (share 1 stays gated off until the state has
  // been cleared, also on a zeroize or reset); each share has its own PISO
  // and the CBD bank converts the Boolean shares to arithmetic shares mod q.
  localparam bit MaskedCbd = Sha3EnMasking && (ABR_NUM_NTT > 1);
  logic cbd_masked_q;          // registered public enable
  logic cbd_s1_block_q;        // cbd_masked_q delayed by one cycle, reset to 1
  logic state_shared_q;        // registered public enable (shared digest output)
  logic cbd_m_active;          // bank active or draining
  logic [2:0] cbd_m_v;         // bank valid pipeline (latency 3)

  //Sampler mode muxes
  always_comb begin
    mode = abr_sha3_pkg::Shake;
    strength = abr_sha3_pkg::L256;
    vld_cycle = 0;
    sampler_done = 0;
    sampler_mem_dv_pre = 0;
    sampler_mem_data_pre = 0;
    sampler_mem_addr_pre = 0;
    sampler_state_dv_o = 0;
    sampler_state_data_o = 0;
    zeroize_rejb = zeroize;
    zeroize_mldsa_rejs = zeroize;
    zeroize_mlkem_rejs = zeroize;
    zeroize_exp_mask = zeroize;
    zeroize_sib = zeroize;
    zeroize_sib_mem = zeroize;
    zeroize_sha3 = zeroize;
    zeroize_cbd = zeroize;
    zeroize_piso = zeroize;
    piso_mode = ABR_REJS_MODE;

    unique case (sampler_mode_i) inside
      ABR_SHAKE256: begin
        mode = abr_sha3_pkg::Shake;
        strength = abr_sha3_pkg::L256;
        sampler_state_dv_o = sha3_state_dv;
        sampler_state_data_o = sha3_state;
        sampler_done = sha3_state_dv;
        zeroize_sha3 |= sha3_state_dv;
      end
      ABR_SHAKE128: begin
        mode = abr_sha3_pkg::Shake;
        strength = abr_sha3_pkg::L128;
        sampler_state_dv_o = sha3_state_dv;
        sampler_state_data_o = sha3_state;
        sampler_done = sha3_state_dv;
        zeroize_sha3 |= sha3_state_dv;
      end
      ABR_SHA512: begin
        mode = abr_sha3_pkg::Sha3;
        strength = abr_sha3_pkg::L512;
        sampler_state_dv_o = sha3_state_dv;
        sampler_state_data_o = sha3_state;
        sampler_done = sha3_state_dv;
        zeroize_sha3 |= sha3_state_dv;
      end
      ABR_SHA256: begin
        mode = abr_sha3_pkg::Sha3;
        strength = abr_sha3_pkg::L256;
        sampler_state_dv_o = sha3_state_dv;
        sampler_state_data_o = sha3_state;
        sampler_done = sha3_state_dv;
        zeroize_sha3 |= sha3_state_dv;
      end
      MLKEM_REJ_SAMPLER: begin
        mode = abr_sha3_pkg::Shake;
        strength = abr_sha3_pkg::L128;
        vld_cycle = mlkem_rejs_dv;
        sampler_done = (coeff_cnt == (ABR_COEFF_CNT/4));
        zeroize_mlkem_rejs |= sampler_done;
        zeroize_sha3 |= sampler_done;
        zeroize_piso |= sampler_done;
        piso_mode = ABR_REJS_MODE;
      end
      MLDSA_REJ_SAMPLER: begin
        mode = abr_sha3_pkg::Shake;
        strength = abr_sha3_pkg::L128;
        vld_cycle = mldsa_rejs_dv;
        sampler_done = (coeff_cnt == (ABR_COEFF_CNT/4));
        zeroize_mldsa_rejs |= sampler_done;
        zeroize_sha3 |= sampler_done;
        zeroize_piso |= sampler_done;
        piso_mode = ABR_REJS_MODE;
      end
      ABR_EXP_MASK: begin
        mode = abr_sha3_pkg::Shake;
        strength = abr_sha3_pkg::L256;
        vld_cycle = exp_dv;
        sampler_mem_dv_pre = exp_dv;
        sampler_mem_data_pre = exp_data;
        sampler_mem_addr_pre = dest_addr;
        sampler_done = (coeff_cnt == (ABR_COEFF_CNT/4));
        zeroize_exp_mask |= sampler_done;
        zeroize_sha3 |= sampler_done;
        zeroize_piso |= sampler_done;
        piso_mode = gamma1_17_i ? ABR_EXP17_MODE : ABR_EXP_MODE;
      end
      ABR_REJ_BOUNDED: begin
        mode = abr_sha3_pkg::Shake;
        strength = abr_sha3_pkg::L256;
        vld_cycle = rejb_dv;
        sampler_mem_dv_pre = rejb_dv;
        sampler_mem_data_pre = rejb_data;
        sampler_mem_addr_pre = dest_addr;
        sampler_done = (coeff_cnt == (ABR_COEFF_CNT/4));
        zeroize_rejb |= sampler_done;
        zeroize_sha3 |= sampler_done;
        zeroize_piso |= sampler_done;
        piso_mode = mldsa_eta4_i ? ABR_REJB4_MODE : ABR_REJB_MODE;
      end
      ABR_SAMPLE_IN_BALL: begin
        mode = abr_sha3_pkg::Shake;
        strength = abr_sha3_pkg::L256;
        zeroize_sib_mem |= sampler_start_i;
        sampler_done = sib_done;
        zeroize_sib |= sampler_done;
        zeroize_sha3 |= sampler_done;
        zeroize_piso |= sampler_done;
        piso_mode = ABR_SIB_MODE;
      end
      ABR_CBD_SAMPLER: begin
        mode = abr_sha3_pkg::Shake;
        strength = abr_sha3_pkg::L256;
        vld_cycle = cbd_dv;
        sampler_mem_dv_pre = cbd_dv;
        // In masked mode cbd_data is a function of share 0 only and unused.
        for (int coeff = 0; coeff < COEFF_PER_CLK; coeff++) begin
          sampler_mem_data_pre[coeff][MLKEM_Q_WIDTH-1:0] = cbd_masked_q ? '0 : cbd_data[coeff];
        end
        sampler_mem_addr_pre = dest_addr;
        sampler_done = (coeff_cnt == (ABR_COEFF_CNT/4));
        zeroize_cbd |= sampler_done;
        zeroize_sha3 |= sampler_done;
        zeroize_piso |= sampler_done;
        piso_mode = eta3_i ? ABR_CBD3_MODE : ABR_CBD_MODE;
      end
      ABR_SAMPLER_NONE: begin
        //do nothing
      end
      default: begin
        //do nothing
      end
    endcase
  end

//FSM Controller

//Count coefficients
//Load and increment dest address
always_ff @(posedge clk or negedge rst_b) begin
  if (!rst_b) begin
    coeff_cnt <= 0;
    dest_addr <= 0;
  end
  else if (zeroize | sampler_done) begin
    coeff_cnt <= 0;
    dest_addr <= 0;
  end
  else begin
    coeff_cnt <= sampler_start_i ? 0 :
                 vld_cycle ? coeff_cnt + 1 : coeff_cnt;
    dest_addr <= sampler_start_i ? dest_base_addr_i :
                 vld_cycle ? dest_addr + 1 : dest_addr;
  end
end

// The masked CBD bank produces shares itself and owns the full mask
// randomness word, so the splitter stays idle while it is active.
always_comb splitter_en = sampler_mem_dv_pre & split_en_i & ~cbd_masked_q;

always_comb sampler_busy_o = sampler_start_i | (sampler_fsm_ps != ABR_SAMPLER_IDLE) |
                             (splitter_en | splitter_ready) | (|cbd_m_v);

//State logic
always_comb begin : sampler_fsm_out_comb
    sampler_fsm_ns = sampler_fsm_ps;
    sha3_process = 0;
    sha3_run = 0;

    unique case (sampler_fsm_ps)
      ABR_SAMPLER_IDLE: begin
        //wait for start
        if (sampler_start_i)
          sampler_fsm_ns = ABR_SAMPLER_PROC;
      end
      ABR_SAMPLER_PROC: begin
        sampler_fsm_ns = ABR_SAMPLER_WAIT;
        //drive process signal
        sha3_process = 1;
      end
      ABR_SAMPLER_WAIT: begin
        if (sampler_done) begin
          sampler_fsm_ns = rejb_pad_hold ? ABR_SAMPLER_PAD : ABR_SAMPLER_DONE;
        end else if (sha3_state_dv & ~sha3_state_hold) begin
          sampler_fsm_ns = ABR_SAMPLER_RUN;
        end
      end
      ABR_SAMPLER_RUN: begin
        if (sampler_done) begin
          sampler_fsm_ns = rejb_pad_hold ? ABR_SAMPLER_PAD : ABR_SAMPLER_DONE;
        end else begin 
          sampler_fsm_ns = ABR_SAMPLER_WAIT;
          //drive run signal
          sha3_run = 1;
        end
      end
      ABR_SAMPLER_PAD: begin
        //Sampling is finished; stay busy until the constant observable length
        //has elapsed so the activation cannot be timed against the secret.
        if (~rejb_pad_hold) begin
          sampler_fsm_ns = ABR_SAMPLER_DONE;
        end
      end
      ABR_SAMPLER_DONE: begin
        //Go to IDLE when sha3 resets
        if (~sha3_squeezing) begin 
          sampler_fsm_ns = ABR_SAMPLER_IDLE;
        end
      end
      default: begin
      end
    endcase
end

//State flop
always_ff @(posedge clk or negedge rst_b) begin : sampler_fsm_flops
  if (!rst_b) begin
      sampler_fsm_ps <= ABR_SAMPLER_IDLE;
  end
  else if (zeroize) begin
      sampler_fsm_ps <= ABR_SAMPLER_IDLE;
  end
  else begin
      sampler_fsm_ps <= sampler_fsm_ns;
  end
end  

//SHA3 instance
  abr_sha3 #(
    .RoundsPerClock(RoundsPerClock),
    .EnMasking (Sha3EnMasking)
  ) sha3_inst (
    .clk_i (clk),
    .rst_b (rst_b),
    .zeroize (zeroize_sha3),

    // MSG_FIFO interface
    .msg_start_i (msg_start_i),
    .msg_valid_i (msg_valid_i),
    .msg_data_i  (msg_data_i),
    .msg_strb_i  (msg_strobe_i),
    .msg_ready_o (msg_rdy_o),

    // Entropy interface - masked Keccak DOM randomness
    .rand_valid_i    (keccak_rand_valid_i),
    .rand_early_i    (keccak_rand_early_i),
    .rand_data_i     (keccak_rand_data_i),
    .rand_aux_i      (keccak_rand_aux_i),
    .rand_update_o   (),
    .rand_consumed_o (),

    // Configurations
    .mode_i     (mode), 
    .strength_i (strength), 

    // Controls (CMD register)
    .start_i    (sha3_start_i),
    .masked_i   (sha3_masked_i),
    .process_i  (sha3_process),
    .run_i      (sha3_run), // For squeeze

    .absorbed_o (),
    .squeezing_o (sha3_squeezing),

    .block_processed_o (sha3_block_processed),

    .sha3_fsm_o (sha3_fsm),

    .state_valid_o      (sha3_state_dv),
    .state_valid_hold_i (sha3_state_hold),
    .state_o            (sha3_state_o),

    .error_o            (sha3_err),
    .sparse_fsm_error_o (sha3_state_error),
    .count_error_o      (sha3_count_error),
    .keccak_storage_rst_error_o (sha3_rst_storage_err)
  );

  always_comb sha3_piso_dv = sha3_state_dv & (sampler_mode_i inside {MLKEM_REJ_SAMPLER, MLDSA_REJ_SAMPLER, ABR_EXP_MASK,
                                                                     ABR_REJ_BOUNDED, ABR_SAMPLE_IN_BALL, ABR_CBD_SAMPLER});

generate
  if (Sha3EnMasking) begin : gen_sha3_masking_recombine
  // Recombine for the unmasked samplers and hash outputs. While the masked
  // CBD bank is active, share 1 is gated off by a registered public enable,
  // so the XOR output (and the shared PISO) carries share 0 only.
  // A zeroize or reset clears cbd_masked_q or state_shared_q on the same edge
  // as the Keccak state, so the gate is held closed for one more cycle by
  // cbd_s1_block_q or kr_s1_block_q (both set by reset). Share 1 is therefore
  // never released while it still holds the state of a masked CBD op or a
  // shared digest. Keep the AND ahead of the XOR.
  logic                            kr_s1_block_q;
  logic [abr_sha3_pkg::StateW-1:0] sha3_state_s1_gated;
  always_comb sha3_state_s1_gated = sha3_state_o[1] &
      {abr_sha3_pkg::StateW{~(cbd_masked_q | cbd_s1_block_q | state_shared_q | kr_s1_block_q)}};

  // Shared digest output: share 1 leaves separately, gated by the registered
  // public enable (the Keccak state output is zero until the digest is valid).
  always_ff @(posedge clk or negedge rst_b) begin
    if (!rst_b)       state_shared_q <= 1'b0;
    else if (zeroize) state_shared_q <= 1'b0;
    else              state_shared_q <= state_shared_i & sha3_masked_i;
  end
  // No zeroize branch: on a zeroize this still holds the gate closed in the
  // cycle after state_shared_q clears, while the Keccak state clears.
  always_ff @(posedge clk or negedge rst_b) begin
    if (!rst_b) kr_s1_block_q <= 1'b1;
    else        kr_s1_block_q <= state_shared_q;
  end
  always_comb sampler_state_s1_o = sha3_state_o[1][KR_S1_W-1:0] & {KR_S1_W{state_shared_q}};

  `ABR_ASSERT(KrNoRecombine_A, (state_shared_q | kr_s1_block_q) |-> (sha3_state == sha3_state_o[0]), clk, !rst_b)
  // The gate is in place before the digest exists and is released only after
  // the state has been cleared, both in the cycle the gate opens and in the
  // cycle before.
  `ABR_ASSERT(KrSharedOnDv_A, sha3_state_dv && state_shared_i |-> state_shared_q, clk, !rst_b)
  `ABR_ASSERT(KrS1ClearOnEntry_A, $rose(state_shared_q) |-> ($past(sha3_state_o[1]) == '0), clk, !rst_b)
  `ABR_ASSERT(KrS1ClearOnExit_A,
      $fell(state_shared_q | kr_s1_block_q) |-> ($past(sha3_state_o[1]) == '0) && (sha3_state_o[1] == '0),
      clk, !rst_b)
  `ABR_ASSERT(KrS1OutGated_A, !state_shared_q |-> (sampler_state_s1_o == '0), clk, !rst_b)
  `ABR_COVER(KrSharedDv_C, sha3_state_dv && state_shared_q, clk, !rst_b)
  `ABR_COVER(KrLiveAbort_C, zeroize & state_shared_q & (|sha3_state_o[1]), clk, !rst_b)

  abr_prim_xor2 #(
    .Width (abr_sha3_pkg::StateW)
  ) u_abr_prim_xor_sha3_state (
    .in0_i (sha3_state_o[0]),
    .in1_i (sha3_state_s1_gated),
    .out_o (sha3_state)
  );
  end else begin
      assign sha3_state = sha3_state_o[0];
      always_comb state_shared_q = 1'b0;
      always_comb sampler_state_s1_o = '0;
  end
endgenerate
  

  //Multi-rate piso.
  //The eta = 4 RejBounded rate is an eighth mode.
  abr_piso_multi #(
    .NUM_MODES(8),
    .PISO_BUFFER_W(REJS_PISO_BUFFER_W),
    .PISO_ACT_INPUT_RATE(REJS_PISO_INPUT_RATE),
    .PISO_ACT_OUTPUT_RATE(REJS_PISO_OUTPUT_RATE),
    .INPUT_RATES('{REJS_PISO_INPUT_RATE, REJB_PISO_INPUT_RATE, EXP_PISO_INPUT_RATE, SIB_PISO_INPUT_RATE, CBD_PISO_INPUT_RATE, CBD_PISO_INPUT_RATE, EXP_PISO_INPUT_RATE, REJB_PISO_INPUT_RATE}),
    .OUTPUT_RATES('{REJS_PISO_OUTPUT_RATE, REJB_PISO_OUTPUT_RATE, EXP_PISO_OUTPUT_RATE, SIB_PISO_OUTPUT_RATE, CBD_PISO_OUTPUT_RATE, CBD_PISO_OUTPUT_RATE_3, EXP_PISO_OUTPUT_RATE_17, REJB_PISO_OUTPUT_RATE_ETA4})
  ) abr_piso_inst (
    .clk(clk),
    .rst_b(rst_b),
    .zeroize(zeroize_piso),
    .mode(piso_mode),
    .valid_i(sha3_piso_dv),
    .hold_o(sha3_state_hold),
    .data_i(sha3_state[REJS_PISO_INPUT_RATE-1:0]),
    .valid_o(piso_dv),
    .hold_i(piso_hold),
    .data_o(piso_data)
  );

  logic sha3_state_dv_q;
  logic sha3_state_dv_rise;
  logic rejb_hold_done;         // sticky: cleared on start, set after first hold
  logic [$clog2(REJB_MASKED_KECCAK_HOLD_MAX+2)-1:0] rejb_hold_cnt;
  logic [$clog2(REJB_MASKED_KECCAK_HOLD_MAX+2)-1:0] rejb_hold_val;
  logic rejb_hold_active;

  always_ff @(posedge clk or negedge rst_b) begin
    if (!rst_b)                         sha3_state_dv_q <= 1'b0;
    else if (zeroize | sampler_start_i) sha3_state_dv_q <= 1'b0;
    else                                sha3_state_dv_q <= sha3_state_dv;
  end
  always_comb sha3_state_dv_rise = sha3_state_dv & ~sha3_state_dv_q;

  generate
    if (!Sha3EnMasking || (REJB_MASKED_KECCAK_HOLD_MAX == 0)) begin : g_no_rejb_hold
      always_comb rejb_hold_cnt    = '0;
      always_comb rejb_hold_val    = '0;
      always_comb rejb_hold_active = 1'b0;
      always_comb rejb_hold_done   = 1'b1;
    end else begin : g_rejb_hold
      // The eta = 4 bank drains a PISO word more slowly, so it needs a longer
      // head start before the second Keccak state is guaranteed to be in flight.
      always_comb rejb_hold_val = mldsa_eta4_i
                   ? $bits(rejb_hold_val)'(REJB_MASKED_KECCAK_HOLD_ETA4)
                   : $bits(rejb_hold_val)'(REJB_MASKED_KECCAK_HOLD_MASKED);
      // Load counter only on the FIRST sha3_state_dv rise per rejb activation.
      always_ff @(posedge clk or negedge rst_b) begin
        if (!rst_b) begin
          rejb_hold_cnt  <= '0;
          rejb_hold_done <= 1'b0;
        end else if (zeroize | sampler_start_i) begin
          rejb_hold_cnt  <= '0;
          rejb_hold_done <= 1'b0;
        end else if ((sampler_mode_i == ABR_REJ_BOUNDED)
                     && sha3_state_dv_rise
                     && !rejb_hold_done) begin
          rejb_hold_cnt  <= rejb_hold_val;
          rejb_hold_done <= 1'b1;
        end else if (rejb_hold_cnt != 0) begin
          rejb_hold_cnt  <= rejb_hold_cnt - 1'b1;
        end
      end
      always_comb rejb_hold_active = (rejb_hold_cnt != 0);
    end
  endgenerate

  //--------------------------------------------------------------------------
  //Constant observable length for eta = 4 RejBounded activations.
  //
  //HOLD makes the drain demand limited in steady state, but the loop is only
  //short if the two resident Keccak states supply the 256 accepted
  //coefficients. At eta = 2 that fails with probability 5.3e-194. At eta = 4 the
  //acceptance rate is 9/16, so it fails with probability 1.5e-5, and that
  //polynomial finishes roughly a masked permutation late - a length that
  //depends on the secret s1/s2 sampling stream. It is closed here by holding
  //the activation in ABR_SAMPLER_PAD until a compile time constant number of
  //cycles has elapsed.
  //
  //Deepening the PISO is not an alternative: the third Keccak state is not ready
  //before ~329 sampler cycles whatever the buffer depth, while the drain has
  //ended by 260. Only time closes this.
  //
  //The pad fixes the observable length only. The internal write trace still
  //moves by a cycle in rare activations (a first beat, or a later sparse beat,
  //that leaves the sample buffer short of four entries) - see
  //docs/AdamsBridge_MLDSA.md, (d).
  //--------------------------------------------------------------------------
  logic [$clog2(REJB_ETA4_FIXED_LEN+1)-1:0] rejb_pad_cnt;
  always_ff @(posedge clk or negedge rst_b) begin
    if (!rst_b) begin
      rejb_pad_cnt <= '0;
    end else if (zeroize | sampler_start_i) begin
      rejb_pad_cnt <= '0;
    end else if (rejb_pad_cnt != $bits(rejb_pad_cnt)'(REJB_ETA4_FIXED_LEN)) begin
      rejb_pad_cnt <= rejb_pad_cnt + 1'b1;
    end
  end
  always_comb rejb_pad_hold = mldsa_eta4_i &
                              (sampler_mode_i == ABR_REJ_BOUNDED) &
                              (rejb_pad_cnt != $bits(rejb_pad_cnt)'(REJB_ETA4_FIXED_LEN));

  //An eta = 4 RejBounded activation must not be able to reach ABR_SAMPLER_DONE
  //- and therefore must not be able to drop sampler_busy_o - before the pad
  //has expired. This is the direct statement of the constant observable
  //length, as opposed to ERR_REJB_ETA4_PAD_UNDERSIZED which only says the
  //natural completion lands inside the pad window.
  `ABR_ASSERT_NEVER(ERR_REJB_ETA4_EARLY_DONE,
      mldsa_eta4_i && (sampler_mode_i == ABR_REJ_BOUNDED) &&
      (sampler_fsm_ps == ABR_SAMPLER_DONE) &&
      (rejb_pad_cnt != $bits(rejb_pad_cnt)'(REJB_ETA4_FIXED_LEN)), clk, !rst_b)

  //The sequencer gates a new start on ~sampler_busy_i, so a start pulse can
  //never land in the pad. If it ever did it would reset the pad counter
  //without launching an operation and stretch the pad indefinitely.
  `ABR_ASSERT_NEVER(ERR_REJB_START_DURING_PAD,
      sampler_start_i && (sampler_fsm_ps == ABR_SAMPLER_PAD), clk, !rst_b)

  always_comb mldsa_rejs_piso_dv = piso_dv & (sampler_mode_i == MLDSA_REJ_SAMPLER); 
  always_comb mlkem_rejs_piso_dv = piso_dv & (sampler_mode_i == MLKEM_REJ_SAMPLER); 
  // Constant-time pause: hide piso_dv from rej_bounded for HOLD cycles
  // after the FIRST Keccak state completes (sha3_state_dv rising edge).
  always_comb rejb_piso_dv = piso_dv & (sampler_mode_i == ABR_REJ_BOUNDED) & ~rejb_hold_active;
  always_comb exp_piso_dv = piso_dv & (sampler_mode_i == ABR_EXP_MASK);
  always_comb sib_piso_dv = piso_dv & (sampler_mode_i == ABR_SAMPLE_IN_BALL);
  always_comb cbd_piso_dv = piso_dv & (sampler_mode_i == ABR_CBD_SAMPLER);

  always_comb piso_hold = ((sampler_mode_i == MLDSA_REJ_SAMPLER)    & mldsa_rejs_piso_hold) |
                          ((sampler_mode_i == MLKEM_REJ_SAMPLER)    & mlkem_rejs_piso_hold) |
                          ((sampler_mode_i == ABR_REJ_BOUNDED)    & (rejb_piso_hold | rejb_hold_active)) |
                          ((sampler_mode_i == ABR_EXP_MASK)       & exp_piso_hold)  |
                          ((sampler_mode_i == ABR_SAMPLE_IN_BALL) & sib_piso_hold)  |
                          ((sampler_mode_i == ABR_CBD_SAMPLER)    & cbd_piso_hold);

  always_comb rejs_piso_data = piso_data[REJS_PISO_OUTPUT_RATE-1:0];
  //At eta = 4 the PISO delivers REJB_NUM_SAMPLERS_ETA4 half bytes per cycle;
  //at eta = 2 only the low REJB_NUM_SAMPLERS lanes are driven and the rest are
  //held at zero so the unused eta = 4 samplers cannot see stale PISO bits.
  always_comb begin
    rejb_piso_data = '0;
    if (mldsa_eta4_i)
      rejb_piso_data = piso_data[REJB_PISO_OUTPUT_RATE_MAX-1:0];
    else
      rejb_piso_data[REJB_NUM_SAMPLERS-1:0] = piso_data[REJB_PISO_OUTPUT_RATE-1:0];
  end
  //ML-DSA-44 delivers 18-bit samples; zero-extend into the 20-bit lanes so the
  //downstream exp_mask instances keep a single width.
  always_comb begin
    if (gamma1_17_i) begin
      for (int i = 0; i < EXP_NUM_SAMPLERS; i++)
        exp_piso_data[i] = EXP_SAMPLE_W'(piso_data[(i*EXP_SAMPLE_W_17) +: EXP_SAMPLE_W_17]);
    end
    else begin
      for (int i = 0; i < EXP_NUM_SAMPLERS; i++)
        exp_piso_data[i] = piso_data[(i*EXP_SAMPLE_W) +: EXP_SAMPLE_W];
    end
  end
  always_comb sib_piso_data = piso_data[SIB_PISO_OUTPUT_RATE-1:0];
  //Unpack CBD samples into fixed width lanes. At eta1 = 3 the samples are 6 bits
  //wide; at eta = 2 they are 4 bits and are zero extended into the same lanes,
  //which is arithmetically inert because the sampler only reads 2*eta bits.
  always_comb begin
    for (int unsigned i = 0; i < CBD_NUM_SAMPLERS; i++) begin
      if (eta3_i)
        cbd_piso_data[i] = piso_data[i*CBD_SAMPLE_W_3 +: CBD_SAMPLE_W_3];
      else
        cbd_piso_data[i] = CBD_SAMPLE_W_MAX'(piso_data[i*CBD_SAMPLE_W +: CBD_SAMPLE_W]);
    end
  end

  rej_sampler_ctrl#(
    .REJ_NUM_SAMPLERS(MLDSA_REJS_NUM_SAMPLERS),
    .REJ_SAMPLE_W(MLDSA_REJS_SAMPLE_W),
    .REJ_VLD_SAMPLES(REJS_VLD_SAMPLES),
    .REJ_VLD_SAMPLES_W(MLDSA_Q_WIDTH),
    .REJ_VALUE(MLDSA_Q)
  ) mldsa_rej_sampler_inst (
    .clk(clk),
    .rst_b(rst_b),
    .zeroize(zeroize_mldsa_rejs), 
    //input data
    .data_valid_i(mldsa_rejs_piso_dv),
    .data_hold_o(mldsa_rejs_piso_hold),
    .data_i(rejs_piso_data),

    //output data
    .data_valid_o(mldsa_rejs_dv),
    .data_o(mldsa_rejs_data_q)
  );
  
  rej_sampler_ctrl#(
    .REJ_NUM_SAMPLERS(MLKEM_REJS_NUM_SAMPLERS),
    .REJ_SAMPLE_W(MLKEM_REJS_SAMPLE_W),
    .REJ_VLD_SAMPLES(REJS_VLD_SAMPLES),
    .REJ_VLD_SAMPLES_W(MLKEM_Q_WIDTH),
    .REJ_VALUE(MLKEM_Q)
  ) mlkem_rej_sampler_inst (
    .clk(clk),
    .rst_b(rst_b),
    .zeroize(zeroize_mlkem_rejs), 
    //input data
    .data_valid_i(mlkem_rejs_piso_dv),
    .data_hold_o(mlkem_rejs_piso_hold),
    .data_i(rejs_piso_data),

    //output data
    .data_valid_o(mlkem_rejs_dv),
    .data_o(mlkem_rejs_data_q)
  );

//optimization - align sampler data in ntt
  always_comb begin
    for (int i = 0; i < COEFF_PER_CLK; i++) begin
      sampler_ntt_data[0][i] = {MLDSA_Q_WIDTH{(sampler_mode_i == MLDSA_REJ_SAMPLER)}} & mldsa_rejs_data_q[i] | 
                               {MLDSA_Q_WIDTH{(sampler_mode_i == MLKEM_REJ_SAMPLER)}} & {{MLDSA_Q_WIDTH-MLKEM_Q_WIDTH{1'b0}},mlkem_rejs_data_q[i]};
    end
  end

generate
  for (genvar g_stage = 1; g_stage <= SRAM_LATENCY; g_stage++) begin : ntt_data_stage
    always_ff  @(posedge clk or negedge rst_b) begin : delay_rejs_data
      if (!rst_b) begin
        sampler_ntt_data[g_stage] <= '0;
      end
      else if (zeroize) begin
        sampler_ntt_data[g_stage] <= '0;
      end
      else if (sampler_mode_i inside {MLDSA_REJ_SAMPLER,MLKEM_REJ_SAMPLER})begin
        for (int i = 0; i < COEFF_PER_CLK; i++) begin
          sampler_ntt_data[g_stage][i] <= sampler_ntt_data[g_stage-1][i];
        end
      end
    end  
  end
endgenerate

//rej sampler output gets sent to NTT
always_comb sampler_ntt_dv_o = mldsa_rejs_dv | mlkem_rejs_dv;
always_comb sampler_ntt_data_o = sampler_ntt_data[SRAM_LATENCY];

//rej bounded
  rej_bounded_ctrl #(
    .REJ_NUM_SAMPLERS(REJB_NUM_SAMPLERS),
    .REJ_SAMPLE_W(REJB_SAMPLE_W),
    .REJ_VLD_SAMPLES(REJB_VLD_SAMPLES),
    .REJ_VLD_SAMPLES_W(REJB_VLD_SAMPLES_W),
    .REJ_VALUE(REJB_VALUE),
    .REJ_NUM_SAMPLERS_ETA4(REJB_NUM_SAMPLERS_ETA4)
  ) rej_bounded_inst (
    .clk(clk),
    .rst_b(rst_b),
    .zeroize(zeroize_rejb), 
    .eta4_i(mldsa_eta4_i),
    //input data
    .data_valid_i(rejb_piso_dv),
    .data_hold_o(rejb_piso_hold),
    .data_i(rejb_piso_data),

    //output data
    .data_valid_o(rejb_dv),
    .data_o(rejb_data)
  );

//exp mask
  exp_mask_ctrl #(
    .EXP_NUM_SAMPLERS(EXP_NUM_SAMPLERS),
    .EXP_SAMPLE_W(EXP_SAMPLE_W),
    .EXP_VLD_SAMPLES(EXP_VLD_SAMPLES),
    .EXP_VLD_SAMPLE_W(EXP_VLD_SAMPLE_W)
  ) exp_mask_inst (
    .clk(clk),
    .rst_b(rst_b),
    .zeroize(zeroize_exp_mask),
    .gamma1_17_i(gamma1_17_i), 
    //input data
    .data_valid_i(exp_piso_dv),
    .data_hold_o(exp_piso_hold),
    .data_i(exp_piso_data),

    //output data
    .data_valid_o(exp_dv),
    .data_o(exp_data)
  );

//sample in ball
  //Mux read from NTT in here
  always_comb sib_mem_addr_mux[0] = (sib_mem_rd_req_i.rd_wr_en == RW_READ) ? sib_mem_rd_req_i.addr[5:0] : sib_mem_addr[0];
  always_comb sib_mem_addr_mux[1] = sib_mem_addr[1];
  always_comb sib_mem_cs_mux[0] = (sib_mem_rd_req_i.rd_wr_en == RW_READ) | sib_mem_cs[0];
  always_comb sib_mem_cs_mux[1] = sib_mem_cs[1];

  //Expand encoded sample in ball data
  always_comb begin
    for (int i = 0; i < 4; i++) begin
      unique case (sib_mem_rddata[0][i]) inside
        2'b00: sib_mem_rd_data_o[i] = 0;
        2'b01: sib_mem_rd_data_o[i] = 1;
        2'b11: sib_mem_rd_data_o[i] = MLDSA_Q-1;
        default: sib_mem_rd_data_o[i] = '0;
      endcase
    end
  end

  sib_mem
  #(
    .DATA_WIDTH(2*COEFF_PER_CLK), //encoded 2 bits per sample
    .DEPTH     (MLDSA_N/COEFF_PER_CLK),
    .NUM_PORTS (2)
  )
  sib_mem_inst
  (
    .clk_i(clk),
    .rst_b(rst_b),
    .zeroize(zeroize_sib_mem),
    .cs_i(sib_mem_cs_mux),
    .we_i(sib_mem_we),
    .addr_i(sib_mem_addr_mux),
    .wdata_i(sib_mem_wrdata),

    .rdata_o(sib_mem_rddata)
  );

  sample_in_ball_ctrl
  #(
    .SIB_NUM_SAMPLERS(SIB_NUM_SAMPLERS),
    .SIB_SAMPLE_W(SIB_SAMPLE_W),
    .SIB_TAU(SIB_TAU)
  ) sib_inst (
    .clk(clk),
    .rst_b(rst_b),
    .zeroize(zeroize_sib), 
    //input data
    .data_valid_i(sib_piso_dv),
    .tau_i(mldsa_tau_i),
    .data_hold_o(sib_piso_hold),
    .data_i(sib_piso_data),
    .sib_done_o(sib_done),

    //memory_if
    .cs_o(sib_mem_cs),
    .we_o(sib_mem_we),
    .addr_o(sib_mem_addr),
    .wrdata_o(sib_mem_wrdata),
    .rddata_i(sib_mem_rddata)
  );

  cbd_sampler_ctrl
  cbd_sampler_inst (
  .clk(clk),
  .rst_b(rst_b),
  .zeroize(zeroize_cbd), 
  //input data
  .data_valid_i(cbd_piso_dv),
  .data_hold_o(cbd_piso_hold),
  .data_i(cbd_piso_data),
  .eta3_i(eta3_i),

  //output data
  .data_valid_o(cbd_dv),
  .data_o(cbd_data)
  );

  // --- Masked CBD bank ---
  // Share-1 buffer slaved to abr_piso_inst, fed from Keccak share 1; four
  // masked CBD lanes; one fresh value in [0, q) per Boolean-to-arithmetic
  // conversion. Latency 3.
  // The lanes are built for eta = 3 (six bits each). At eta = 2 the four
  // sample bits b3..b0 enter as {0, b3, b2, 0, b1, b0}: both shares of the
  // padding bits are the public constant 0, so each lane still computes
  // (b0 + b1) - (b2 + b3), and the conversions of the padding bits only add
  // fresh randomness to the share sums.
  logic [CBD_NUM_SAMPLERS-1:0][CBD_SAMPLE_W_MAX-1:0]  cbd_s0_bits, cbd_s1_bits;
  logic                                               cbd_m_in_valid;
  logic [CBD_NUM_SAMPLERS-1:0][MLKEM_Q_WIDTH-1:0]     cbd_m_s0, cbd_m_s1;
  logic [CBD_NUM_SAMPLERS-1:0]                        cbd_m_lane_valid;
  logic [ABR_MEM_ADDR_WIDTH-1:0]                      cbd_m_addr_d3;

  generate
    if (MaskedCbd) begin : g_masked_cbd
      // One CBD op converts ABR_COEFF_CNT/4 chunks: CBD_S1_W bits (1024) at
      // eta = 2, all from the first squeezed block, and CBD_S1_W_3 bits (1536)
      // at eta = 3, the whole first block and the low CBD_S1_B2_W bits (448)
      // of the second.
      localparam int CBD_S1_CHUNKS = ABR_COEFF_CNT / CBD_NUM_SAMPLERS;
      localparam int CBD_S1_W      = CBD_S1_CHUNKS * CBD_PISO_OUTPUT_RATE;
      localparam int CBD_S1_W_3    = CBD_S1_CHUNKS * CBD_PISO_OUTPUT_RATE_3;
      localparam int CBD_S1_B2_W   = CBD_S1_W_3 - CBD_PISO_INPUT_RATE;
      localparam int CBD_S1_IDX_W  = $clog2(CBD_S1_CHUNKS);

      logic [CBD_PISO_OUTPUT_RATE_3-1:0] piso_s1_data;
      logic [CBD_S1_W_3-1:0]             s1_buf_q;
      logic [CBD_S1_IDX_W-1:0]           s1_idx_q;
      logic                              s1_loaded_q, s1_b2_loaded_q;
      logic                              s1_clr, s1_wr, s1_wr_b2, s1_rd;
      logic [CBD_MASK_RAND_W-1:0]      cbd_rand_gated;
      logic [CBD_MASK_RAND_N*MLKEM_Q_WIDTH-1:0] cbd_r;
      logic [ABR_MEM_ADDR_WIDTH-1:0]   addr_d1, addr_d2, addr_d3;
      // Lane 0 is shared with the masked mu (message mode). The mux selects
      // are public; share 0 and share 1 stay on separate inputs.
      localparam int MU_RAND_W = CBD_SAMPLE_W * CBD_MASK_RAND_K;
      logic                            l0_valid;
      logic [CBD_SAMPLE_W_MAX-1:0]     l0_b_s0, l0_b_s1;
      logic                            mu_lane_valid;

      if (CBD_S1_W > CBD_PISO_INPUT_RATE) begin : gen_cbd_s1_w_check
        $error("Masked CBD share-1 buffer needs more than one SHAKE256 block");
      end
      if ((CBD_S1_B2_W <= 0) || (CBD_S1_B2_W > CBD_PISO_INPUT_RATE)) begin : gen_cbd_s1_w3_check
        $error("Masked CBD share-1 buffer at eta = 3 must span exactly two SHAKE256 blocks");
      end

      always_ff @(posedge clk or negedge rst_b) begin
        if (!rst_b)       cbd_masked_q <= 1'b0;
        else if (zeroize) cbd_masked_q <= 1'b0;
        else              cbd_masked_q <= (sampler_mode_i == ABR_CBD_SAMPLER) & split_en_i;
      end

      // No zeroize branch: on a zeroize this still holds the gate closed in
      // the cycle after cbd_masked_q clears, while the Keccak state clears.
      always_ff @(posedge clk or negedge rst_b) begin
        if (!rst_b) cbd_s1_block_q <= 1'b1;
        else        cbd_s1_block_q <= cbd_masked_q;
      end

      // Share 1 of the first block is loaded in the cycle the main PISO accepts
      // the block's share 0 (it is empty then); at eta = 3 the low CBD_S1_B2_W
      // bits of the second block are loaded in the cycle the main PISO accepts
      // that block. Both land at fixed positions, so s1_buf_q holds share 1 of
      // the bits the op consumes in PISO order, and s1_idx_q (the number of
      // main PISO reads) selects the share-1 twin of cbd_piso_data. Later
      // blocks are not loaded: their chunks are never consumed
      // (MaskedCbdS1Equiv_A). At eta = 2 only the low CBD_S1_W bits are kept.
      // Cleared at sampler_done and whenever the bank is off. Holds share-1
      // bits only.
      always_comb s1_clr   = zeroize_piso | ~cbd_masked_q;
      always_comb s1_wr    = sha3_piso_dv & ~sha3_state_hold & cbd_masked_q & ~s1_loaded_q;
      always_comb s1_wr_b2 = sha3_piso_dv & ~sha3_state_hold & cbd_masked_q & eta3_i &
                             s1_loaded_q & ~s1_b2_loaded_q;
      always_comb s1_rd    = piso_dv & ~piso_hold & cbd_masked_q;

      always_ff @(posedge clk or negedge rst_b) begin
        if (!rst_b) begin
          s1_buf_q       <= '0;
          s1_idx_q       <= '0;
          s1_loaded_q    <= 1'b0;
          s1_b2_loaded_q <= 1'b0;
        end else if (s1_clr) begin
          s1_buf_q       <= '0;
          s1_idx_q       <= '0;
          s1_loaded_q    <= 1'b0;
          s1_b2_loaded_q <= 1'b0;
        end else begin
          if (s1_wr) begin
            s1_buf_q[CBD_PISO_INPUT_RATE-1:0] <= sha3_state_o[1][CBD_PISO_INPUT_RATE-1:0] &
                                                 {{(CBD_PISO_INPUT_RATE-CBD_S1_W){eta3_i}}, {CBD_S1_W{1'b1}}};
            s1_loaded_q <= 1'b1;
          end
          if (s1_wr_b2) begin
            s1_buf_q[CBD_S1_W_3-1:CBD_PISO_INPUT_RATE] <= sha3_state_o[1][CBD_S1_B2_W-1:0];
            s1_b2_loaded_q <= 1'b1;
          end
          if (s1_rd) begin
            s1_idx_q <= s1_idx_q + 1'b1;
          end
        end
      end
      always_comb begin
        if (eta3_i) piso_s1_data = s1_buf_q[s1_idx_q*CBD_PISO_OUTPUT_RATE_3 +: CBD_PISO_OUTPUT_RATE_3];
        else        piso_s1_data = CBD_PISO_OUTPUT_RATE_3'(s1_buf_q[s1_idx_q*CBD_PISO_OUTPUT_RATE +: CBD_PISO_OUTPUT_RATE]);
      end

      // cbd_dv already excludes the sampler_done cycle (zeroize_cbd), in which
      // the PISO still presents a 65th chunk that must not be converted.
      always_comb cbd_m_in_valid = cbd_dv & cbd_masked_q;
      // eta = 2 lanes: b3..b0 -> {0, b3, b2, 0, b1, b0} (CBD_SAMPLE_W = 4).
      always_comb begin
        for (int unsigned l = 0; l < CBD_NUM_SAMPLERS; l++) begin
          if (eta3_i) begin
            cbd_s0_bits[l] = cbd_piso_data[l] & {CBD_SAMPLE_W_MAX{cbd_masked_q}};
            cbd_s1_bits[l] = piso_s1_data[l*CBD_SAMPLE_W_3 +: CBD_SAMPLE_W_3];
          end else begin
            cbd_s0_bits[l] = {1'b0, cbd_piso_data[l][3:2], 1'b0, cbd_piso_data[l][1:0]} &
                             {CBD_SAMPLE_W_MAX{cbd_masked_q}};
            cbd_s1_bits[l] = {1'b0, piso_s1_data[l*CBD_SAMPLE_W + 2 +: 2],
                              1'b0, piso_s1_data[l*CBD_SAMPLE_W +: 2]};
          end
        end
      end
      // Lane 0's values r[0..CBD_SAMPLE_W-1] (rand word [MU_RAND_W-1:0]) are
      // also drawn while the mu pass runs; the rest only for CBD.
      always_comb begin
        cbd_rand_gated = cbd_rand_i & {CBD_MASK_RAND_W{cbd_masked_q}};
        cbd_rand_gated[MU_RAND_W-1:0] = cbd_rand_i[MU_RAND_W-1:0] & {MU_RAND_W{cbd_masked_q | mu_mode_i}};
      end

      abr_mlkem_rand_modq #(
        .Q (MLKEM_Q),
        .QW(MLKEM_Q_WIDTH),
        .K (CBD_MASK_RAND_K),
        .N (CBD_MASK_RAND_N)
      ) u_cbd_rand_modq (
        .clk_i    (clk),
        .rst_b    (rst_b),
        .zeroize_i(zeroize),
        .rnd_i    (cbd_rand_gated),
        .r_o      (cbd_r)
      );

      always_comb begin
        l0_valid = cbd_m_in_valid | mu_valid_i;
        l0_b_s0  = mu_mode_i ? CBD_SAMPLE_W_MAX'(mu_b_s0_i) : cbd_s0_bits[0];
        l0_b_s1  = mu_mode_i ? CBD_SAMPLE_W_MAX'(mu_b_s1_i) : cbd_s1_bits[0];
      end

      for (genvar l = 0; l < CBD_NUM_SAMPLERS; l++) begin : g_lane
        if (l == 0) begin : g_l0
          // The mu pass uses bits 0..CBD_SAMPLE_W-1 of lane 0; its padding
          // bits carry the public constant 0 in both shares.
          logic [CBD_SAMPLE_W_MAX*MLKEM_Q_WIDTH-1:0] l0_msg_s0, l0_msg_s1;
          abr_mlkem_masked_cbd_lane #(
            .Q  (MLKEM_Q),
            .QW (MLKEM_Q_WIDTH),
            .ETA(MLKEM_ETA1_MAX)
          ) u_lane (
            .clk_i       (clk),
            .rst_b       (rst_b),
            .zeroize_i   (zeroize),
            .valid_i     (l0_valid),
            .mode_msg_i  (mu_mode_i),
            .b_s0_i      (l0_b_s0),
            .b_s1_i      (l0_b_s1),
            .rnd_i       (cbd_r[0 +: CBD_SAMPLE_W_MAX*MLKEM_Q_WIDTH]),
            .msg_valid_o (mu_lane_valid),
            .msg_s0_o    (l0_msg_s0),
            .msg_s1_o    (l0_msg_s1),
            .coef_valid_o(cbd_m_lane_valid[l]),
            .coef_s0_o   (cbd_m_s0[l]),
            .coef_s1_o   (cbd_m_s1[l])
          );
          always_comb mu_s0_o = l0_msg_s0[CBD_SAMPLE_W*MLKEM_Q_WIDTH-1:0];
          always_comb mu_s1_o = l0_msg_s1[CBD_SAMPLE_W*MLKEM_Q_WIDTH-1:0];
        end else begin : g_ln
          abr_mlkem_masked_cbd_lane #(
            .Q  (MLKEM_Q),
            .QW (MLKEM_Q_WIDTH),
            .ETA(MLKEM_ETA1_MAX)
          ) u_lane (
            .clk_i       (clk),
            .rst_b       (rst_b),
            .zeroize_i   (zeroize),
            .valid_i     (cbd_m_in_valid),
            .mode_msg_i  (1'b0),
            .b_s0_i      (cbd_s0_bits[l]),
            .b_s1_i      (cbd_s1_bits[l]),
            .rnd_i       (cbd_r[l*CBD_SAMPLE_W_MAX*MLKEM_Q_WIDTH +: CBD_SAMPLE_W_MAX*MLKEM_Q_WIDTH]),
            .msg_valid_o (),
            .msg_s0_o    (),
            .msg_s1_o    (),
            .coef_valid_o(cbd_m_lane_valid[l]),
            .coef_s0_o   (cbd_m_s0[l]),
            .coef_s1_o   (cbd_m_s1[l])
          );
        end
      end

      always_ff @(posedge clk or negedge rst_b) begin
        if (!rst_b) begin
          cbd_m_v <= '0;
          addr_d1 <= '0;
          addr_d2 <= '0;
          addr_d3 <= '0;
        end else if (zeroize) begin
          cbd_m_v <= '0;
          addr_d1 <= '0;
          addr_d2 <= '0;
          addr_d3 <= '0;
        end else begin
          cbd_m_v <= {cbd_m_v[1:0], cbd_m_in_valid};
          addr_d1 <= sampler_mem_addr_pre;
          addr_d2 <= addr_d1;
          addr_d3 <= addr_d2;
        end
      end
      always_comb cbd_m_addr_d3 = addr_d3;
      always_comb cbd_m_active  = cbd_masked_q | (|cbd_m_v);

      // Share-1 buffer control: every converted chunk has its share-1 bits
      // loaded (at eta = 3 a chunk reaching past the first block needs the
      // second); the first load is the first block of the main PISO and never
      // coincides with a read; the buffer is empty whenever the bank is off.
      `ABR_ASSERT(MaskedCbdS1Loaded_A, cbd_m_in_valid |-> s1_loaded_q, clk, !rst_b)
      `ABR_ASSERT(MaskedCbdS1B2Loaded_A,
          cbd_m_in_valid & eta3_i & ((int'(s1_idx_q) + 1) * CBD_PISO_OUTPUT_RATE_3 > CBD_PISO_INPUT_RATE) |->
            s1_b2_loaded_q, clk, !rst_b)
      `ABR_ASSERT(MaskedCbdS1LoadAlone_A, s1_wr |-> !s1_rd, clk, !rst_b)
      `ABR_ASSERT(MaskedCbdS1BufClear_A,
          !cbd_masked_q |=> (s1_buf_q == '0) && !s1_loaded_q && !s1_b2_loaded_q && (s1_idx_q == '0), clk, !rst_b)
      // The read select depends on eta: it is fixed while the buffer holds an
      // op's bits, and the main PISO runs in the matching CBD mode.
      `ABR_ASSERT(MaskedCbdEtaStable_A, s1_loaded_q |-> $stable(eta3_i), clk, !rst_b)
      `ABR_ASSERT(MaskedCbdPisoMode_A,
          cbd_masked_q & (sampler_mode_i == ABR_CBD_SAMPLER) |->
            (piso_mode == (eta3_i ? ABR_CBD3_MODE : ABR_CBD_MODE)), clk, !rst_b)
      // Lane 0 sharing with the masked mu: the mu pass never overlaps a CBD op
      // or its conversions in flight; mu inputs only within the pass, zero
      // outside a valid row; the first mu conversion uses r drawn in the pass.
      `ABR_ASSERT(MaskedMuNoCbd_A, mu_mode_i |-> !cbd_masked_q && (cbd_m_v == '0) && !cbd_m_in_valid, clk, !rst_b)
      `ABR_ASSERT(MaskedMuValidInMode_A, mu_valid_i |-> mu_mode_i && $past(mu_mode_i), clk, !rst_b || zeroize)
      `ABR_ASSERT(MaskedMuIdleZero_A, !mu_valid_i |-> (mu_b_s0_i == '0) && (mu_b_s1_i == '0), clk, !rst_b)
      `ABR_ASSERT(MaskedMuLaneValid_A, mu_lane_valid |-> $past(mu_valid_i, 2), clk, !rst_b || zeroize)
      `ABR_ASSERT(MaskedMuRandKnown_A, mu_mode_i |-> !$isunknown(cbd_rand_i[MU_RAND_W-1:0]), clk, !rst_b || zeroize)
      // No recombined Keccak state while the bank is active or the gate is held.
      `ABR_ASSERT(MaskedCbdNoRecombine_A,
          (cbd_masked_q | cbd_s1_block_q) |-> (sha3_state == sha3_state_o[0]), clk, !rst_b)
      `ABR_ASSERT(MaskedCbdLaneValid_A, cbd_m_lane_valid == {CBD_NUM_SAMPLERS{cbd_m_v[2]}}, clk, !rst_b)
      // Every CBD sample of a masked op goes through the bank.
      `ABR_ASSERT(MaskedCbdOnly_A, cbd_dv & split_en_i |-> cbd_masked_q, clk, !rst_b)
      `ABR_ASSERT_NEVER(MaskedCbdSplitterIdle_A, cbd_m_active & (splitter_en | splitter_ready), clk, !rst_b)
      // Share 1 is only recombined again once the Keccak state of the masked
      // op has been cleared (zeroize_sha3 at sampler_done, or zeroize), both
      // in the cycle the gate opens and in the cycle before, and the gating is
      // in place before any masked state exists.
      `ABR_ASSERT(MaskedCbdS1ClearOnExit_A,
          $fell(cbd_masked_q | cbd_s1_block_q) |-> ($past(sha3_state_o[1]) == '0) && (sha3_state_o[1] == '0),
          clk, !rst_b)
      `ABR_ASSERT(MaskedCbdS1ClearOnEntry_A, $rose(cbd_masked_q) |-> ($past(sha3_state_o[1]) == '0), clk, !rst_b)
      // While the bank is active, the per-conversion randomness is fresh every
      // cycle (24 values mod q, ~280 bits; false-fire probability ~2^-280 for a
      // uniform source).
      `ABR_ASSERT(MaskedCbdRandFresh_A,
          cbd_m_in_valid && $past(cbd_m_in_valid) |-> (cbd_r != $past(cbd_r)), clk, !rst_b)
`ifndef SYNTHESIS
      // Same for the mu pass on lane 0 (96 bits, as the former MuRandFresh_A).
      `ABR_ASSERT(MaskedMuRandFresh_A,
          mu_mode_i && $past(mu_mode_i) |-> (cbd_rand_gated[MU_RAND_W-1:0] != $past(cbd_rand_gated[MU_RAND_W-1:0])),
          clk, !rst_b || zeroize)
`endif
      // While the bank owns the output mux no other sampler mode produces data.
      `ABR_ASSERT_NEVER(MaskedCbdOutputOwner_A,
          cbd_m_active & sampler_mem_dv_pre & ~((sampler_mode_i == ABR_CBD_SAMPLER) & cbd_masked_q), clk, !rst_b)
      // The bank converts exactly the 64 accepted CBD chunks of an op, written
      // to consecutive addresses starting at the op's destination base.
`ifndef SYNTHESIS
      logic [$clog2(ABR_COEFF_CNT/4):0] sva_cbd_m_cnt;
      logic [ABR_MEM_ADDR_WIDTH-1:0]    sva_cbd_m_base;
      always_ff @(posedge clk or negedge rst_b) begin
        if (!rst_b) begin
          sva_cbd_m_cnt  <= '0;
          sva_cbd_m_base <= '0;
        end else if (sampler_start_i) begin
          sva_cbd_m_cnt  <= '0;
          sva_cbd_m_base <= dest_base_addr_i;
        end else if (cbd_m_in_valid) begin
          sva_cbd_m_cnt  <= sva_cbd_m_cnt + 1'b1;
        end
      end
      `ABR_ASSERT(MaskedCbdInValidEqDv_A, cbd_masked_q |-> (cbd_m_in_valid == cbd_dv), clk, !rst_b)
      `ABR_ASSERT(MaskedCbdInBounds_A,
          cbd_m_in_valid |-> (sva_cbd_m_cnt < (ABR_COEFF_CNT/4)) &&
                             (sampler_mem_addr_pre == sva_cbd_m_base + sva_cbd_m_cnt), clk, !rst_b)
      `ABR_ASSERT(MaskedCbdCount_A,
          cbd_masked_q & (sampler_mode_i == ABR_CBD_SAMPLER) & sampler_done |-> (sva_cbd_m_cnt == (ABR_COEFF_CNT/4)),
          clk, !rst_b)
      // The load is the main PISO's first block (its buffer is empty).
      `ABR_ASSERT(MaskedCbdS1FirstBlock_A, s1_wr |-> (abr_piso_inst.buffer_wr_ptr == '0), clk, !rst_b)
      // Reference: a full-width share-1 PISO in lockstep with abr_piso_inst (same
      // buffer width, rates for both eta, valid/hold). Every converted share-1
      // chunk must equal its output, and its flow control must track the main
      // PISO.
      logic                              sva_s1_valid, sva_s1_hold;
      logic [CBD_PISO_OUTPUT_RATE_3-1:0] sva_s1_data;
      abr_piso_multi #(
        .NUM_MODES(2),
        .PISO_BUFFER_W(REJS_PISO_BUFFER_W),
        .PISO_ACT_INPUT_RATE(CBD_PISO_INPUT_RATE),
        .PISO_ACT_OUTPUT_RATE(CBD_PISO_OUTPUT_RATE_3),
        .INPUT_RATES('{CBD_PISO_INPUT_RATE, CBD_PISO_INPUT_RATE}),
        .OUTPUT_RATES('{CBD_PISO_OUTPUT_RATE, CBD_PISO_OUTPUT_RATE_3})
      ) sva_piso_s1 (
        .clk(clk),
        .rst_b(rst_b),
        .zeroize(zeroize_piso | ~cbd_masked_q),
        .mode(eta3_i),
        .valid_i(sha3_piso_dv & cbd_masked_q),
        .hold_o(sva_s1_hold),
        .data_i(sha3_state_o[1][CBD_PISO_INPUT_RATE-1:0]),
        .valid_o(sva_s1_valid),
        .hold_i(piso_hold),
        .data_o(sva_s1_data)
      );
      `ABR_ASSERT(MaskedCbdPisoLockstep_A,
          cbd_masked_q |-> (sva_s1_valid == piso_dv) && (sva_s1_hold == sha3_state_hold), clk, !rst_b)
      `ABR_ASSERT(MaskedCbdS1Equiv_A,
          cbd_m_in_valid |-> (eta3_i ? (piso_s1_data == sva_s1_data) :
                                       (piso_s1_data[CBD_PISO_OUTPUT_RATE-1:0] ==
                                        sva_s1_data[CBD_PISO_OUTPUT_RATE-1:0])), clk, !rst_b)
      `ABR_COVER(MaskedCbdS1Load_C, s1_wr, clk, !rst_b)
      `ABR_COVER(MaskedCbdS1B2Load_C, s1_wr_b2, clk, !rst_b)
      `ABR_COVER(MaskedCbdS1MainSecondBlock_C,
          cbd_masked_q & sha3_piso_dv & ~sha3_state_hold & s1_loaded_q, clk, !rst_b)
`endif
      // Antecedent reachability for the properties above.
      `ABR_COVER(MaskedCbdDone_C, cbd_masked_q & (sampler_mode_i == ABR_CBD_SAMPLER) & sampler_done, clk, !rst_b)
      `ABR_COVER(MaskedCbdEntry_C, $rose(cbd_masked_q), clk, !rst_b)
      `ABR_COVER(MaskedCbdExit_C, $fell(cbd_masked_q), clk, !rst_b)
      // Zeroize while the masked Keccak state is live (aborted masked CBD op).
      `ABR_COVER(MaskedCbdLiveAbort_C, zeroize & cbd_masked_q & (|sha3_state_o[1]), clk, !rst_b)
      `ABR_COVER(MaskedCbdConvBackToBack_C, cbd_m_in_valid && $past(cbd_m_in_valid), clk, !rst_b)
      `ABR_COVER(MaskedMuLane_C, mu_lane_valid, clk, !rst_b)
      `ABR_COVER(MaskedCbdEta3Done_C, cbd_masked_q & eta3_i & (sampler_mode_i == ABR_CBD_SAMPLER) & sampler_done, clk, !rst_b)
    end else begin : g_no_masked_cbd
      always_comb cbd_masked_q     = 1'b0;
      always_comb cbd_s1_block_q   = 1'b0;
      always_comb cbd_m_v          = '0;
      always_comb cbd_m_active     = 1'b0;
      always_comb cbd_m_in_valid   = 1'b0;
      always_comb cbd_s0_bits      = '0;
      always_comb cbd_s1_bits      = '0;
      always_comb cbd_m_s0         = '0;
      always_comb cbd_m_s1         = '0;
      always_comb cbd_m_lane_valid = '0;
      always_comb cbd_m_addr_d3    = '0;
      always_comb mu_s0_o          = '0;
      always_comb mu_s1_o          = '0;
    end
  endgenerate

  // --- Arithmetic share splitter ---
  // Splits sampler memory writes into share0 (random) and share1 (data - random mod q).
  // 2-cycle latency; address and write-enable are delayed to align.
  logic [ABR_MEM_DATA_WIDTH-1:0] splitter_share0, splitter_share1;
  logic splitter_mode; // 0 = MLDSA, 1 = MLKEM
  assign splitter_mode = (sampler_mode_i == ABR_CBD_SAMPLER);

  abr_splitter u_splitter (
    .clk     (clk),
    .reset_n (rst_b),
    .zeroize (zeroize),
    .en_i    (splitter_en),
    .mode    (splitter_mode),
    .data_i  (sampler_mem_data_pre),
    .rand_i  (rand_i),
    .share0_o(splitter_share0),
    .share1_o(splitter_share1),
    .ready_o (splitter_ready)
  );

  // Address delay chain to align with splitter output (2-cycle pipeline)
  logic [ABR_MEM_ADDR_WIDTH-1:0] split_addr_d1, split_addr_d2;
  always_ff @(posedge clk or negedge rst_b) begin
    if (!rst_b) begin
      split_addr_d1 <= '0;
      split_addr_d2 <= '0;
    end
    else if (zeroize) begin
      split_addr_d1 <= '0;
      split_addr_d2 <= '0;
    end
    else begin
      split_addr_d1 <= sampler_mem_addr_pre;
      split_addr_d2 <= split_addr_d1;
    end
  end

  // Output mux: masked CBD bank, split path or bypass
  always_comb begin
    if (cbd_m_active) begin
      sampler_mem_dv_o      = cbd_m_v[2];
      sampler_mem_data_o[0] = '0;
      for (int coeff = 0; coeff < COEFF_PER_CLK; coeff++) begin
        sampler_mem_data_o[0][coeff*MLDSA_Q_WIDTH +: MLKEM_Q_WIDTH] = cbd_m_s0[coeff];
      end
      sampler_mem_addr_o    = cbd_m_addr_d3;
    end else if (split_en_i) begin
      sampler_mem_dv_o     = splitter_ready;
      sampler_mem_data_o[0] = splitter_share0;
      sampler_mem_addr_o   = split_addr_d2;
    end else begin
      sampler_mem_dv_o     = sampler_mem_dv_pre;
      sampler_mem_data_o[0] = sampler_mem_data_pre;
      sampler_mem_addr_o   = sampler_mem_addr_pre;
    end
  end

  // share[1] output — present only when masking is enabled.
  generate if (ABR_NUM_NTT > 1) begin : g_sampler_share1_out
    always_comb begin
      if (cbd_m_active) begin
        sampler_mem_data_o[1] = '0;
        for (int coeff = 0; coeff < COEFF_PER_CLK; coeff++) begin
          sampler_mem_data_o[1][coeff*MLDSA_Q_WIDTH +: MLKEM_Q_WIDTH] = cbd_m_s1[coeff];
        end
      end else begin
        sampler_mem_data_o[1] = split_en_i ? splitter_share1 : sampler_mem_data_pre;
      end
    end
  end endgenerate

  `ABR_ASSERT_MUTEX(ERR_SAMPLER_O_MUTEX, {sampler_ntt_dv_o,sampler_mem_dv_o,sampler_state_dv_o}, clk, !rst_b)

  `ABR_ASSERT_NEVER(ERR_SIBMEM_ACCESS, (sib_mem_rd_req_i.rd_wr_en == RW_READ) && |sib_mem_cs, clk, !rst_b)

  // Zeroize must reach every sub-block clear, whatever the sampler mode.
  `ABR_ASSERT(ERR_SAMPLER_ZEROIZE_PROPAGATION,
      zeroize |-> (zeroize_rejb && zeroize_mldsa_rejs && zeroize_mlkem_rejs && zeroize_exp_mask &&
                   zeroize_sib && zeroize_sib_mem && zeroize_sha3 && zeroize_cbd && zeroize_piso),
      clk, !rst_b)

  `ABR_ASSERT_KNOWN(ERR_SAMPLER_FSM_X, sampler_fsm_ps, clk, !rst_b)
  `ABR_ASSERT_KNOWN(ERR_SAMPLER_MODE_X, sampler_mode_i, clk, !rst_b)
  `ABR_ASSERT_KNOWN(ERR_SAMPLER_NTT_DATA_X, sampler_ntt_data_o, clk, !rst_b, sampler_ntt_dv_o)
  `ABR_ASSERT_KNOWN(ERR_SAMPLER_MEM_DATA_X, sampler_mem_data_o[0], clk, !rst_b, sampler_mem_dv_o)
  `ABR_ASSERT_KNOWN(ERR_SAMPLER_STATE_DATA_X, sampler_state_data_o, clk, !rst_b, sampler_state_dv_o)

  // Every ABR_REJ_BOUNDED request must run masked (same-cycle check).
  `ABR_ASSERT_NEVER(ERR_REJB_UNMASKED_ON_MASKED_BUILD,
      sampler_start_i && (sampler_mode_i == ABR_REJ_BOUNDED) && Sha3EnMasking && !sha3_masked_i,
      clk, !rst_b)

  // The eta = 4 bank needs REJB_NUM_SAMPLERS_ETA4 half bytes per cycle to stay
  // demand limited (see docs/AdamsBridge_MLDSA.md, "eta = 4 (ML-DSA-65)").
  // If the PISO were ever left in the eta = 2 mode while eta4 is selected the
  // bank would silently become supply limited and the RejBounded loop length
  // would start tracking the rejection pattern of the secret s1/s2.
  `ABR_ASSERT(ERR_REJB_PISO_MODE_MISMATCH,
      (sampler_mode_i == ABR_REJ_BOUNDED) |->
        (piso_mode == (mldsa_eta4_i ? ABR_REJB4_MODE : ABR_REJB_MODE)),
      clk, !rst_b)

  // The constant-time stall must be sized for the active eta. Loading the
  // category-5 value while eta4 is selected reopens the same leak.
  `ABR_ASSERT(ERR_REJB_HOLD_VAL_MISMATCH,
      (Sha3EnMasking && mldsa_eta4_i) |->
        (rejb_hold_val == $bits(rejb_hold_val)'(REJB_MASKED_KECCAK_HOLD_ETA4)),
      clk, !rst_b)

  // The pad must always be longer than the natural completion, otherwise the
  // activation escapes through the un-padded path and the length becomes secret
  // dependent again. This fires if REJB_ETA4_FIXED_LEN is ever sized too short
  // for the masked Keccak latency it has to cover.
  `ABR_ASSERT(ERR_REJB_ETA4_PAD_UNDERSIZED,
      (mldsa_eta4_i && (sampler_mode_i == ABR_REJ_BOUNDED) && sampler_done)
        |-> rejb_pad_hold,
      clk, !rst_b)

  // The pad exists only for eta = 4. Category 5 must never enter it.
  `ABR_ASSERT_NEVER(ERR_REJB_PAD_AT_ETA2,
      (sampler_fsm_ps == ABR_SAMPLER_PAD) && !mldsa_eta4_i, clk, !rst_b)

`ifndef SYNTHESIS
  //--------------------------------------------------------------------------
  //RejBounded loop-length profiler (simulation only, off unless +abr_rejb_profile
  //is passed). The constant-time argument for RejBounded is a claim about the
  //number of cycles between activation and completion being independent of the
  //secret seed, so it needs to be measurable rather than argued. Enable the
  //plusarg and grep the log for ABR_REJB_LEN; a constant-time build is
  //expected to print the same obs length for every eta = 4 activation (see
  //obs below for the eta = 2 exception).
  //
  //The statistics are binned per eta, because eta=2 and eta=4 legitimately have
  //different modal loop lengths. A test that switches
  //parameter sets mid-run visits both bins, and pooling them would report a
  //spread that reflects the parameter set rather than the secret.
  //
  //Two lengths are reported.
  //  nat = sampler_start_i -> sampler_done. This is the *natural* length of the
  //        sampling loop. A cycle model puts the chance that it differs from
  //        the modal length at about 3.7e-4 per activation at eta = 4 (1.5e-5
  //        of it a third Keccak squeeze, the rest a single cycle) and 5.9e-5
  //        at eta = 2 (a single cycle).
  //  obs = sampler_start_i -> sampler_busy_o falling. This is what the sequencer
  //        and therefore an external observer actually sees, and it is the one
  //        the constant-time claim rests on. ABR_SAMPLER_PAD makes it constant at
  //        eta = 4 whenever the accepts fit in three Keccak states. At eta = 2
  //        there is no pad and obs follows nat.
  //min/max/spread track obs; natmin/natmax/natspread track nat.
  //--------------------------------------------------------------------------
  // synopsys translate_off
  bit         rejb_prof_en;
  int         rejb_prof_cnt;
  int         rejb_prof_nat;
  bit         rejb_prof_active;
  int         rejb_prof_min [0:1];
  int         rejb_prof_max [0:1];
  int         rejb_prof_natmin [0:1];
  int         rejb_prof_natmax [0:1];
  int         rejb_prof_num [0:1];
  bit         rejb_prof_eta4;
  //Write trace: the cycle of the first and last sampler_mem_dv_o beat, and the
  //number of beats, all relative to sampler_start_i. This is the *internal*
  //activity trace. It is not visible outside abr_top - the sequencer only sees
  //sampler_busy_o - but the category-5 constant-time argument rests on it as
  //well, so it is measured rather than assumed. The same cycle model expects
  //rare shifts of one cycle, or about 70 cycles for a third Keccak state; see
  //item (d) of the eta = 4 section in docs/AdamsBridge_MLDSA.md.
  int         rejb_prof_wf;
  int         rejb_prof_wl;
  int         rejb_prof_wn;
  int         rejb_prof_wfmin [0:1];
  int         rejb_prof_wfmax [0:1];
  int         rejb_prof_wlmin [0:1];
  int         rejb_prof_wlmax [0:1];
  int         rejb_prof_wnmin [0:1];
  int         rejb_prof_wnmax [0:1];

  initial begin
    rejb_prof_en  = $test$plusargs("abr_rejb_profile");
    for (int b = 0; b < 2; b++) begin
      rejb_prof_min[b]    = 32'h7fff_ffff;
      rejb_prof_max[b]    = 0;
      rejb_prof_natmin[b] = 32'h7fff_ffff;
      rejb_prof_natmax[b] = 0;
      rejb_prof_num[b]    = 0;
      rejb_prof_wfmin[b]  = 32'h7fff_ffff;
      rejb_prof_wfmax[b]  = 0;
      rejb_prof_wlmin[b]  = 32'h7fff_ffff;
      rejb_prof_wlmax[b]  = 0;
      rejb_prof_wnmin[b]  = 32'h7fff_ffff;
      rejb_prof_wnmax[b]  = 0;
    end
  end

  always @(posedge clk) begin
    if (!rst_b) begin
      rejb_prof_active <= 1'b0;
      rejb_prof_cnt    <= 0;
      rejb_prof_nat    <= 0;
      rejb_prof_wf     <= 0;
      rejb_prof_wl     <= 0;
      rejb_prof_wn     <= 0;
    end else if (zeroize) begin
      //A zeroized activation is aborted, not completed: drop it so its
      //truncated length does not enter the min/max/spread statistics.
      rejb_prof_active <= 1'b0;
    end else if (rejb_prof_en) begin
      if (sampler_start_i && (sampler_mode_i == ABR_REJ_BOUNDED)) begin
        rejb_prof_active <= 1'b1;
        rejb_prof_cnt    <= 0;
        rejb_prof_nat    <= 0;
        rejb_prof_wf     <= 0;
        rejb_prof_wl     <= 0;
        rejb_prof_wn     <= 0;
        rejb_prof_eta4   <= mldsa_eta4_i;
      end else if (rejb_prof_active) begin
        if (sampler_done && (sampler_mode_i == ABR_REJ_BOUNDED)) begin
          rejb_prof_nat <= rejb_prof_cnt;
        end
        if (sampler_mem_dv_o) begin
          if (rejb_prof_wn == 0) rejb_prof_wf <= rejb_prof_cnt;
          rejb_prof_wl <= rejb_prof_cnt;
          rejb_prof_wn <= rejb_prof_wn + 1;
        end
        if (!sampler_busy_o) begin
          rejb_prof_active <= 1'b0;
          rejb_prof_num[rejb_prof_eta4] = rejb_prof_num[rejb_prof_eta4] + 1;
          if (rejb_prof_cnt < rejb_prof_min[rejb_prof_eta4])
            rejb_prof_min[rejb_prof_eta4] = rejb_prof_cnt;
          if (rejb_prof_cnt > rejb_prof_max[rejb_prof_eta4])
            rejb_prof_max[rejb_prof_eta4] = rejb_prof_cnt;
          if (rejb_prof_nat < rejb_prof_natmin[rejb_prof_eta4])
            rejb_prof_natmin[rejb_prof_eta4] = rejb_prof_nat;
          if (rejb_prof_nat > rejb_prof_natmax[rejb_prof_eta4])
            rejb_prof_natmax[rejb_prof_eta4] = rejb_prof_nat;
          $display({"ABR_REJB_LEN eta4=%0d len=%0d nat=%0d n=%0d min=%0d max=%0d ",
                    "spread=%0d natmin=%0d natmax=%0d natspread=%0d"},
                   rejb_prof_eta4, rejb_prof_cnt, rejb_prof_nat,
                   rejb_prof_num[rejb_prof_eta4],
                   rejb_prof_min[rejb_prof_eta4], rejb_prof_max[rejb_prof_eta4],
                   rejb_prof_max[rejb_prof_eta4] - rejb_prof_min[rejb_prof_eta4],
                   rejb_prof_natmin[rejb_prof_eta4], rejb_prof_natmax[rejb_prof_eta4],
                   rejb_prof_natmax[rejb_prof_eta4] - rejb_prof_natmin[rejb_prof_eta4]);
          if (rejb_prof_wf < rejb_prof_wfmin[rejb_prof_eta4])
            rejb_prof_wfmin[rejb_prof_eta4] = rejb_prof_wf;
          if (rejb_prof_wf > rejb_prof_wfmax[rejb_prof_eta4])
            rejb_prof_wfmax[rejb_prof_eta4] = rejb_prof_wf;
          if (rejb_prof_wl < rejb_prof_wlmin[rejb_prof_eta4])
            rejb_prof_wlmin[rejb_prof_eta4] = rejb_prof_wl;
          if (rejb_prof_wl > rejb_prof_wlmax[rejb_prof_eta4])
            rejb_prof_wlmax[rejb_prof_eta4] = rejb_prof_wl;
          if (rejb_prof_wn < rejb_prof_wnmin[rejb_prof_eta4])
            rejb_prof_wnmin[rejb_prof_eta4] = rejb_prof_wn;
          if (rejb_prof_wn > rejb_prof_wnmax[rejb_prof_eta4])
            rejb_prof_wnmax[rejb_prof_eta4] = rejb_prof_wn;
          $display({"ABR_REJB_WTRACE eta4=%0d first=%0d last=%0d beats=%0d ",
                    "firstspread=%0d lastspread=%0d beatspread=%0d"},
                   rejb_prof_eta4, rejb_prof_wf, rejb_prof_wl, rejb_prof_wn,
                   rejb_prof_wfmax[rejb_prof_eta4] - rejb_prof_wfmin[rejb_prof_eta4],
                   rejb_prof_wlmax[rejb_prof_eta4] - rejb_prof_wlmin[rejb_prof_eta4],
                   rejb_prof_wnmax[rejb_prof_eta4] - rejb_prof_wnmin[rejb_prof_eta4]);
        end else begin
          rejb_prof_cnt <= rejb_prof_cnt + 1;
        end
      end
    end
  end
  // synopsys translate_on
`endif

endmodule
