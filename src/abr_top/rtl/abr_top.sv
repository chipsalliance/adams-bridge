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

//Initial top level module
`include "abr_config_defines.svh"
`include "abr_prim_assert.sv"

module abr_top
  import abr_prim_alert_pkg::*;
  import abr_reg_pkg::*;
  import abr_params_pkg::*;
  import abr_ctrl_pkg::*;
  import abr_sampler_pkg::*;
  import abr_sha3_pkg::*;
  import ntt_defines_pkg::*;
  import decompose_defines_pkg::*;
  import compress_defines_pkg::*;
  import decompress_defines_pkg::*;
  `ifdef CALIPTRA
  import kv_defines_pkg::*; 
  `endif
  #(
  //top level params
    parameter bit MASKING_EN = 1,
    parameter bit SHA3_MASKING_EN = 1,
    parameter SRAM_LATENCY = 1, //SRAM read latency in cycles
    parameter AHB_ADDR_WIDTH = 32,
    parameter AHB_DATA_WIDTH = 64,
    parameter CLIENT_DATA_WIDTH = 32
  )
  (
  input logic clk,
  input logic rst_b,

`ifdef RV_FPGA_SCA
  output wire NTT_trigger,
  output wire PWM_trigger,
  output wire PWA_trigger,
  output wire INTT_trigger,
`endif

  //ahb input
  input logic  [AHB_ADDR_WIDTH-1:0] haddr_i,
  input logic  [AHB_DATA_WIDTH-1:0] hwdata_i,
  input logic                       hsel_i,
  input logic                       hwrite_i,
  input logic                       hready_i,
  input logic  [1:0]                htrans_i,
  input logic  [2:0]                hsize_i,

  //ahb output
  output logic                      hresp_o,
  output logic                      hreadyout_o,
  output logic [AHB_DATA_WIDTH-1:0] hrdata_o,

  abr_mem_if.req                  abr_memory_export,

  `ifdef CALIPTRA
  // KV interface
  output kv_read_t [1:0] kv_read,
  input kv_rd_resp_t [1:0] kv_rd_resp,
  output kv_write_t kv_write,
  input kv_wr_resp_t kv_wr_resp,
  //PCR Signing
  input pcr_signing_t pcr_signing_data,
  input logic ocp_lock_in_progress,
  `endif
  //Zeroize the engine if entering debug or scan mode
  input logic debugUnlock_or_scan_mode_switch,

  output logic                      busy_o,

  output logic                      error_intr,
  output logic                      notif_intr


  );

//Signal Declarations
  localparam ABR_NUM_NTT = MASKING_EN ? 2 : 1;
  // Safe array index for share[1] refs in MASKING_EN=0 dead branches (avoids VCS SIOB).
  localparam MASKED_IDX  = MASKING_EN ? 1 : 0;
  logic zeroize_reg;

  abr_sampler_mode_e         sampler_mode;
  logic                      mldsa_eta4;
  logic                      mldsa_gamma2_88;
  logic                      mldsa_gamma1_17;
  logic                      mlkem_eta3;
  logic                      sha3_start;
  logic                      sha3_masked;
  logic                      msg_start;
  logic                      msg_valid;
  logic                      msg_rdy;
  logic [MsgStrbW-1:0]       msg_strobe;
  logic [MsgWidth-1:0]       msg_data;
  logic                      sampler_start;
  logic [ABR_MEM_ADDR_WIDTH-1:0] dest_base_addr;

  logic                        sampler_busy;
  logic                        sampler_state_dv;
  logic [abr_sha3_pkg::StateW-1:0] sampler_state_data;

  logic sampler_mem_dv;
  logic [ABR_MEM_DATA_WIDTH-1:0] sampler_mem_data [ABR_NUM_NTT];
  logic [ABR_MEM_ADDR_WIDTH-1:0] sampler_mem_addr;

  logic [ABR_NUM_NTT-1:0] sampler_ntt_dv, sampler_ntt_dv_f;
  logic [ABR_NUM_NTT-1:0] sampler_ntt_mode;
  logic [ABR_NUM_NTT-1:0] sampler_valid;
  logic [COEFF_PER_CLK-1:0][MLDSA_Q_WIDTH-1:0] sampler_ntt_data;

  abr_ntt_mode_e [ABR_NUM_NTT-1:0] ntt_mode;
  mode_t [ABR_NUM_NTT-1:0] mode;
  logic [ABR_NUM_NTT-1:0] accumulate;
  logic [ABR_NUM_NTT-1:0] ntt_enable;
  logic [ABR_NUM_NTT-1:0] mlkem_mode;
  ntt_mem_addr_t [ABR_NUM_NTT-1:0] ntt_mem_base_addr;
  pwo_mem_addr_t [ABR_NUM_NTT-1:0] pwo_mem_base_addr;

  // Controller outputs — single command set
  abr_ntt_mode_e ntt_mode_ctrl;
  logic ntt_enable_ctrl;
  ntt_mem_addr_t ntt_mem_base_addr_ctrl;
  pwo_mem_addr_t pwo_mem_base_addr_ctrl;
  logic ntt_masking_en_ctrl;
  logic ntt_shuffling_en_ctrl;
  logic split_en;
  // Aggregate recombine enable + mode driven by abr_ctrl.
  logic [1:0][ABR_MEM_DATA_WIDTH-1:0] recombine_share0;
  logic [1:0][ABR_MEM_DATA_WIDTH-1:0] recombine_share1;
  logic [1:0][ABR_MEM_DATA_WIDTH-1:0] recombine_data;
  logic                          recombine_en;
  logic [SRAM_LATENCY:0]         recombine_en_pipe;
  logic [SRAM_LATENCY:0]         share_tap_pipe;       // decaps c == c' or m' decode pass: no recombination for compress
  logic                          recombine_mode;       // 0 = MLDSA, 1 = MLKEM (stable for entire op)
  mem_if_t [ABR_NUM_NTT-1:0] ntt_mem_wr_req;
  logic [ABR_NUM_NTT-1:0][2:0][ABR_MEM_ADDR_WIDTH-1:0] ntt_mem_wr_req_mux;
  mem_if_t [ABR_NUM_NTT-1:0] ntt_mem_rd_req;
  logic [ABR_NUM_NTT-1:0][2:0][ABR_MEM_ADDR_WIDTH-1:0] ntt_mem_rd_req_mux;
  logic [ABR_NUM_NTT-1:0][ABR_MEM_DATA_WIDTH-1:0] ntt_mem_wr_data;
  logic [ABR_NUM_NTT-1:0][2:0][ABR_MEM_DATA_WIDTH-1:0] ntt_mem_wr_data_mux;
  logic [ABR_NUM_NTT-1:0][ABR_MEM_DATA_WIDTH-1:0] ntt_mem_rd_data;
  logic [ABR_NUM_NTT-1:0] ntt_mem_rd_data_valid;
  mem_if_t [ABR_NUM_NTT-1:0] pwm_a_rd_req;
  logic [ABR_NUM_NTT-1:0][2:0][ABR_MEM_ADDR_WIDTH-1:0] pwm_a_rd_req_mux;
  mem_if_t [ABR_NUM_NTT-1:0] pwm_b_rd_req;
  logic [ABR_NUM_NTT-1:0][2:0][ABR_MEM_ADDR_WIDTH-1:0] pwm_b_rd_req_mux;
  logic [ABR_NUM_NTT-1:0][ABR_MEM_DATA_WIDTH-1:0] pwm_a_rd_data;
  logic [ABR_NUM_NTT-1:0][ABR_MEM_DATA_WIDTH-1:0] pwm_b_rd_data;
  logic [ABR_NUM_NTT-1:0] pwm_a_rd_data_valid;
  logic [ABR_NUM_NTT-1:0] pwm_b_rd_data_valid;
  logic [ABR_NUM_NTT-1:0] ntt_busy;
  logic [ABR_NUM_NTT-1:0] ntt_done;
  logic [ABR_NUM_NTT-1:0] ntt_shuffling_en;

  mem_if_t w1_mem_wr_req;
  logic [ABR_MEM_W1_DATA_W-1:0] w1_mem_wr_data;
  mem_if_t w1_mem_rd_req;
  logic [ABR_MEM_W1_DATA_W-1:0] w1_mem_rd_data;

  logic decomp_msg_valid;
  logic [MsgWidth-1:0] decomp_msg_data;

  logic [ABR_MEM_ADDR_WIDTH-1:0] aux_src0_base_addr;
  logic [ABR_MEM_ADDR_WIDTH-1:0] aux_src1_base_addr;
  logic [ABR_MEM_ADDR_WIDTH-1:0] aux_dest_base_addr;

  logic power2round_enable, power2round_done;
  mem_if_t [1:0] pwr2rnd_mem_rd_req;
  logic [1:0][ABR_MEM_DATA_WIDTH-1:0] pwr2rnd_mem_rd_data;
  logic pwr2rnd_mem_rd_data_valid;
  mem_if_t [1:0] pwr2rnd_keymem_if;
  logic [1:0] [ABR_REG_WIDTH-1:0] pwr2rnd_wr_data;
  logic pk_t1_wren;
  logic [7:0][T1_COEFF_W-1:0] pk_t1_wrdata;
  logic [7:0] pk_t1_wr_addr;

  logic decompose_enable, decompose_done;
  mem_if_t decomp_mem_wr_req;
  mem_if_t [1:0] decomp_mem_rd_req;
  logic [ABR_MEM_DATA_WIDTH-1:0] decomp_mem_wr_data;
  logic [1:0][ABR_MEM_DATA_WIDTH-1:0] decomp_mem_rd_data;
  logic decomp_mem_rd_data_valid;
  logic decompose_mode;

  logic skencode_enable, skencode_done;
  mem_if_t skencode_keymem_if;
  logic [ABR_REG_WIDTH-1:0] skencode_wr_data;
  mem_if_t [1:0] skencode_mem_rd_req;
  logic [1:0][ABR_MEM_DATA_WIDTH-1:0] skencode_mem_rd_data;
  logic skencode_mem_rd_data_valid;

  logic skdecode_enable, skdecode_done;
  mem_if_t [1:0] skdecode_keymem_if;
  logic [1:0][ABR_REG_WIDTH-1:0] skdecode_rd_data;
  logic [1:0] skdecode_rd_data_valid;
  mem_if_t [1:0] skdecode_mem_wr_req;
  logic [ABR_NUM_NTT-1:0][ABR_MEM_DATA_WIDTH-1:0] skdecode_mem_wr_data_a;
  logic [ABR_NUM_NTT-1:0][ABR_MEM_DATA_WIDTH-1:0] skdecode_mem_wr_data_b;
  logic skdecode_error;

  logic makehint_enable, makehint_done;
  logic [3:0] mldsa_k;
  logic [3:0] mldsa_l;
  logic [3:0] mldsa_eta;
  logic [7:0] mldsa_omega;
  logic [7:0] mldsa_tau;
  logic makehint_invalid;
  mem_if_t makehint_mem_rd_req;
  logic [ABR_MEM_DATA_WIDTH-1:0] makehint_mem_rd_data;
  logic makehint_mem_rd_data_valid;
  logic makehint_reg_wren;
  logic [3:0][7:0] makehint_reg_wrdata;
  logic [ABR_MEM_ADDR_WIDTH-1:0] makehint_reg_wr_addr;

  logic normcheck_enable;
  logic normcheck_done;
  logic normcheck_invalid;
  mem_if_t normcheck_mem_rd_req;
  logic [ABR_MEM_DATA_WIDTH-1:0] normcheck_mem_rd_data;
  logic normcheck_mem_rd_data_valid;

  logic compress_enable;
  logic compress_done;
  logic compress_compare_failed;
  compress_mode_t compress_mode;
  logic compress_compare_mode;
  logic [2:0] compress_num_poly;
  mem_if_t compress_mem_rd_req;
  logic [ABR_MEM_DATA_WIDTH-1:0] compress_mem_rd_data;
  logic compress_mem_rd_data_valid;
  logic [1:0] compress_api_rw_en;
  logic [ABR_MEM_ADDR_WIDTH-1:0] compress_api_rw_addr;
  logic [ABR_REG_WIDTH-1:0] compress_api_wr_data;
  logic [ABR_REG_WIDTH-1:0] compress_api_rd_data;
  logic compress_api_rd_data_valid;

  logic decompress_enable;
  logic decompress_done;
  decompress_mode_t decompress_mode;
  logic [2:0] decompress_num_poly;
  mem_if_t decompress_mem_wr_req, decompress_mem_wr_req_raw;
  logic [ABR_NUM_NTT-1:0][ABR_MEM_DATA_WIDTH-1:0] decompress_mem_wr_data, decompress_mem_wr_data_raw;
  logic decompress_api_rd_en;
  logic [ABR_MEM_ADDR_WIDTH-1:0] decompress_api_rd_addr;
  logic [1:0][ABR_REG_WIDTH-1:0] decompress_api_rd_data;
  logic decompress_api_rd_data_valid;

  logic sigencode_enable, sigencode_done;
  mem_if_t [1:0] sigencode_mem_rd_req;
  logic [1:0][ABR_MEM_DATA_WIDTH-1:0] sigencode_mem_rd_data;
  logic sigencode_mem_rd_data_valid;
  mem_if_t sigencode_mem_wr_req;
  logic [1:0][3:0][19:0] sigencode_mem_wr_data;
  logic [REG_SIZE-2:0] normcheck_bound;

  logic pkdecode_enable, pkdecode_done;
  mem_if_t [1:0] pkdecode_mem_wr_req;
  logic [1:0][ABR_MEM_DATA_WIDTH-1:0] pkdecode_mem_wr_data;
  logic pkdecode_rd_en;
  logic [7:0] pkdecode_rd_addr;
  logic [7:0][T1_COEFF_W-1:0] pkdecode_rd_data;
  logic pkdecode_rd_data_valid;

  logic sigdecode_z_enable, sigdecode_z_done;
  mem_if_t [1:0] sigdecode_z_mem_wr_req;
  logic [1:0][ABR_MEM_DATA_WIDTH-1:0] sigdecode_z_mem_wr_data;
  mem_if_t sigdecode_z_mem_rd_req;
  logic [1:0][3:0][19:0] sigdecode_z_mem_rd_data;
  logic sigdecode_z_mem_rd_data_valid;

  logic sigdecode_h_enable, sigdecode_h_done;
  logic [SIGNATURE_H_VALID_NUM_BYTES-1:0][7:0] signature_h;
  logic sigdecode_h_invalid;
  mem_if_t sigdecode_h_mem_wr_req;
  logic [ABR_MEM_DATA_WIDTH-1:0] sigdecode_h_mem_wr_data;

  mem_if_t                       sib_mem_rd_req;
  logic [ABR_MEM_DATA_WIDTH-1:0] sib_mem_rd_data;
  logic sib_mem_rd_data_valid;

  logic lfsr_enable;
  abr_lfsr_seed_t lfsr_seed;
  abr_mask_prng_seed_t mask_prng_seed;
  logic [NTT_NUM_RAND_STREAMS-1:0][NTT_RAND_W-1:0] rand_bits;

  // Dedicated masked-Keccak randomness (independent of the NTT masking LFSRs
  // above), produced by the Trivium PRNGs in gen_keccak_prng. Seeds arrive
  // inside lfsr_seed (.keccak); the sequencer always seeds before any masked
  // SHA3 op, so no separate "seeded" gate is tracked here.
  logic [abr_sha3_pkg::StateW/2-1:0] keccak_dom_rand;
  logic [MsgWidth-1:0]               keccak_msg_mask;
  logic                              keccak_aux_rand;

  //gasket to assemble reg requests
  logic abr_reg_dv;
  logic abr_reg_hold;
  logic abr_reg_rd_ack, abr_reg_wr_ack;
  logic [CLIENT_DATA_WIDTH-1:0] abr_reg_rdata;
  logic [AHB_ADDR_WIDTH-1:0]    abr_reg_addr;
  logic [CLIENT_DATA_WIDTH-1:0] abr_reg_wdata;
  logic                         abr_reg_write;

  logic abr_reg_err, abr_reg_read_err, abr_reg_write_err;

  abr_reg__in_t abr_reg_hwif_in;
  abr_reg__out_t abr_reg_hwif_out;

  mem_if_t zeroize_mem;
  logic zeroize_mem_we;
  logic [2:0] zeroize_mem_we_inst;
  logic zeroize_mem_we_w1_inst;
  logic zeroize_mem_re;
  logic [ABR_MEM_ADDR_WIDTH-1:0] zeroize_mem_addr;
    
  //Memory interface decode — [ABR_NUM_NTT-1:0] outermost: [0]=regular, [1]=masked
  logic [ABR_NUM_NTT-1:0][2:1] abr_mem_re;
  logic [ABR_NUM_NTT-1:0][2:1][ABR_MEM_ADDR_WIDTH-4:0] abr_mem_raddr;
  logic [ABR_NUM_NTT-1:0][2:1][ABR_MEM_DATA_WIDTH-1:0] abr_mem_rdata;
  logic [ABR_NUM_NTT-1:0][1:0] abr_mem_re0_bank;
  logic [ABR_NUM_NTT-1:0][1:0][ABR_MEM_ADDR_WIDTH-5:0] abr_mem_raddr0_bank;
  logic [ABR_NUM_NTT-1:0][1:0][ABR_MEM_DATA_WIDTH-1:0] abr_mem_rdata0_bank;
  logic [ABR_NUM_NTT-1:0][2:1] abr_mem_we;
  logic [ABR_NUM_NTT-1:0][2:1][ABR_MEM_ADDR_WIDTH-4:0] abr_mem_waddr;
  logic [ABR_NUM_NTT-1:0][2:1][ABR_MEM_DATA_WIDTH-1:0] abr_mem_wdata;
  logic [ABR_NUM_NTT-1:0][1:0] abr_mem_we0_bank;
  logic [ABR_NUM_NTT-1:0][1:0][ABR_MEM_ADDR_WIDTH-5:0] abr_mem_waddr0_bank;
  logic [ABR_NUM_NTT-1:0][1:0][ABR_MEM_DATA_WIDTH-1:0] abr_mem_wdata0_bank;

  logic [2:1] sampler_mem_we;
  logic [ABR_NUM_NTT-1:0][2:0] ntt_mem_we;
  logic [ABR_NUM_NTT-1:0][2:0] ntt_mem_we_mux;
  logic [ABR_NUM_NTT-1:0][1:0] ntt_mem_we0_bank;
  logic [2:1] decomp_mem_we;
  logic [1:0] sampler_mem_we0_bank;
  logic [1:0] decomp_mem_we0_bank;
  logic [1:0] skdecode_mem_we0_bank;
  logic [1:0] pkdecode_mem_we0_bank;
  logic [1:0] sigdecode_z_mem_we0_bank;
  logic [2:1] sigdecode_h_mem_we;
  logic [1:0] sigdecode_h_mem_we0_bank;
  logic [1:0] decompress_mem_we0_bank;
  logic [2:1] decompress_mem_we;

  logic [ABR_NUM_NTT-1:0][2:0] ntt_mem_re[SRAM_LATENCY:0];
  logic [ABR_NUM_NTT-1:0][2:0] pwo_a_mem_re[SRAM_LATENCY:0];
  logic [ABR_NUM_NTT-1:0][2:0] pwo_b_mem_re[SRAM_LATENCY:0];
  logic [1:0][2:1] decomp_mem_re[SRAM_LATENCY:0];
  logic [2:1] normcheck_mem_re[SRAM_LATENCY:0];
  logic [2:1] compress_mem_re[SRAM_LATENCY:0];
  logic [ABR_NUM_NTT-1:0][1:0] ntt_mem_re0_bank[SRAM_LATENCY:0];
  logic [ABR_NUM_NTT-1:0][1:0] pwo_a_mem_re0_bank[SRAM_LATENCY:0];
  logic [ABR_NUM_NTT-1:0][1:0] pwo_b_mem_re0_bank[SRAM_LATENCY:0];
  logic [1:0][1:0] decomp_mem_re0_bank[SRAM_LATENCY:0];
  logic [1:0] normcheck_mem_re0_bank[SRAM_LATENCY:0];
  logic [1:0] compress_mem_re0_bank[SRAM_LATENCY:0];
  logic [2:1] makehint_mem_re[SRAM_LATENCY:0];
  logic [ABR_NUM_NTT-1:0][2:0] ntt_mem_re_mux;
  logic [ABR_NUM_NTT-1:0][2:0] pwo_a_mem_re_mux;
  logic [ABR_NUM_NTT-1:0][2:0] pwo_b_mem_re_mux;
  logic [ABR_NUM_NTT-1:0][1:0] ntt_mem_re0_bank_mux;
  logic [ABR_NUM_NTT-1:0][1:0] pwo_a_mem_re0_bank_mux;
  logic [ABR_NUM_NTT-1:0][1:0] pwo_b_mem_re0_bank_mux;
  logic [1:0] skencode_mem_re0_bank[SRAM_LATENCY:0];
  logic [1:0] sigencode_mem_re0_bank[SRAM_LATENCY:0];
  logic [1:0] pwr2rnd_mem_re0_bank[SRAM_LATENCY:0];

  logic sib_mem_re[1:0];
  logic [ABR_NUM_NTT-1:0] ntt_sib_rd_detect;
  logic [ABR_NUM_NTT-1:0] ntt_sib_rd_detect_d1;

  //memory interfaces
  abr_sram_if #(.ADDR_W(SK_MEM_BANK_ADDR_W), .DATA_W(SK_MEM_BANK_DATA_W)) sk_bank0_mem_if();
  abr_sram_if #(.ADDR_W(SK_MEM_BANK_ADDR_W), .DATA_W(SK_MEM_BANK_DATA_W)) sk_bank1_mem_if();
  abr_sram_be_if #(.ADDR_W(SIG_Z_MEM_ADDR_W), .DATA_W(SIG_Z_MEM_DATA_W)) sig_z_mem_if();
  abr_sram_be_if #(.ADDR_W(PK_MEM_ADDR_W), .DATA_W(PK_MEM_DATA_W)) pk_mem_if();

  // Arithmetic-share splitter masks come from the masking PRNG (gen_mask_prng);
  // the NTT LFSR streams keep only the shuffling indices.
  localparam int MASK_PRNG_W = abr_sampler_pkg::CBD_MASK_RAND_W; // 576
  logic [MASK_PRNG_W-1:0] mask_prng_rand;
  logic mask_prng_ready;
  logic [1:0][ABR_MEM_DATA_WIDTH-1:0] splitter_rand;
  // Masked ciphertext comparison (decaps c == c'), see g_ct_check. Its interval
  // lanes are shared with the masked message decode (IVAL_RAND_W, word [235:0]);
  // its accumulator uses the CT_EQ_RAND_W bits above them.
  localparam int IVAL_RAND_W = COEFF_PER_CLK*(5*MLKEM_Q_WIDTH-1);
  localparam int CT_EQ_RAND_W = COEFF_PER_CLK + (2*COEFF_PER_CLK-1);
  localparam int CT_RAND_W = IVAL_RAND_W + CT_EQ_RAND_W;
  logic mlkem_ct_check;
  logic [2:0] mlkem_k;
  logic ct_busy, ct_result_valid, ct_eq_s0, ct_eq_s1;
  // Masked message decode (decaps m'), see g_ct_check.
  localparam int DEC_WI_W   = $clog2(MLKEM_N/ABR_REG_WIDTH);
  logic mlkem_decode;
  logic dec_busy, dec_wr_en, dec_done;
  logic [DEC_WI_W-1:0] dec_wr_idx;
  logic [ABR_REG_WIDTH-1:0] dec_wr_s0, dec_wr_s1;
  // Compress interface as seen by abr_ctrl (the decode pass substitutes its writes and done).
  logic ctrl_compress_done;
  logic [1:0] ctrl_compress_api_rw_en;
  logic [ABR_MEM_ADDR_WIDTH-1:0] ctrl_compress_api_rw_addr;
  logic [ABR_REG_WIDTH-1:0] ctrl_compress_api_wr_data;
  // Share-wise m' consumers: share 1 of m' (register), G input select, masked mu.
  localparam int MU_RAND_W = COEFF_PER_CLK*24;
  logic mlkem_msg_s1_rd, mlkem_mu, mlkem_mu_s1_en;
  logic [1:0] mlkem_msg_s1_sel;
  logic [MLKEM_N-1:0] msg_s1_q;
  logic [MsgWidth-1:0] msg_s1_word;
  // Shared G output (K', r): share 1 from the sampler to the controller, and
  // share 1 of r back into the PRF Keccak input.
  logic [511:0] sampler_state_s1;
  logic mlkem_kr_shared;
  logic [MsgWidth-1:0] mlkem_r_s1_data;
  logic mu_wr_en, mu_done;
  logic [ABR_MEM_ADDR_WIDTH-1:0] mu_wr_addr;
  logic [ABR_MEM_DATA_WIDTH-1:0] mu_wr_s0, mu_wr_s1;
  // The masked mu converts on masked CBD lane 0 (message mode) whenever that
  // bank exists (abr_sampler_top MaskedCbd = SHA3 masking with two NTT shares).
  localparam bit MU_ON_CBD = MASKING_EN && SHA3_MASKING_EN;
  logic                                 mu_lane_mode, mu_lane_valid;
  logic [COEFF_PER_CLK-1:0]             mu_lane_b_s0, mu_lane_b_s1;
  logic [COEFF_PER_CLK*MLKEM_Q_WIDTH-1:0] mu_lane_s0, mu_lane_s1;
  logic ctrl_decompress_done;
  logic [ABR_NUM_NTT-1:0][5:0] shuffling_rand;
  for (genvar gi = 0; gi < NTT_NUM_RAND_STREAMS; gi++) begin : gen_rand_assign
    if (gi < ABR_NUM_NTT) begin : gen_shuffle
      assign shuffling_rand[gi] = rand_bits[gi][ABR_MEM_DATA_WIDTH+5:ABR_MEM_DATA_WIDTH];
    end
  end

  abr_ahb_slv_sif #(
    .AHB_ADDR_WIDTH(AHB_ADDR_WIDTH),
    .AHB_DATA_WIDTH(AHB_DATA_WIDTH),
    .CLIENT_DATA_WIDTH(CLIENT_DATA_WIDTH)
)
  mldsa_ahb_slv_inst (
    //AMBA AHB Lite INF
    .hclk(clk),
    .hreset_n(rst_b),
    .haddr_i(haddr_i),
    .hwdata_i(hwdata_i),
    .hsel_i(hsel_i),
    .hwrite_i(hwrite_i),
    .hready_i(hready_i),
    .htrans_i(htrans_i),
    .hsize_i(hsize_i),

    .hresp_o(hresp_o),
    .hreadyout_o(hreadyout_o),
    .hrdata_o(hrdata_o),

    //COMPONENT INF
    .dv(abr_reg_dv),
    .hld(abr_reg_hold),
    .err(abr_reg_err),
    .write(abr_reg_write),
    .wdata(abr_reg_wdata),
    .addr(abr_reg_addr[AHB_ADDR_WIDTH-1:0]),

    .rdata(abr_reg_rdata)
);

always_comb abr_reg_err = (abr_reg_rd_ack & abr_reg_read_err) | (abr_reg_wr_ack & abr_reg_write_err);
always_comb abr_reg_hold = abr_reg_dv & ~(abr_reg_rd_ack | abr_reg_wr_ack);

abr_reg abr_reg_inst (
  .clk(clk),
  .rst(rst_b),

  .s_cpuif_req(abr_reg_dv),
  .s_cpuif_req_is_wr(abr_reg_write),
  .s_cpuif_addr(abr_reg_addr[ABR_REG_ADDR_WIDTH-1:0]),
  .s_cpuif_wr_data(abr_reg_wdata),
  .s_cpuif_wr_biten('1),
  .s_cpuif_req_stall_wr(),
  .s_cpuif_req_stall_rd(),
  .s_cpuif_rd_ack(abr_reg_rd_ack),
  .s_cpuif_rd_err(abr_reg_read_err),
  .s_cpuif_rd_data(abr_reg_rdata),
  .s_cpuif_wr_ack(abr_reg_wr_ack),
  .s_cpuif_wr_err(abr_reg_write_err),

  .hwif_in(abr_reg_hwif_in),
  .hwif_out(abr_reg_hwif_out)
);

abr_ctrl #(
  .SRAM_LATENCY(SRAM_LATENCY),
  .MASKING_EN(MASKING_EN),
  .SHA3_MASKING_EN(SHA3_MASKING_EN)
)
abr_ctrl_inst
(
  .clk(clk),
  .rst_b(rst_b),
  .zeroize(zeroize_reg),

  .sk_bank0_mem_if(sk_bank0_mem_if.req),
  .sk_bank1_mem_if(sk_bank1_mem_if.req),
  .sig_z_mem_if(sig_z_mem_if.req),
  .pk_mem_if(pk_mem_if.req),

`ifdef RV_FPGA_SCA
  .NTT_trigger(NTT_trigger),
  .PWM_trigger(PWM_trigger),
  .PWA_trigger(PWA_trigger),
  .INTT_trigger(INTT_trigger),
`endif

`ifdef CALIPTRA
  .kv_read(kv_read),
  .kv_rd_resp(kv_rd_resp),
  .kv_write(kv_write),
  .kv_wr_resp(kv_wr_resp),
  .pcr_signing_data(pcr_signing_data),
  .ocp_lock_in_progress(ocp_lock_in_progress),
`endif

  //control interface
  .abr_reg_hwif_in_o(abr_reg_hwif_in),
  .abr_reg_hwif_out_i(abr_reg_hwif_out),

  //sampler interface
  .sampler_mode_o(sampler_mode),
  .mldsa_eta4_o(mldsa_eta4),
  .mldsa_gamma2_88_o(mldsa_gamma2_88),
  .mldsa_gamma1_17_o(mldsa_gamma1_17),
  .mlkem_eta3_o(mlkem_eta3),
  .sha3_start_o(sha3_start), //start the sha3 engine
  .sha3_masked_o(sha3_masked), //masking enable signal for the sha3 engine
  .msg_start_o(msg_start), //start a new message
  .msg_valid_o(msg_valid), //msg interface valid
  .msg_rdy_i(msg_rdy),  //msg interface rdy (~hold)
  .msg_strobe_o(msg_strobe), //msg byte enables
  .msg_data_o(msg_data),

  .sampler_start_o(sampler_start),
  .dest_base_addr_o(dest_base_addr),

  .sampler_state_dv_i(sampler_state_dv),
  .sampler_state_data_i(sampler_state_data),
  .sampler_state_s1_i(sampler_state_s1),
  .mlkem_kr_shared_o(mlkem_kr_shared),
  .mlkem_r_s1_data_o(mlkem_r_s1_data),
  .sampler_busy_i(sampler_busy),

  //ntt interface — single command set from controller
  .ntt_enable_o(ntt_enable_ctrl),
  .ntt_mode_o(ntt_mode_ctrl),
  .ntt_mem_base_addr_o(ntt_mem_base_addr_ctrl),
  .pwo_mem_base_addr_o(pwo_mem_base_addr_ctrl),
  .ntt_masking_en_o(ntt_masking_en_ctrl),
  .ntt_shuffling_en_o(ntt_shuffling_en_ctrl),
  .ntt_busy_i(ntt_busy[0]),

  //aux interface
  .aux_src0_base_addr_o(aux_src0_base_addr),
  .aux_src1_base_addr_o(aux_src1_base_addr),
  .aux_dest_base_addr_o(aux_dest_base_addr),

  .split_en_o(split_en),
  .recombine_en_o(recombine_en),
  .recombine_mode_o(recombine_mode),

  .power2round_enable_o(power2round_enable),
  .pwr2rnd_keymem_if_i(pwr2rnd_keymem_if),
  .pwr2rnd_wr_data_i(pwr2rnd_wr_data),
  .pk_t1_wren_i(pk_t1_wren),
  .pk_t1_wr_addr_i(pk_t1_wr_addr),
  .pk_t1_wrdata_i(pk_t1_wrdata),
  .power2round_done_i(power2round_done),
  
  .decompose_enable_o(decompose_enable),
  .decompose_mode_o(decompose_mode),
  .decompose_done_i(decompose_done),

  .skdecode_enable_o(skdecode_enable),
  .skdecode_keymem_if_i(skdecode_keymem_if),
  .skdecode_rd_data_o(skdecode_rd_data),
  .skdecode_rd_data_valid_o(skdecode_rd_data_valid),
  .skdecode_done_i(skdecode_done),
  .skdecode_error_i(skdecode_error),

  .skencode_enable_o(skencode_enable),
  .skencode_keymem_if_i(skencode_keymem_if),
  .skencode_wr_data_i(skencode_wr_data),
  .skencode_done_i(skencode_done),

  .mldsa_k_o(mldsa_k),
  .mldsa_l_o(mldsa_l),
  .mldsa_eta_o(mldsa_eta),
  .mldsa_omega_o(mldsa_omega),
  .mldsa_tau_o(mldsa_tau),
  .normcheck_bound_o(normcheck_bound),
  .makehint_enable_o(makehint_enable),
  .makehint_invalid_i(makehint_invalid),
  .makehint_done_i(makehint_done),
  .makehint_reg_wren_i(makehint_reg_wren),
  .makehint_reg_wr_addr_i(makehint_reg_wr_addr),
  .makehint_reg_wrdata_i(makehint_reg_wrdata),

  .normcheck_enable_o(normcheck_enable),
  .normcheck_invalid_i(normcheck_invalid),
  .normcheck_done_i(normcheck_done),

  .sigencode_enable_o(sigencode_enable),
  .sigencode_wr_req_i(sigencode_mem_wr_req),
  .sigencode_wr_data_i(sigencode_mem_wr_data),
  .sigencode_done_i(sigencode_done),

  .pkdecode_enable_o(pkdecode_enable),
  .pkdecode_rd_en_i(pkdecode_rd_en),
  .pkdecode_rd_addr_i(pkdecode_rd_addr),
  .pkdecode_rd_data_o(pkdecode_rd_data),
  .pkdecode_rd_data_valid_o(pkdecode_rd_data_valid),
  .pkdecode_done_i(pkdecode_done),

  .sigdecode_h_enable_o(sigdecode_h_enable),
  .signature_h_o(signature_h),
  .sigdecode_h_invalid_i(sigdecode_h_invalid),
  .sigdecode_h_done_i(sigdecode_h_done),

  .sigdecode_z_enable_o(sigdecode_z_enable),
  .sigdecode_z_rd_req_i(sigdecode_z_mem_rd_req),
  .sigdecode_z_rd_data_o(sigdecode_z_mem_rd_data),
  .sigdecode_z_rd_data_valid_o(sigdecode_z_mem_rd_data_valid),
  .sigdecode_z_done_i(sigdecode_z_done),

  .compress_enable_o(compress_enable),
  .compress_mode_o(compress_mode),
  .compress_num_poly_o(compress_num_poly),
  .compress_compare_mode_o(compress_compare_mode),
  .mlkem_ct_check_o(mlkem_ct_check),
  .mlkem_k_o(mlkem_k),
  .mlkem_ct_result_valid_i(ct_result_valid),
  .mlkem_ct_eq_s0_i(ct_eq_s0),
  .mlkem_ct_eq_s1_i(ct_eq_s1),
  .mlkem_ksel_rand_i(mask_prng_rand[255:0]),
  .mlkem_decode_o(mlkem_decode),
  .mlkem_msg_s1_rd_o(mlkem_msg_s1_rd),
  .mlkem_msg_s1_sel_o(mlkem_msg_s1_sel),
  .mlkem_mu_o(mlkem_mu),
  .mlkem_mu_s1_en_o(mlkem_mu_s1_en),
  .compress_done_i(ctrl_compress_done),
  .compress_compare_failed_i(compress_compare_failed),
  .compress_api_rw_en_i(ctrl_compress_api_rw_en),
  .compress_api_rw_addr_i(ctrl_compress_api_rw_addr),
  .compress_api_wr_data_i(ctrl_compress_api_wr_data),
  .compress_api_rd_data_o(compress_api_rd_data),
  .compress_api_rd_data_valid_o(compress_api_rd_data_valid),

  .decompress_enable_o(decompress_enable),
  .decompress_mode_o(decompress_mode),
  .decompress_num_poly_o(decompress_num_poly),
  .decompress_done_i(ctrl_decompress_done),
  .decompress_api_rd_en_i(decompress_api_rd_en),
  .decompress_api_rd_addr_i(decompress_api_rd_addr),
  .decompress_api_rd_data_o(decompress_api_rd_data),
  .decompress_api_rd_data_valid_o(decompress_api_rd_data_valid),

  .lfsr_enable_o(lfsr_enable),
  .lfsr_seed_o(lfsr_seed),
  .mask_prng_seed_o(mask_prng_seed),

  .busy_o(busy_o),
  .zeroize_mem_o(zeroize_mem),

  .error_intr(error_intr),
  .notif_intr(notif_intr),
  .debugUnlock_or_scan_mode_switch(debugUnlock_or_scan_mode_switch)
);

always_comb zeroize_mem_we = (zeroize_mem.rd_wr_en == RW_WRITE);
always_comb zeroize_mem_we_inst[0] = zeroize_mem_we && (zeroize_mem.addr < ABR_MEM_INST0_DEPTH);
always_comb zeroize_mem_we_inst[1] = zeroize_mem_we && (zeroize_mem.addr < ABR_MEM_INST1_DEPTH);
always_comb zeroize_mem_we_inst[2] = zeroize_mem_we && (zeroize_mem.addr < ABR_MEM_INST2_DEPTH);
always_comb zeroize_mem_we_w1_inst = zeroize_mem_we && (zeroize_mem.addr < ABR_MEM_W1_DEPTH);

//read pulse to clear flopped output after first entry has been zeroized
always_comb zeroize_mem_re = (zeroize_mem_we) && (zeroize_mem.addr == 'd1);
always_comb zeroize_mem_addr = zeroize_mem.addr;

// Number of SHA3 message shares, derived from the top-level masking parameter
// (previously a package parameter).
localparam int Sha3Share = (SHA3_MASKING_EN) ? 2 : 1;
logic [MsgWidth-1:0] msg_data_i[Sha3Share];
generate
  if (SHA3_MASKING_EN) begin : decomp_mask_tie_off
    // Message-share splitter: for masked operations the incoming single-share
    // plaintext is split into two Boolean shares using the Trivium
    // message-mask slice (keccak_msg_mask).
    // Public (unmasked) operations pass through with share1 tied to zero.
    logic [MsgWidth-1:0] msg_plain;
    logic [MsgWidth-1:0] msg_masked;
    assign msg_plain     = decomp_msg_valid ? decomp_msg_data : msg_data;

    abr_prim_xor2 #(
      .Width(MsgWidth)
    ) msg_share_xor (
      .in0_i(msg_plain),
      .in1_i(keccak_msg_mask),
      .out_o(msg_masked)
    );

    // Decaps m': msg_plain is share 0 from the message memory and msg_s1_word
    // share 1. PRF(r, i): msg_plain is share 0 of r and mlkem_r_s1_data share 1.
    // The two share-1 sources are never active together and are zero for every
    // other message; both shares are refreshed with the mask.
    logic [MsgWidth-1:0] msg_s1_in, msg_s1_masked;
    assign msg_s1_in = msg_s1_word ^ mlkem_r_s1_data;
    abr_prim_xor2 #(
      .Width(MsgWidth)
    ) msg_s1_xor (
      .in0_i(msg_s1_in),
      .in1_i(keccak_msg_mask),
      .out_o(msg_s1_masked)
    );

    assign msg_data_i[0] = sha3_masked ? msg_masked : msg_plain;
    assign msg_data_i[1] = sha3_masked ? msg_s1_masked : '0;
  end else begin : decomp_no_mask_gen
    // Unmasked Keccak: the shares of a decaps m' (and of r) are combined here.
    assign msg_data_i[0] = (decomp_msg_valid ? decomp_msg_data : msg_data) ^ msg_s1_word ^ mlkem_r_s1_data;
  end
endgenerate

abr_sampler_top #(
  .SRAM_LATENCY(SRAM_LATENCY),
  .ABR_NUM_NTT(ABR_NUM_NTT),
  .Sha3EnMasking(SHA3_MASKING_EN)
)
sampler_top_inst
(
  .clk(clk),
  .rst_b(rst_b),
  .zeroize(zeroize_reg),

  .sampler_mode_i(sampler_mode),
  .mldsa_eta4_i(mldsa_eta4),
  .gamma1_17_i(mldsa_gamma1_17),
  .eta3_i(mlkem_eta3),
  .mldsa_tau_i(mldsa_tau),
  .sha3_start_i(sha3_start), //start the sha3 engine
  .sha3_masked_i(sha3_masked), //masking enable signal for the sha3 engine
  .msg_start_i(msg_start), //start a new message
  .msg_valid_i(msg_valid | decomp_msg_valid),
  .msg_rdy_o(msg_rdy), 
  .msg_strobe_i(decomp_msg_valid ? '1 : msg_strobe),
  .msg_data_i(msg_data_i), 

  .sib_mem_rd_req_i(sib_mem_rd_req),
  .sib_mem_rd_data_o(sib_mem_rd_data),

  .sampler_start_i(sampler_start),
  .dest_base_addr_i(dest_base_addr),

  .sampler_busy_o(sampler_busy),

  .sampler_ntt_dv_o(sampler_ntt_dv[0]),
  .sampler_ntt_data_o(sampler_ntt_data),

  .sampler_mem_dv_o(sampler_mem_dv),
  .sampler_mem_data_o(sampler_mem_data),
  .sampler_mem_addr_o(sampler_mem_addr),

  .split_en_i(split_en),
  .rand_i(splitter_rand[0]),
  .cbd_rand_i(mask_prng_rand),
  .mu_mode_i(mu_lane_mode),
  .mu_valid_i(mu_lane_valid),
  .mu_b_s0_i(mu_lane_b_s0),
  .mu_b_s1_i(mu_lane_b_s1),
  .mu_s0_o(mu_lane_s0),
  .mu_s1_o(mu_lane_s1),

  // Dedicated masked-Keccak randomness (DOM multipliers). The sequencer always
  // seeds the Trivium PRNGs before issuing a masked SHA3 op, and the registered
  // keystream refreshes every cycle, so randomness is always valid.
  .keccak_rand_valid_i(1'b1),
  .keccak_rand_early_i(1'b1),
  .keccak_rand_data_i(keccak_dom_rand),
  .keccak_rand_aux_i(keccak_aux_rand),

  .sampler_state_dv_o(sampler_state_dv),
  .sampler_state_data_o(sampler_state_data),
  .state_shared_i(mlkem_kr_shared),
  .sampler_state_s1_o(sampler_state_s1)
);

generate if (MASKING_EN) begin : sampler_ntt_dv_mirror
  assign sampler_ntt_dv[1] = sampler_ntt_dv[0];
end endgenerate

// NTT control: controller outputs single command; NTT[0] always gets it,
// NTT[1] mirrors NTT[0] when masking is enabled.
always_comb begin
  ntt_enable[0]        = ntt_enable_ctrl;
  ntt_mode[0]          = ntt_mode_ctrl;
  ntt_mem_base_addr[0] = ntt_mem_base_addr_ctrl;
  pwo_mem_base_addr[0] = pwo_mem_base_addr_ctrl;
  ntt_shuffling_en[0]  = ntt_shuffling_en_ctrl;
end

// NTT[1] mirror — only present when MASKING_EN (else share[1] is out of bounds).
generate if (MASKING_EN) begin : ntt1_ctrl_mirror
  always_comb begin
    ntt_enable[1]        = ntt_masking_en_ctrl ? ntt_enable_ctrl : '0;
    ntt_mode[1]          = ntt_mode_ctrl;
    ntt_mem_base_addr[1] = ntt_mem_base_addr_ctrl;
    pwo_mem_base_addr[1] = pwo_mem_base_addr_ctrl;
    ntt_shuffling_en[1]  = ntt_shuffling_en_ctrl;
  end
end endgenerate

always_ff @(posedge clk or negedge rst_b) begin
  if (!rst_b) begin
    sampler_ntt_dv_f <= 0;
  end
  else if (zeroize_reg) begin
    sampler_ntt_dv_f <= 0;
  end
  else begin
    sampler_ntt_dv_f <= sampler_ntt_dv;
  end
end

generate
  for (genvar g_inst = 0; g_inst < ABR_NUM_NTT; g_inst++) begin : ntt_gen
    //NTT
    //gasket here, create common interfaces?
    always_comb begin
      mode[g_inst] = '0;
      accumulate[g_inst] = '0;
      sampler_valid[g_inst] = 0;
      sampler_ntt_mode[g_inst] = 0;
      mlkem_mode[g_inst] = 0;

      unique case (ntt_mode[g_inst]) inside
        ABR_NTT_NONE: begin
        end
        MLDSA_NTT: begin
          mode[g_inst] = ct;
        end
        MLDSA_INTT: begin
          mode[g_inst] = gs;
        end
        MLDSA_PWM_SMPL: begin
          mode[g_inst] = pwm;
          sampler_valid[g_inst] = sampler_ntt_dv[g_inst];
          sampler_ntt_mode[g_inst] = 1;
        end
        MLDSA_PWM_ACCUM_SMPL: begin
          mode[g_inst] = pwm;
          accumulate[g_inst] = 1;
          sampler_valid[g_inst] = sampler_ntt_dv[g_inst];
          sampler_ntt_mode[g_inst] = 1;
        end
        MLDSA_PWM: begin
          mode[g_inst] = pwm;
          sampler_valid[g_inst] = 1;
        end
        MLDSA_PWM_ACCUM: begin
          mode[g_inst] = pwm;
          accumulate[g_inst] = 1;
          sampler_valid[g_inst] = 1;
        end
        MLDSA_PWA: begin
          mode[g_inst] = pwa;
          sampler_valid[g_inst] = 1;
        end
        MLDSA_PWS: begin
          mode[g_inst] = pws;
          sampler_valid[g_inst] = 1;
        end
        MLKEM_NTT: begin
          mode[g_inst] = ct;
          mlkem_mode[g_inst] = 1;
        end
        MLKEM_INTT: begin
          mode[g_inst] = gs;
          mlkem_mode[g_inst] = 1;
        end
        MLKEM_PWM_SMPL: begin
          mode[g_inst] = pairwm;
          sampler_valid[g_inst] = sampler_ntt_dv[g_inst];
          sampler_ntt_mode[g_inst] = 1;
          mlkem_mode[g_inst] = 1;
        end
        MLKEM_PWM_ACCUM_SMPL: begin
          mode[g_inst] = pairwm;
          accumulate[g_inst] = 1;
          sampler_valid[g_inst] = sampler_ntt_dv[g_inst];
          sampler_ntt_mode[g_inst] = 1;
          mlkem_mode[g_inst] = 1;
        end
        MLKEM_PWM: begin
          mode[g_inst] = pairwm;
          sampler_valid[g_inst] = 1;
          mlkem_mode[g_inst] = 1;
        end
        MLKEM_PWM_ACCUM: begin
          mode[g_inst] = pairwm;
          accumulate[g_inst] = 1;
          sampler_valid[g_inst] = 1;
          mlkem_mode[g_inst] = 1;
        end
        MLKEM_PWA: begin
          mode[g_inst] = pwa;
          sampler_valid[g_inst] = 1;
          mlkem_mode[g_inst] = 1;
        end
        MLKEM_PWS: begin
          mode[g_inst] = pws;
          sampler_valid[g_inst] = 1;
          mlkem_mode[g_inst] = 1;
        end
        default: begin
        end
      endcase
      
      
    end

  ntt_top #(
    .SRAM_LATENCY(SRAM_LATENCY)
  )
  ntt_top_inst (
    .clk(clk),
    .reset_n(rst_b),
    .zeroize(zeroize_reg),

    .mode(mode[g_inst]),
    .ntt_enable(ntt_enable[g_inst]),
    .mlkem(mlkem_mode[g_inst]),
    .ntt_mem_base_addr(ntt_mem_base_addr[g_inst]),
    .pwo_mem_base_addr(pwo_mem_base_addr[g_inst]),
    .accumulate(accumulate[g_inst]),
    .sampler_valid(sampler_valid[g_inst]),
    .shuffle_en(ntt_shuffling_en[g_inst]),
    .random(shuffling_rand[g_inst]),
    //NTT mem IF — zero-extend 96→384 for inputs, truncate 384→96 for outputs
    .mem_wr_req(ntt_mem_wr_req[g_inst]),
    .mem_rd_req(ntt_mem_rd_req[g_inst]),
    .mem_wr_data(ntt_mem_wr_data[g_inst]),
    .mem_rd_data_valid(ntt_mem_rd_data_valid[g_inst]),
    .mem_rd_data(ntt_mem_rd_data[g_inst]),
    //PWM mem IF
    .pwm_a_rd_req(pwm_a_rd_req[g_inst]),
    .pwm_b_rd_req(pwm_b_rd_req[g_inst]),
    .pwm_a_rd_data_valid(pwm_a_rd_data_valid[g_inst]),
    .pwm_a_rd_data(pwm_a_rd_data[g_inst]),
    .pwm_b_rd_data_valid(pwm_b_rd_data_valid[g_inst]),
    .pwm_b_rd_data(sampler_ntt_mode[g_inst] ? ABR_MEM_DATA_WIDTH'(sampler_ntt_data) : pwm_b_rd_data[g_inst]),
    .ntt_busy(ntt_busy[g_inst]),
    .ntt_done(ntt_done[g_inst])
  );
  end
endgenerate

power2round_top
power2round_inst (
  .clk(clk),
  .reset_n(rst_b),
  .zeroize(zeroize_reg),

  .enable(power2round_enable),
  .done(power2round_done),
  .mldsa_k_i(mldsa_k),

  .src_base_addr(aux_src0_base_addr),
  .mem_a_rd_req(pwr2rnd_mem_rd_req[0]),
  .mem_rd_data_a(pwr2rnd_mem_rd_data[0]),
  .mem_b_rd_req(pwr2rnd_mem_rd_req[1]),
  .mem_rd_data_b(pwr2rnd_mem_rd_data[1]),
  .mem_rd_data_valid(pwr2rnd_mem_rd_data_valid),

  .pk_t1_wren(pk_t1_wren),
  .pk_t1_wr_addr(pk_t1_wr_addr),
  .pk_t1_wrdata(pk_t1_wrdata),

  .skmem_dest_base_addr(aux_dest_base_addr),
  .skmem_a_wr_req(pwr2rnd_keymem_if[0]),
  .skmem_wr_data_a(pwr2rnd_wr_data[0]),
  .skmem_b_wr_req(pwr2rnd_keymem_if[1]),
  .skmem_wr_data_b(pwr2rnd_wr_data[1])
);

decompose
decompose_inst (
  .clk(clk),
  .reset_n(rst_b),
  .zeroize(zeroize_reg),

  .decompose_enable(decompose_enable),
  .mldsa_k_i(mldsa_k),
  .dcmp_mode(decompose_mode),
  .gamma2_88_i(mldsa_gamma2_88),
  .src_base_addr(aux_src0_base_addr),
  .dest_base_addr(aux_dest_base_addr),
  .hint_src_base_addr(aux_src1_base_addr),

  //Output to memory - r0
  .mem_rd_req(decomp_mem_rd_req[0]),
  .mem_wr_req(decomp_mem_wr_req),
  .mem_rd_data_valid(decomp_mem_rd_data_valid),
  .mem_rd_data(decomp_mem_rd_data[0]),
  .mem_wr_data(decomp_mem_wr_data),

  //Output to memory - h (sigDecode)
  .mem_hint_rd_req(decomp_mem_rd_req[1]),
  .mem_hint_rd_data(decomp_mem_rd_data[1]),

  //Output to z mem - z != 0
  .z_mem_wr_req(w1_mem_wr_req),
  .z_neq_z(w1_mem_wr_data),

  //Output of w1_encode - r1
  .w1_o(decomp_msg_data),
  .buffer_en(decomp_msg_valid),

  .decompose_done(decompose_done)
);

skencode
#(
  .MEM_ADDR_WIDTH(ABR_MEM_ADDR_WIDTH)
)
skencode_inst
(
  .clk(clk),
  .reset_n(rst_b),
  .zeroize(zeroize_reg),

  .src_base_addr(aux_src0_base_addr),
  .dest_base_addr(aux_dest_base_addr),

  .skencode_enable(skencode_enable),
  .skencode_done(skencode_done),
  .mldsa_k_i(mldsa_k),
  .mldsa_l_i(mldsa_l),
  .mldsa_eta_i(mldsa_eta),

  .keymem_a_wr_req(skencode_keymem_if),
  .keymem_a_wr_data(skencode_wr_data),
  .mem_a_rd_req(skencode_mem_rd_req[0]),
  .mem_a_rd_data(skencode_mem_rd_data[0]),
  .mem_b_rd_req(skencode_mem_rd_req[1]),
  .mem_b_rd_data(skencode_mem_rd_data[1]),
  .mem_rd_data_valid(skencode_mem_rd_data_valid)
);

skdecode_top
#(
  .ABR_NUM_NTT(ABR_NUM_NTT)
)
skdecode_inst
(
  .clk(clk),
  .reset_n(rst_b),
  .zeroize(zeroize_reg),

  .skdecode_enable(skdecode_enable),
  .skdecode_done(skdecode_done),

  .mldsa_k_i(mldsa_k),
  .mldsa_l_i(mldsa_l),
  .mldsa_eta_i(mldsa_eta),

  .keymem_src_base_addr(aux_src0_base_addr), 
  .dest_base_addr(aux_dest_base_addr),

  .keymem_rd_req(skdecode_keymem_if),
  .keymem_rd_data(skdecode_rd_data),
  .keymem_rd_data_valid(skdecode_rd_data_valid),

  .mem_a_wr_req(skdecode_mem_wr_req[0]),
  .mem_a_wr_data(skdecode_mem_wr_data_a),
  .mem_b_wr_req(skdecode_mem_wr_req[1]),
  .mem_b_wr_data(skdecode_mem_wr_data_b),

  .split_en_i(split_en),
  .rand_i(splitter_rand[0]),
  .rand_dual_i(splitter_rand[1]),

  .s1_done(),
  .s2_done(),
  .t0_done(),
  .skdecode_error(skdecode_error)
);

makehint #(
  .OMEGA(MLDSA_OMEGA_MAX)
)
makehint_inst
(
  .clk(clk),
  .reset_n(rst_b),
  .zeroize(zeroize_reg),

  .makehint_enable(makehint_enable),
  .makehint_done(makehint_done),

  .omega_i(mldsa_omega),
  .gamma2_88_i(mldsa_gamma2_88),
  .mldsa_k_i(mldsa_k),

  .mem_base_addr(aux_src0_base_addr),

  .mem_rd_req(makehint_mem_rd_req),
  .mem_rd_data_valid(makehint_mem_rd_data_valid),
  .r(makehint_mem_rd_data),

  .reg_wren(makehint_reg_wren),
  .reg_wr_addr(makehint_reg_wr_addr),
  .reg_wrdata(makehint_reg_wrdata),

  .z_rd_req(w1_mem_rd_req),
  .z(w1_mem_rd_data),

  .invalid_h(makehint_invalid)
);

norm_check_top
norm_check_inst
(
  .clk(clk),
  .reset_n(rst_b),
  .zeroize(zeroize_reg),

  .bound_i(normcheck_bound),
  .norm_check_enable(normcheck_enable),

  .randomness(shuffling_rand[0]),

  .norm_check_ready(),
  .norm_check_done(normcheck_done),
  
  .mem_base_addr(aux_src0_base_addr),
  .mem_rd_req(normcheck_mem_rd_req),
  .mem_rd_data_valid(normcheck_mem_rd_data_valid),
  .mem_rd_data(normcheck_mem_rd_data),

  .invalid(normcheck_invalid)

);

sigencode_z_top
sigencode_z_inst
(
  .clk(clk),
  .reset_n(rst_b),
  .zeroize(zeroize_reg),
  
  .sigencode_z_enable(sigencode_enable),
  .sigencode_z_done(sigencode_done),

  .gamma1_17_i(mldsa_gamma1_17),

  .src_base_addr(aux_src0_base_addr),
  .sigmem_dest_base_addr(aux_dest_base_addr),

  .mem_a_rd_req(sigencode_mem_rd_req[0]),
  .mem_a_rd_data(sigencode_mem_rd_data[0]),
  .mem_b_rd_req(sigencode_mem_rd_req[1]),
  .mem_b_rd_data(sigencode_mem_rd_data[1]),
  .mem_rd_data_valid(sigencode_mem_rd_data_valid),
  
  .sigmem_a_wr_req(sigencode_mem_wr_req),
  .sigmem_a_wr_data(sigencode_mem_wr_data[0]),
  .sigmem_b_wr_req(),
  .sigmem_b_wr_data(sigencode_mem_wr_data[1])
);

pkdecode 
#(
  .API_ADDR_WIDTH(8)
)
pkdecode_inst (
  .clk(clk),
  .reset_n(rst_b),
  .zeroize(zeroize_reg),

  .pkdecode_enable(pkdecode_enable),
  .pkdecode_done(pkdecode_done),

  .mldsa_k_i(mldsa_k),

  .dest_base_addr(aux_dest_base_addr),

  .API_rd_en(pkdecode_rd_en),
  .API_rd_address(pkdecode_rd_addr),
  .API_rd_data(pkdecode_rd_data),
  .API_rd_data_valid(pkdecode_rd_data_valid),

  .mem_a_wr_req(pkdecode_mem_wr_req[0]),
  .mem_a_wr_data(pkdecode_mem_wr_data[0]),
  .mem_b_wr_req(pkdecode_mem_wr_req[1]),
  .mem_b_wr_data(pkdecode_mem_wr_data[1])
);

sigdecode_z_top
sigdecode_z_inst (
  .clk(clk),
  .reset_n(rst_b),
  .zeroize(zeroize_reg),

  .sigdecode_z_enable(sigdecode_z_enable),
  .sigdecode_z_done(sigdecode_z_done),

  .gamma1_17_i(mldsa_gamma1_17),
  .mldsa_l_i(mldsa_l),

  .dest_base_addr(aux_dest_base_addr),

  .mem_a_wr_req(sigdecode_z_mem_wr_req[0]),
  .mem_a_wr_data(sigdecode_z_mem_wr_data[0]),
  .mem_b_wr_req(sigdecode_z_mem_wr_req[1]),
  .mem_b_wr_data(sigdecode_z_mem_wr_data[1]),

  .sigmem_rd_req(sigdecode_z_mem_rd_req),
  .sigmem_rd_data(sigdecode_z_mem_rd_data),
  .sigmem_rd_data_valid(sigdecode_z_mem_rd_data_valid)
);

sigdecode_h #(
  .MLDSA_OMEGA(MLDSA_OMEGA_MAX),
  .ENCODED_H_BYTES(SIGNATURE_H_VALID_NUM_BYTES)
)
sigdecode_h_inst (
  .clk(clk),
  .reset_n(rst_b),
  .zeroize(zeroize_reg),

  .omega_i(mldsa_omega),
  .mldsa_k_i(mldsa_k),

  .sigdecode_h_enable(sigdecode_h_enable),
  .sigdecode_h_done(sigdecode_h_done),

  .dest_base_addr(aux_dest_base_addr),

  .encoded_h_i(signature_h),
  .mem_wr_req(sigdecode_h_mem_wr_req),
  .mem_wr_data(sigdecode_h_mem_wr_data),

  .sigdecode_h_error(sigdecode_h_invalid)
);

compress_top #(
  .SRAM_LATENCY(SRAM_LATENCY)
)
compress_top_inst
(
  .clk(clk),
  .reset_n(rst_b),
  .zeroize(zeroize_reg),

  .mode(compress_mode),
  .compare_mode(compress_compare_mode),
  .num_poly(compress_num_poly),
  .src_base_addr(aux_src0_base_addr),
  .dest_base_addr(aux_dest_base_addr),

  .compress_enable(compress_enable),
  .compress_done(compress_done),
  .compare_failed(compress_compare_failed),

  .mem_rd_req(compress_mem_rd_req),
  .mem_rd_data_valid(compress_mem_rd_data_valid),
  .mem_rd_data(compress_mem_rd_data),

  .api_rw_en(compress_api_rw_en),
  .api_rw_addr(compress_api_rw_addr),
  .api_wr_data(compress_api_wr_data),
  .api_rd_data(compress_api_rd_data),
  .api_rd_data_valid(compress_api_rd_data_valid)
);

decompress_top
#(
  .ABR_NUM_NTT(ABR_NUM_NTT)
)
decompress_top_inst
(
  .clk(clk),
  .reset_n(rst_b),
  .zeroize(zeroize_reg),

  .mode(decompress_mode),
  .num_poly(decompress_num_poly),
  .src_base_addr(aux_src0_base_addr),
  .dest_base_addr(aux_dest_base_addr),

  .decompress_enable(decompress_enable),
  .decompress_done(decompress_done),

  .mem_wr_req(decompress_mem_wr_req_raw),
  .mem_wr_data(decompress_mem_wr_data_raw),

  .split_en_i(split_en),
  .rand_i(splitter_rand[0]),

  .api_rd_en(decompress_api_rd_en),
  .api_rd_addr(decompress_api_rd_addr),
  .api_rd_data(decompress_api_rd_data),
  .api_rd_data_valid(decompress_api_rd_data_valid)
);

for (genvar gi = 0; gi < NTT_NUM_LFSR; gi++) begin : gen_lfsr
  abr_prim_lfsr
  #(
    .LfsrType("FIB_XNOR"),
    .LfsrDw(NTT_LFSR_W),
    .StateOutDw(NTT_LFSR_W)
  ) abr_prim_lfsr_inst
  (
    .clk_i(clk),
    .rst_b(rst_b),
    .seed_en_i(lfsr_enable),
    .seed_i(lfsr_seed.ntt[gi]),
    .lfsr_en_i(1'b1),
    .entropy_i('0),
    .state_o(rand_bits[gi / NTT_LFSRS_PER_STREAM]
                      [(gi % NTT_LFSRS_PER_STREAM)*NTT_LFSR_W +: NTT_LFSR_W])
  );
  `ABR_ASSERT(NttLfsrWidth_A, abr_prim_lfsr_inst.LfsrDw == 64, clk, !rst_b)
  `ABR_ASSERT(NttLfsrSeedLoad_A, lfsr_enable |=>
    rand_bits[gi / NTT_LFSRS_PER_STREAM]
             [(gi % NTT_LFSRS_PER_STREAM)*NTT_LFSR_W +: NTT_LFSR_W] ==
    $past(lfsr_seed.ntt[gi]), clk, !rst_b)
end

// Masking PRNG for the arithmetic-share splitters (sampler, skdecode,
// decompress): Trivium unrolled MASK_PRNG_W steps per cycle, so every cycle
// delivers MASK_PRNG_W fresh keystream bits. Re-seeded together with the
// LFSRs on every ABR_UOP_LFSR; key/IV from LFSR-seed pass 2. lfsr_enable is
// the shared seeds-valid pulse: the key/IV are latched on the same pass-2 beat
// as the Keccak PRNG seeds, so a dedicated enable would fire on the same cycle.
// Slices: [95:0] -> sampler, decompress and skdecode share a;
//         [191:96] -> skdecode share b;
//         [575:0] -> masked CBD bank in the sampler (exclusive with all splitters);
//         low bits -> masked ciphertext comparison and message decode,
//         [MU_RAND_W-1:0] (= [95:0]) -> masked mu, [255:0] -> key selector;
//         each exclusive with every other consumer (MaskPrng*Exclusive_A).
generate
  if (MASKING_EN) begin : gen_mask_prng
    abr_mlkem_mask_prng #(
      .OUT_W(MASK_PRNG_W),
      .OUT_REG(1'b1)
    ) mask_prng_inst (
      .clk_i(clk),
      .rst_b(rst_b),
      .zeroize_i(zeroize_reg),
      .seed_en_i(lfsr_enable),
      .key_i(mask_prng_seed.key),
      .iv_i(mask_prng_seed.iv),
      .rand_o(mask_prng_rand),
      .ready_o(mask_prng_ready)
    );
    assign splitter_rand[0] = mask_prng_rand[0 +: ABR_MEM_DATA_WIDTH];
    assign splitter_rand[1] = mask_prng_rand[ABR_MEM_DATA_WIDTH +: ABR_MEM_DATA_WIDTH];
    if (MASK_PRNG_W != abr_sampler_pkg::CBD_MASK_RAND_W) begin : gen_cbd_rand_w_check
      $error("MASK_PRNG_W must equal CBD_MASK_RAND_W");
    end

`ifndef SYNTHESIS
    // A splitter consumes the PRNG word of the cycle before its data (registered
    // mask), so the PRNG must be ready in both cycles. Consumers of slice [95:0]
    // must not overlap, or two secrets would share one mask.
    logic split_a_sampler, split_a_decomp, split_a_skdec, split_b_skdec;
    assign split_a_sampler = sampler_top_inst.u_splitter.en_i;
    assign split_a_decomp  = decompress_top_inst.u_splitter.en_i;
    assign split_a_skdec   = skdecode_inst.u_splitter_a.en_i;
    assign split_b_skdec   = skdecode_inst.u_splitter_b.en_i;
    `ABR_ASSERT(MaskPrngReadyOnSplit_A,
      (split_a_sampler | split_a_decomp | split_a_skdec | split_b_skdec) |->
        mask_prng_ready && $past(mask_prng_ready), clk, !rst_b || zeroize_reg)
    `ABR_ASSERT(MaskPrngSliceExclusive_A,
      $onehot0({split_a_sampler, split_a_decomp, split_a_skdec}), clk, !rst_b)
    // The masked CBD bank uses the whole word in the cycles it is enabled; a
    // splitter uses the word of the cycle before en_i. No overlap either way.
    logic cbd_bank_on, cbd_bank_in_valid;
    assign cbd_bank_on       = sampler_top_inst.cbd_masked_q;
    assign cbd_bank_in_valid = sampler_top_inst.cbd_m_in_valid;
    `ABR_ASSERT(MaskPrngCbdExclusive_A,
      (cbd_bank_on || $past(cbd_bank_on)) |->
        !(split_a_sampler | split_a_decomp | split_a_skdec | split_b_skdec), clk, !rst_b)
    // A CBD conversion at t uses r = modq(word(t-1)): the bank was enabled and
    // the PRNG ready in that cycle.
    `ABR_ASSERT(MaskPrngReadyOnCbd_A,
      cbd_bank_in_valid |-> $past(cbd_bank_on) && $past(mask_prng_ready), clk, !rst_b || zeroize_reg)
    `ABR_COVER(MaskPrngCbdUse_C, cbd_bank_in_valid, clk, !rst_b)
    // The masked ciphertext comparison uses the word of every cycle it is busy
    // (rand_i is gated off otherwise). No splitter or CBD conversion may draw on
    // a word it uses, and the PRNG must be running throughout.
    `ABR_ASSERT(MaskPrngCtExclusive_A,
      (ct_busy || $past(ct_busy)) |->
        !(split_a_sampler | split_a_decomp | split_a_skdec | split_b_skdec | cbd_bank_on), clk, !rst_b)
    `ABR_ASSERT(MaskPrngReadyOnCt_A, ct_busy |-> mask_prng_ready, clk, !rst_b || zeroize_reg)
    `ABR_COVER(MaskPrngCtUse_C, ct_busy, clk, !rst_b)
    // Same for the masked message decode.
    `ABR_ASSERT(MaskPrngDecExclusive_A,
      (dec_busy || $past(dec_busy)) |->
        !(split_a_sampler | split_a_decomp | split_a_skdec | split_b_skdec | cbd_bank_on), clk, !rst_b)
    `ABR_ASSERT(MaskPrngReadyOnDec_A, dec_busy |-> mask_prng_ready, clk, !rst_b || zeroize_reg)
    `ABR_COVER(MaskPrngDecUse_C, dec_busy, clk, !rst_b)
    // Same for the masked mu: the rand_modq of masked CBD lane 0 (or the mu's
    // own one without the CBD bank) registers word [95:0] of every cycle the
    // mu pass is active (gated off otherwise).
    logic mu_rand_on;
    assign mu_rand_on = g_msg_shares.mu_inst.mode_i;
    `ABR_ASSERT(MaskPrngMuExclusive_A,
      (mu_rand_on || $past(mu_rand_on)) |->
        !(split_a_sampler | split_a_decomp | split_a_skdec | split_b_skdec | cbd_bank_on | ct_busy | dec_busy),
      clk, !rst_b)
    `ABR_ASSERT(MaskPrngReadyOnMu_A, mu_rand_on |-> mask_prng_ready, clk, !rst_b || zeroize_reg)
    `ABR_COVER(MaskPrngMuUse_C, mu_rand_on, clk, !rst_b)
    // Same for the masked key selection: its DOM AND uses the word [255:0] of
    // the J-write cycle only (z_i is gated off otherwise).
    logic ksel_rand_on;
    assign ksel_rand_on = abr_ctrl_inst.ksel_go;
    `ABR_ASSERT(MaskPrngKselExclusive_A,
      (ksel_rand_on || $past(ksel_rand_on)) |->
        !(split_a_sampler | split_a_decomp | split_a_skdec | split_b_skdec | cbd_bank_on | ct_busy | dec_busy | mu_rand_on),
      clk, !rst_b)
    `ABR_ASSERT(MaskPrngReadyOnKsel_A, ksel_rand_on |-> mask_prng_ready, clk, !rst_b || zeroize_reg)
    `ABR_COVER(MaskPrngKselUse_C, ksel_rand_on, clk, !rst_b)
    // Health checks on the delivered words (false-fire probability <= 2^-91):
    // the word changes every cycle, and the four 24-bit slots of slice [95:0]
    // are never all a one-bit shift of the previous word's slots.
    function automatic logic slots_shifted(input logic [ABR_MEM_DATA_WIDTH-1:0] cur,
                                           input logic [ABR_MEM_DATA_WIDTH-1:0] prev);
      logic up, down;
      up = 1'b1; down = 1'b1;
      for (int k = 0; k < abr_params_pkg::COEFF_PER_CLK; k++) begin
        up   &= (cur[k*abr_params_pkg::REG_SIZE+1 +: abr_params_pkg::REG_SIZE-1] ==
                 prev[k*abr_params_pkg::REG_SIZE +: abr_params_pkg::REG_SIZE-1]);
        down &= (cur[k*abr_params_pkg::REG_SIZE +: abr_params_pkg::REG_SIZE-1] ==
                 prev[k*abr_params_pkg::REG_SIZE+1 +: abr_params_pkg::REG_SIZE-1]);
      end
      return up | down;
    endfunction
    `ABR_ASSERT(MaskPrngFresh_A,
      mask_prng_ready && $past(mask_prng_ready) |->
        mask_prng_rand != $past(mask_prng_rand), clk, !rst_b || zeroize_reg)
    `ABR_ASSERT(MaskPrngNoShift_A,
      mask_prng_ready && $past(mask_prng_ready) |->
        !slots_shifted(splitter_rand[0], $past(splitter_rand[0])), clk, !rst_b || zeroize_reg)
    function automatic logic word_shifted(input logic [MASK_PRNG_W-1:0] cur,
                                          input logic [MASK_PRNG_W-1:0] prev);
      logic up, down;
      up = 1'b1; down = 1'b1;
      for (int k = 0; k < MASK_PRNG_W/abr_params_pkg::REG_SIZE; k++) begin
        up   &= (cur[k*abr_params_pkg::REG_SIZE+1 +: abr_params_pkg::REG_SIZE-1] ==
                 prev[k*abr_params_pkg::REG_SIZE +: abr_params_pkg::REG_SIZE-1]);
        down &= (cur[k*abr_params_pkg::REG_SIZE +: abr_params_pkg::REG_SIZE-1] ==
                 prev[k*abr_params_pkg::REG_SIZE+1 +: abr_params_pkg::REG_SIZE-1]);
      end
      return up | down;
    endfunction
    `ABR_ASSERT(MaskPrngWordNoShift_A,
      mask_prng_ready && $past(mask_prng_ready) |->
        !word_shifted(mask_prng_rand, $past(mask_prng_rand)), clk, !rst_b || zeroize_reg)
`endif
  end else begin : gen_no_mask_prng
    assign mask_prng_rand   = '0;
    assign mask_prng_ready  = 1'b0;
    assign splitter_rand    = '0;
  end
endgenerate

// Dedicated masked-Keccak randomness. Only instantiated when the masked Keccak
// core exists (SHA3_MASKING_EN). KECCAK_PRNG_NUM free-running Trivium stream
// ciphers, each loaded with a full 288-bit state seed from lfsr_seed.keccak on
// lfsr_enable, produce KECCAK_PRNG_OUT_W fresh keystream bits every cycle. The
// keystream is registered and split into disjoint slices:
//   [StateW/2-1:0]          -> DOM multiplier randomness (rand_data_i)
//   [StateW/2]              -> auxiliary bit (rand_aux_i)
//   [StateW/2+1 +: MsgWidth] -> message-share mask
generate
  if (SHA3_MASKING_EN) begin : gen_keccak_prng
    localparam int unsigned KeccakRandUsedW = abr_sha3_pkg::StateW/2 + 1 + MsgWidth;
    // Distinct reset states so the instances never produce identical streams.
    localparam abr_prim_trivium_pkg::trivium_lfsr_seed_t KeccakPrngRstSeed [KECCAK_PRNG_NUM] = '{
      288'h1445b92e_2933abbf_759eff26_cfc0b7ef_dbcbd6a3_2f50e811_740396f6_e1b56309_691bc865,
      288'h524f31ce_84b0f7db_a8476fd5_56e545a9_50449c82_f8d888b8_bd410e67_f2b74aab_c248364d,
      288'hc7eb5a19_296e3105_de3a6aa5_4128e188_ab5469b4_ec728eaa_54b432fc_c33966d7_08576a7c
    };

    logic [KECCAK_PRNG_NUM-1:0][KECCAK_PRNG_OUT_W-1:0] keccak_prng_out;
    logic [KECCAK_RAND_W-1:0]                          keccak_prng_flat;
    logic [KeccakRandUsedW-1:0]                        keccak_rand_q;

    for (genvar gi = 0; gi < KECCAK_PRNG_NUM; gi++) begin : gen_keccak_trivium
      abr_prim_trivium
      #(
        .BiviumVariant(0),
        .OutputWidth(KECCAK_PRNG_OUT_W),
        .StrictLockupProtection(1),
        .SeedType(abr_prim_trivium_pkg::SeedTypeStateFull),
        .RndCnstTriviumLfsrSeed(KeccakPrngRstSeed[gi])
      ) abr_keccak_prng_inst
      (
        .clk_i(clk),
        .rst_b(rst_b),
        .en_i(1'b1),
        .allow_lockup_i(1'b0),
        .seed_en_i(lfsr_enable),
        .seed_done_o(),
        .seed_req_o(),
        .seed_ack_i(1'b1),
        .seed_key_i('0),
        .seed_iv_i('0),
        .seed_state_full_i(lfsr_seed.keccak[gi]),
        .seed_state_partial_i('0),
        .key_o(keccak_prng_out[gi]),
        .err_o()
      );
      // A full-state seed is loaded in the lfsr_enable cycle. A zero seed would
      // be replaced by the reset state (lockup protection), so it is excluded.
      `ABR_ASSERT(KeccakPrngSeedLoad_A,
        lfsr_enable && (|lfsr_seed.keccak[gi]) && !abr_keccak_prng_inst.err_o |=>
        abr_keccak_prng_inst.state_q == $past(lfsr_seed.keccak[gi]), clk, !rst_b)
      // Every instance delivers a new keystream word every cycle after reset.
      `ABR_ASSERT(KeccakPrngFresh_A,
        $past(rst_b) |-> keccak_prng_out[gi] != $past(keccak_prng_out[gi]), clk, !rst_b)
    end

    assign keccak_prng_flat = keccak_prng_out;

    always_ff @(posedge clk or negedge rst_b) begin : keccak_rand_reg
      if (!rst_b) begin
        keccak_rand_q <= '0;
      end else begin
        keccak_rand_q <= keccak_prng_flat[KeccakRandUsedW-1:0];
      end
    end

    assign keccak_dom_rand = keccak_rand_q[abr_sha3_pkg::StateW/2-1:0];
    assign keccak_aux_rand = keccak_rand_q[abr_sha3_pkg::StateW/2];
    assign keccak_msg_mask = keccak_rand_q[abr_sha3_pkg::StateW/2+1 +: MsgWidth];

    `ABR_ASSERT_INIT(KeccakPrngWidth_A, KECCAK_RAND_W >= KeccakRandUsedW)
  end else begin : gen_no_keccak_prng
    assign keccak_dom_rand = '0;
    assign keccak_msg_mask = '0;
    assign keccak_aux_rand = 1'b0;
  end
endgenerate

always_comb begin
  abr_memory_export.w1_mem_we_i = (w1_mem_wr_req.rd_wr_en == RW_WRITE) | zeroize_mem_we_w1_inst;
  abr_memory_export.w1_mem_waddr_i = (w1_mem_wr_req.addr[ABR_MEM_W1_ADDR_W-1:0]) | 
                                       ({ABR_MEM_W1_ADDR_W{zeroize_mem_we_w1_inst}} & zeroize_mem_addr[ABR_MEM_W1_ADDR_W-1:0]);
  abr_memory_export.w1_mem_wdata_i = zeroize_mem_we_w1_inst ? '0 : w1_mem_wr_data;
  abr_memory_export.w1_mem_re_i = w1_mem_rd_req.rd_wr_en == RW_READ;
  abr_memory_export.w1_mem_raddr_i = w1_mem_rd_req.addr[ABR_MEM_W1_ADDR_W-1:0];
  w1_mem_rd_data = abr_memory_export.w1_mem_rdata_o;
end

// During MASKED_NTT_NOSHUF(c), NTT[1] mirrors NTT[0] and needs the same SIB source data.
always_comb begin
  sib_mem_re[0] = (ntt_mem_rd_req[0].rd_wr_en == RW_READ) & (ntt_mem_rd_req[0].addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == 3'b100);
  sib_mem_rd_req.addr = {ABR_MEM_ADDR_WIDTH{sib_mem_re[0]}} & ntt_mem_rd_req[0].addr;
  sib_mem_rd_req.rd_wr_en = sib_mem_re[0] ? RW_READ : RW_IDLE;
  // Detect per-NTT SIB-range reads for valid generation
  for (int unsigned ntt = 0; ntt < ABR_NUM_NTT; ntt++)
    ntt_sib_rd_detect[ntt] = (ntt_mem_rd_req[ntt].rd_wr_en == RW_READ) &
                              (ntt_mem_rd_req[ntt].addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == 3'b100);
end

// Pipeline NTT[1] SIB read detect (1-cycle latency matching SIB memory)
always_ff @(posedge clk or negedge rst_b) begin
  if (!rst_b)
    ntt_sib_rd_detect_d1 <= '0;
  else if (zeroize_reg)
    ntt_sib_rd_detect_d1 <= '0;
  else
    ntt_sib_rd_detect_d1 <= ntt_sib_rd_detect;
end

//NTT Muxes — per-NTT direct assign (no cross-NTT OR)
always_comb begin
  ntt_mem_we_mux = '0;
  ntt_mem_re_mux = '0;
  pwo_a_mem_re_mux = '0;
  pwo_b_mem_re_mux = '0;
  ntt_mem_wr_req_mux  = '0;
  ntt_mem_wr_data_mux = '0;
  ntt_mem_rd_req_mux  = '0;
  pwm_a_rd_req_mux    = '0;
  pwm_b_rd_req_mux    = '0;
  for (int unsigned ntt= 0; ntt < ABR_NUM_NTT; ntt++) begin
    for (int unsigned i = 0; i < 3; i++) begin
      ntt_mem_we[ntt][i] = (ntt_mem_wr_req[ntt].rd_wr_en == RW_WRITE) & (ntt_mem_wr_req[ntt].addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i);
      ntt_mem_re[0][ntt][i] = (ntt_mem_rd_req[ntt].rd_wr_en == RW_READ) & (ntt_mem_rd_req[ntt].addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i);
      pwo_a_mem_re[0][ntt][i] = (pwm_a_rd_req[ntt].rd_wr_en == RW_READ) & (pwm_a_rd_req[ntt].addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i);
      pwo_b_mem_re[0][ntt][i] = (ntt_shuffling_en[ntt] ? ~sampler_ntt_dv_f[ntt] : ~sampler_ntt_dv[ntt]) & (pwm_b_rd_req[ntt].rd_wr_en == RW_READ) & (pwm_b_rd_req[ntt].addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i);

      ntt_mem_we_mux[ntt][i] = ntt_mem_we[ntt][i];
      ntt_mem_re_mux[ntt][i] = ntt_mem_re[0][ntt][i];
      pwo_a_mem_re_mux[ntt][i] = pwo_a_mem_re[0][ntt][i];
      pwo_b_mem_re_mux[ntt][i] = pwo_b_mem_re[0][ntt][i];

      ntt_mem_wr_req_mux[ntt][i]  = ({ABR_MEM_ADDR_WIDTH{ntt_mem_we[ntt][i]}}   & ntt_mem_wr_req[ntt].addr);
      ntt_mem_rd_req_mux[ntt][i]  = ({ABR_MEM_ADDR_WIDTH{ntt_mem_re[0][ntt][i]}}   & ntt_mem_rd_req[ntt].addr);
      pwm_a_rd_req_mux[ntt][i]    = ({ABR_MEM_ADDR_WIDTH{pwo_a_mem_re[0][ntt][i]}} & pwm_a_rd_req[ntt].addr);
      pwm_b_rd_req_mux[ntt][i]    = ({ABR_MEM_ADDR_WIDTH{pwo_b_mem_re[0][ntt][i]}} & pwm_b_rd_req[ntt].addr);

      ntt_mem_wr_data_mux[ntt][i] = ({ABR_MEM_DATA_WIDTH{ntt_mem_we[ntt][i]}}   & ntt_mem_wr_data[ntt]);
    end
  end
end

//Write Muxes — per-NTT: all non-NTT sources fan-out to every NTT index
always_comb begin
  for (int unsigned i = 0; i < 3; i++) begin
    if (i == 0) begin
      for (int unsigned bank = 0; bank < 2; bank++) begin
        sampler_mem_we0_bank[bank] = sampler_mem_dv & (sampler_mem_addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i) & (sampler_mem_addr[0] == bank);
        decomp_mem_we0_bank[bank] = (decomp_mem_wr_req.rd_wr_en == RW_WRITE) & (decomp_mem_wr_req.addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i) & (decomp_mem_wr_req.addr[0] == bank);
        sigdecode_h_mem_we0_bank[bank] = (sigdecode_h_mem_wr_req.rd_wr_en == RW_WRITE) & (sigdecode_h_mem_wr_req.addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i) & (sigdecode_h_mem_wr_req.addr[0] == bank);
        skdecode_mem_we0_bank[bank] = (skdecode_mem_wr_req[bank].rd_wr_en == RW_WRITE);
        pkdecode_mem_we0_bank[bank] = (pkdecode_mem_wr_req[bank].rd_wr_en == RW_WRITE);
        sigdecode_z_mem_we0_bank[bank] = (sigdecode_z_mem_wr_req[bank].rd_wr_en == RW_WRITE);
        decompress_mem_we0_bank[bank] = (decompress_mem_wr_req.rd_wr_en == RW_WRITE) & (decompress_mem_wr_req.addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i) & (decompress_mem_wr_req.addr[0] == bank);

        for (int unsigned ntt = 0; ntt < ABR_NUM_NTT; ntt++) begin
          ntt_mem_we0_bank[ntt][bank] = ntt_mem_we_mux[ntt][i] & (ntt_mem_wr_req_mux[ntt][i][0] == bank);

          abr_mem_we0_bank[ntt][bank] = sampler_mem_we0_bank[bank] | ntt_mem_we0_bank[ntt][bank] | decompress_mem_we0_bank[bank] |
                                       decomp_mem_we0_bank[bank] | skdecode_mem_we0_bank[bank] | pkdecode_mem_we0_bank[bank] |
                                       sigdecode_h_mem_we0_bank[bank] | sigdecode_z_mem_we0_bank[bank] | zeroize_mem_we_inst[0];

          abr_mem_waddr0_bank[ntt][bank] = ({ABR_MEM_ADDR_WIDTH-4{sampler_mem_we0_bank[bank]}}     & sampler_mem_addr[ABR_MEM_ADDR_WIDTH-4:1]) |
                                          ({ABR_MEM_ADDR_WIDTH-4{ntt_mem_we0_bank[ntt][bank]}}    & ntt_mem_wr_req_mux[ntt][0][ABR_MEM_ADDR_WIDTH-4:1]) |
                                          ({ABR_MEM_ADDR_WIDTH-4{decomp_mem_we0_bank[bank]}}      & decomp_mem_wr_req.addr[ABR_MEM_ADDR_WIDTH-4:1]) |
                                          ({ABR_MEM_ADDR_WIDTH-4{decompress_mem_we0_bank[bank]}}  & decompress_mem_wr_req.addr[ABR_MEM_ADDR_WIDTH-4:1]) |
                                          ({ABR_MEM_ADDR_WIDTH-4{sigdecode_h_mem_we0_bank[bank]}} & sigdecode_h_mem_wr_req.addr[ABR_MEM_ADDR_WIDTH-4:1]) |
                                          ({ABR_MEM_ADDR_WIDTH-4{skdecode_mem_we0_bank[bank]}}    & skdecode_mem_wr_req[bank].addr[ABR_MEM_ADDR_WIDTH-4:1]) |
                                          ({ABR_MEM_ADDR_WIDTH-4{pkdecode_mem_we0_bank[bank]}}    & pkdecode_mem_wr_req[bank].addr[ABR_MEM_ADDR_WIDTH-4:1]) |
                                          ({ABR_MEM_ADDR_WIDTH-4{sigdecode_z_mem_we0_bank[bank]}} & sigdecode_z_mem_wr_req[bank].addr[ABR_MEM_ADDR_WIDTH-4:1]) |
                                          ({ABR_MEM_ADDR_WIDTH-4{zeroize_mem_we_inst[0]}} & (zeroize_mem_addr[ABR_MEM_ADDR_WIDTH-5:0]));

          abr_mem_wdata0_bank[ntt][bank] = ({ABR_MEM_DATA_WIDTH{sampler_mem_we0_bank[bank]}}     & sampler_mem_data[ntt]) |
                                          ({ABR_MEM_DATA_WIDTH{ntt_mem_we0_bank[ntt][bank]}}    & ntt_mem_wr_data_mux[ntt][0]) |
                                          ({ABR_MEM_DATA_WIDTH{decomp_mem_we0_bank[bank]}}      & decomp_mem_wr_data) |
                                          ({ABR_MEM_DATA_WIDTH{decompress_mem_we0_bank[bank]}}  & decompress_mem_wr_data[ntt]) |
                                          ({ABR_MEM_DATA_WIDTH{sigdecode_h_mem_we0_bank[bank]}} & sigdecode_h_mem_wr_data) |
                                          ({ABR_MEM_DATA_WIDTH{skdecode_mem_we0_bank[bank]}}    & (bank == 0 ? skdecode_mem_wr_data_a[ntt] : skdecode_mem_wr_data_b[ntt])) |
                                          ({ABR_MEM_DATA_WIDTH{pkdecode_mem_we0_bank[bank]}}    & pkdecode_mem_wr_data[bank]) |
                                          ({ABR_MEM_DATA_WIDTH{sigdecode_z_mem_we0_bank[bank]}} & sigdecode_z_mem_wr_data[bank]);
        end
      end
    end else begin
      sampler_mem_we[i] = sampler_mem_dv & (sampler_mem_addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i);
      decomp_mem_we[i] = (decomp_mem_wr_req.rd_wr_en == RW_WRITE) & (decomp_mem_wr_req.addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i);
      decompress_mem_we[i] = (decompress_mem_wr_req.rd_wr_en == RW_WRITE) & (decompress_mem_wr_req.addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i);
      sigdecode_h_mem_we[i] = (sigdecode_h_mem_wr_req.rd_wr_en == RW_WRITE) & (sigdecode_h_mem_wr_req.addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i);

      for (int unsigned ntt = 0; ntt < ABR_NUM_NTT; ntt++) begin
        abr_mem_we[ntt][i] = sampler_mem_we[i] | ntt_mem_we_mux[ntt][i] | decomp_mem_we[i] | decompress_mem_we[i] | sigdecode_h_mem_we[i] | zeroize_mem_we_inst[i];
        abr_mem_waddr[ntt][i] = ({ABR_MEM_ADDR_WIDTH-3{sampler_mem_we[i]}}           & sampler_mem_addr[ABR_MEM_ADDR_WIDTH-4:0]) |
                               ({ABR_MEM_ADDR_WIDTH-3{ntt_mem_we_mux[ntt][i]}}      & ntt_mem_wr_req_mux[ntt][i][ABR_MEM_ADDR_WIDTH-4:0]) |
                               ({ABR_MEM_ADDR_WIDTH-3{decomp_mem_we[i]}}             & decomp_mem_wr_req.addr[ABR_MEM_ADDR_WIDTH-4:0]) |
                               ({ABR_MEM_ADDR_WIDTH-3{decompress_mem_we[i]}}         & decompress_mem_wr_req.addr[ABR_MEM_ADDR_WIDTH-4:0]) |
                               ({ABR_MEM_ADDR_WIDTH-3{sigdecode_h_mem_we[i]}}        & sigdecode_h_mem_wr_req.addr[ABR_MEM_ADDR_WIDTH-4:0]) |
                               ({ABR_MEM_ADDR_WIDTH-3{zeroize_mem_we_inst[i]}}       & zeroize_mem_addr[ABR_MEM_ADDR_WIDTH-4:0]);
      end
    end
  end
end

//Write Data Muxes — per-NTT
always_comb begin
  for (int unsigned ntt = 0; ntt < ABR_NUM_NTT; ntt++) begin
    for (int unsigned i = 1; i < 3; i++) begin
      abr_mem_wdata[ntt][i] = ({ABR_MEM_DATA_WIDTH{sampler_mem_we[i]}}           & sampler_mem_data[ntt]) |
                              ({ABR_MEM_DATA_WIDTH{ntt_mem_we_mux[ntt][i]}}     & ntt_mem_wr_data_mux[ntt][i]) |
                              ({ABR_MEM_DATA_WIDTH{decomp_mem_we[i]}}            & decomp_mem_wr_data) |
                              ({ABR_MEM_DATA_WIDTH{decompress_mem_we[i]}}        & decompress_mem_wr_data[ntt]) |
                              ({ABR_MEM_DATA_WIDTH{sigdecode_h_mem_we[i]}}       & sigdecode_h_mem_wr_data);
    end
  end
end

//Read Muxes — per-NTT
always_comb begin
  for (int unsigned i = 0; i < 3; i++) begin
    if (i == 0) begin
      for (int unsigned ntt = 0; ntt < ABR_NUM_NTT; ntt++) begin
        ntt_mem_re0_bank_mux[ntt] = '0;
        pwo_a_mem_re0_bank_mux[ntt] = '0;
        pwo_b_mem_re0_bank_mux[ntt] = '0;
      end
      for (int unsigned bank = 0; bank < 2; bank++) begin
        for (int unsigned ntt = 0; ntt < ABR_NUM_NTT; ntt++) begin
          ntt_mem_re0_bank[0][ntt][bank]   = (ntt_mem_rd_req[ntt].rd_wr_en == RW_READ) & (ntt_mem_rd_req[ntt].addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i) & (ntt_mem_rd_req[ntt].addr[0] == bank);
          pwo_a_mem_re0_bank[0][ntt][bank] = (pwm_a_rd_req[ntt].rd_wr_en == RW_READ) & (pwm_a_rd_req[ntt].addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i) & (pwm_a_rd_req[ntt].addr[0] == bank);
          pwo_b_mem_re0_bank[0][ntt][bank] = (ntt_shuffling_en[ntt] ? ~sampler_ntt_dv_f[ntt] : ~sampler_ntt_dv[ntt]) & (pwm_b_rd_req[ntt].rd_wr_en == RW_READ) & (pwm_b_rd_req[ntt].addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i) & (pwm_b_rd_req[ntt].addr[0] == bank);
          ntt_mem_re0_bank_mux[ntt][bank] |= ntt_mem_re0_bank[0][ntt][bank];
          pwo_a_mem_re0_bank_mux[ntt][bank] |= pwo_a_mem_re0_bank[0][ntt][bank];
          pwo_b_mem_re0_bank_mux[ntt][bank] |= pwo_b_mem_re0_bank[0][ntt][bank];
        end
    
        decomp_mem_re0_bank[0][0][bank] = (decomp_mem_rd_req[0].rd_wr_en == RW_READ) & (decomp_mem_rd_req[0].addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i) & (decomp_mem_rd_req[0].addr[0] == bank);
        decomp_mem_re0_bank[0][1][bank] = (decomp_mem_rd_req[1].rd_wr_en == RW_READ) & (decomp_mem_rd_req[1].addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i) & (decomp_mem_rd_req[1].addr[0] == bank);
        normcheck_mem_re0_bank[0][bank] = (normcheck_mem_rd_req.rd_wr_en == RW_READ) & (normcheck_mem_rd_req.addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i) & (normcheck_mem_rd_req.addr[0] == bank);
        compress_mem_re0_bank[0][bank]  = (compress_mem_rd_req.rd_wr_en == RW_READ) & (compress_mem_rd_req.addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i) & (compress_mem_rd_req.addr[0] == bank);
        skencode_mem_re0_bank[0][bank]  = (skencode_mem_rd_req[bank].rd_wr_en == RW_READ);
        sigencode_mem_re0_bank[0][bank] = (sigencode_mem_rd_req[bank].rd_wr_en == RW_READ);
        pwr2rnd_mem_re0_bank[0][bank]   = (pwr2rnd_mem_rd_req[bank].rd_wr_en == RW_READ);

        // NTT[0] reads from regular memory; non-NTT sources also use regular memory
        // During RECOMBINE, NTT[0] pwm_b reads from masked memory — suppress from regular side
        abr_mem_re0_bank[0][bank] = ntt_mem_re0_bank_mux[0][bank] | pwo_a_mem_re0_bank_mux[0][bank] | pwo_b_mem_re0_bank_mux[0][bank] |
                                   decomp_mem_re0_bank[0][0][bank] | decomp_mem_re0_bank[0][1][bank] | 
                                   skencode_mem_re0_bank[0][bank] | normcheck_mem_re0_bank[0][bank] |
                                   sigencode_mem_re0_bank[0][bank] | pwr2rnd_mem_re0_bank[0][bank] |
                                   compress_mem_re0_bank[0][bank];
        abr_mem_raddr0_bank[0][bank] = ({ABR_MEM_ADDR_WIDTH-4{ntt_mem_re0_bank_mux[0][bank]}}   & ntt_mem_rd_req_mux[0][i][ABR_MEM_ADDR_WIDTH-4:1]) |
                                      ({ABR_MEM_ADDR_WIDTH-4{pwo_a_mem_re0_bank_mux[0][bank]}} & pwm_a_rd_req_mux[0][i][ABR_MEM_ADDR_WIDTH-4:1])   |
                                      ({ABR_MEM_ADDR_WIDTH-4{pwo_b_mem_re0_bank_mux[0][bank]}} & pwm_b_rd_req_mux[0][i][ABR_MEM_ADDR_WIDTH-4:1])   |
                                      ({ABR_MEM_ADDR_WIDTH-4{decomp_mem_re0_bank[0][0][bank]}} & decomp_mem_rd_req[0].addr[ABR_MEM_ADDR_WIDTH-4:1]) |
                                      ({ABR_MEM_ADDR_WIDTH-4{decomp_mem_re0_bank[0][1][bank]}} & decomp_mem_rd_req[1].addr[ABR_MEM_ADDR_WIDTH-4:1]) |
                                      ({ABR_MEM_ADDR_WIDTH-4{skencode_mem_re0_bank[0][bank]}}  & skencode_mem_rd_req[bank].addr[ABR_MEM_ADDR_WIDTH-4:1]) |
                                      ({ABR_MEM_ADDR_WIDTH-4{normcheck_mem_re0_bank[0][bank]}} & normcheck_mem_rd_req.addr[ABR_MEM_ADDR_WIDTH-4:1]) |
                                      ({ABR_MEM_ADDR_WIDTH-4{sigencode_mem_re0_bank[0][bank]}} & sigencode_mem_rd_req[bank].addr[ABR_MEM_ADDR_WIDTH-4:1])|
                                      ({ABR_MEM_ADDR_WIDTH-4{pwr2rnd_mem_re0_bank[0][bank]}}   & pwr2rnd_mem_rd_req[bank].addr[ABR_MEM_ADDR_WIDTH-4:1]) |
                                      ({ABR_MEM_ADDR_WIDTH-4{compress_mem_re0_bank[0][bank]}} & compress_mem_rd_req.addr[ABR_MEM_ADDR_WIDTH-4:1]);
      end
    end else begin
      decomp_mem_re[0][0][i] = (decomp_mem_rd_req[0].rd_wr_en == RW_READ) & (decomp_mem_rd_req[0].addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i);
      decomp_mem_re[0][1][i] = (decomp_mem_rd_req[1].rd_wr_en == RW_READ) & (decomp_mem_rd_req[1].addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i);
      normcheck_mem_re[0][i] = (normcheck_mem_rd_req.rd_wr_en == RW_READ) & (normcheck_mem_rd_req.addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i);
      makehint_mem_re[0][i]  = (makehint_mem_rd_req.rd_wr_en == RW_READ)  & (makehint_mem_rd_req.addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i);
      compress_mem_re[0][i]  = (compress_mem_rd_req.rd_wr_en == RW_READ) & (compress_mem_rd_req.addr[ABR_MEM_ADDR_WIDTH-1:ABR_MEM_ADDR_WIDTH-3] == i);

      // NTT[0] reads from regular memory
      // During RECOMBINE, NTT[0] pwm_b reads from masked memory — suppress from regular side
      abr_mem_re[0][i] = ntt_mem_re_mux[0][i] | pwo_a_mem_re_mux[0][i] | pwo_b_mem_re_mux[0][i] |
                        decomp_mem_re[0][0][i] | decomp_mem_re[0][1][i] | 
                        normcheck_mem_re[0][i] | makehint_mem_re[0][i] | compress_mem_re[0][i];
      abr_mem_raddr[0][i] = ({ABR_MEM_ADDR_WIDTH-3{ntt_mem_re_mux[0][i]}}   & ntt_mem_rd_req_mux[0][i][ABR_MEM_ADDR_WIDTH-4:0])   |
                           ({ABR_MEM_ADDR_WIDTH-3{pwo_a_mem_re_mux[0][i]}} & pwm_a_rd_req_mux[0][i][ABR_MEM_ADDR_WIDTH-4:0]) |
                           ({ABR_MEM_ADDR_WIDTH-3{pwo_b_mem_re_mux[0][i]}} & pwm_b_rd_req_mux[0][i][ABR_MEM_ADDR_WIDTH-4:0]) |
                           ({ABR_MEM_ADDR_WIDTH-3{decomp_mem_re[0][0][i]}} & decomp_mem_rd_req[0].addr[ABR_MEM_ADDR_WIDTH-4:0]) |
                           ({ABR_MEM_ADDR_WIDTH-3{decomp_mem_re[0][1][i]}} & decomp_mem_rd_req[1].addr[ABR_MEM_ADDR_WIDTH-4:0]) |
                           ({ABR_MEM_ADDR_WIDTH-3{normcheck_mem_re[0][i]}} & normcheck_mem_rd_req.addr[ABR_MEM_ADDR_WIDTH-4:0]) |
                           ({ABR_MEM_ADDR_WIDTH-3{makehint_mem_re[0][i]}}  & makehint_mem_rd_req.addr[ABR_MEM_ADDR_WIDTH-4:0]) |
                           ({ABR_MEM_ADDR_WIDTH-3{compress_mem_re[0][i]}} & compress_mem_rd_req.addr[ABR_MEM_ADDR_WIDTH-4:0]);
      end
  end
end

// NTT[1] masked memory read mux — present only when MASKING_EN.
generate if (MASKING_EN) begin : ntt1_mem_read_mux
  always_comb begin
    for (int unsigned bank = 0; bank < 2; bank++) begin
      // Masked-mem parallel read for share1 fetch on any active fused consumer.
      // For PWS_R, operand1→pwm_b at abr_ctrl (operand-swap convention), so PWS_R
      // also uses pwm_b's request — NOT pwm_a's (which carries an unrelated operand2).
      // recombine_en from abr_ctrl; *_mem_re* steers active consumer (mutex).
      abr_mem_re0_bank[1][bank] = ntt_mem_re0_bank_mux[1][bank] | pwo_a_mem_re0_bank_mux[1][bank] | pwo_b_mem_re0_bank_mux[1][bank] |
                                  (recombine_en & (pwo_b_mem_re0_bank[0][0][bank] |
                                                   normcheck_mem_re0_bank[0][bank] |
                                                   sigencode_mem_re0_bank[0][bank] |
                                                   compress_mem_re0_bank[0][bank]  |
                                                   skencode_mem_re0_bank[0][bank]  |
                                                   decomp_mem_re0_bank[0][0][bank] |
                                                   pwr2rnd_mem_re0_bank[0][bank]));
      abr_mem_raddr0_bank[1][bank] = ({ABR_MEM_ADDR_WIDTH-4{ntt_mem_re0_bank_mux[1][bank]}}   & ntt_mem_rd_req_mux[1][0][ABR_MEM_ADDR_WIDTH-4:1]) |
                                    ({ABR_MEM_ADDR_WIDTH-4{pwo_a_mem_re0_bank_mux[1][bank]}} & pwm_a_rd_req_mux[1][0][ABR_MEM_ADDR_WIDTH-4:1])   |
                                    ({ABR_MEM_ADDR_WIDTH-4{pwo_b_mem_re0_bank_mux[1][bank]}} & pwm_b_rd_req_mux[1][0][ABR_MEM_ADDR_WIDTH-4:1])   |
                                    ({ABR_MEM_ADDR_WIDTH-4{recombine_en & pwo_b_mem_re0_bank[0][0][bank]}} & pwm_b_rd_req_mux[0][0][ABR_MEM_ADDR_WIDTH-4:1]) |
                                    ({ABR_MEM_ADDR_WIDTH-4{recombine_en & normcheck_mem_re0_bank[0][bank]}} & normcheck_mem_rd_req.addr[ABR_MEM_ADDR_WIDTH-4:1]) |
                                    ({ABR_MEM_ADDR_WIDTH-4{recombine_en & sigencode_mem_re0_bank[0][bank]}} & sigencode_mem_rd_req[bank].addr[ABR_MEM_ADDR_WIDTH-4:1]) |
                                    ({ABR_MEM_ADDR_WIDTH-4{recombine_en & compress_mem_re0_bank[0][bank]}}  & compress_mem_rd_req.addr[ABR_MEM_ADDR_WIDTH-4:1])      |
                                    ({ABR_MEM_ADDR_WIDTH-4{recombine_en & skencode_mem_re0_bank[0][bank]}}  & skencode_mem_rd_req[bank].addr[ABR_MEM_ADDR_WIDTH-4:1]) |
                                    ({ABR_MEM_ADDR_WIDTH-4{recombine_en & decomp_mem_re0_bank[0][0][bank]}} & decomp_mem_rd_req[0].addr[ABR_MEM_ADDR_WIDTH-4:1]) |
                                    ({ABR_MEM_ADDR_WIDTH-4{recombine_en & pwr2rnd_mem_re0_bank[0][bank]}}   & pwr2rnd_mem_rd_req[bank].addr[ABR_MEM_ADDR_WIDTH-4:1]);
    end
    for (int unsigned i = 1; i < 3; i++) begin
      // Non-banked memories (i=1,2). SIGENCODE/SKENCODE/PWR2RND consume only
      // banked memories; COMPRESS_R and DECOMPOSE_R (port [0]) also span here.
      abr_mem_re[1][i] = ntt_mem_re_mux[1][i] | pwo_a_mem_re_mux[1][i] | pwo_b_mem_re_mux[1][i] |
                          (recombine_en & (pwo_b_mem_re[0][0][i]   |
                                           normcheck_mem_re[0][i]  |
                                           compress_mem_re[0][i]   |
                                           decomp_mem_re[0][0][i]));
      abr_mem_raddr[1][i] = ({ABR_MEM_ADDR_WIDTH-3{ntt_mem_re_mux[1][i]}}   & ntt_mem_rd_req_mux[1][i][ABR_MEM_ADDR_WIDTH-4:0])   |
                           ({ABR_MEM_ADDR_WIDTH-3{pwo_a_mem_re_mux[1][i]}} & pwm_a_rd_req_mux[1][i][ABR_MEM_ADDR_WIDTH-4:0]) |
                           ({ABR_MEM_ADDR_WIDTH-3{pwo_b_mem_re_mux[1][i]}} & pwm_b_rd_req_mux[1][i][ABR_MEM_ADDR_WIDTH-4:0]) |
                           ({ABR_MEM_ADDR_WIDTH-3{recombine_en & pwo_b_mem_re[0][0][i]}} & pwm_b_rd_req_mux[0][i][ABR_MEM_ADDR_WIDTH-4:0]) |
                           ({ABR_MEM_ADDR_WIDTH-3{recombine_en & normcheck_mem_re[0][i]}} & normcheck_mem_rd_req.addr[ABR_MEM_ADDR_WIDTH-4:0]) |
                           ({ABR_MEM_ADDR_WIDTH-3{recombine_en & compress_mem_re[0][i]}} & compress_mem_rd_req.addr[ABR_MEM_ADDR_WIDTH-4:0]) |
                           ({ABR_MEM_ADDR_WIDTH-3{recombine_en & decomp_mem_re[0][0][i]}} & decomp_mem_rd_req[0].addr[ABR_MEM_ADDR_WIDTH-4:0]);
    end
  end
end endgenerate

//Pipeline read enables
generate
  for (genvar g_stage = 1; g_stage <= SRAM_LATENCY; g_stage++) begin : read_en_stage
    always_ff @(posedge clk or negedge rst_b) begin : read_en_flops
      if (!rst_b) begin
        ntt_mem_re[g_stage] <= '{default: '0};
        pwo_a_mem_re[g_stage] <= '{default: '0};
        pwo_b_mem_re[g_stage] <= '{default: '0};
        decomp_mem_re[g_stage] <= '{default: '0};
        normcheck_mem_re[g_stage] <= '{default: '0};
        compress_mem_re[g_stage] <= '{default: '0};
        ntt_mem_re0_bank[g_stage] <= '{default: '0};
        pwo_a_mem_re0_bank[g_stage] <= '{default: '0};
        pwo_b_mem_re0_bank[g_stage] <= '{default: '0};
        decomp_mem_re0_bank[g_stage] <= '{default: '0};
        normcheck_mem_re0_bank[g_stage] <= '{default: '0};
        compress_mem_re0_bank[g_stage] <= '{default: '0};
        makehint_mem_re[g_stage] <= '{default: '0};
        skencode_mem_re0_bank[g_stage] <= '{default: '0};
        sigencode_mem_re0_bank[g_stage] <= '{default: '0};
        pwr2rnd_mem_re0_bank[g_stage] <= '{default: '0}; 
      end
      else if (zeroize_reg) begin
        ntt_mem_re[g_stage] <= '{default: '0};
        pwo_a_mem_re[g_stage] <= '{default: '0};
        pwo_b_mem_re[g_stage] <= '{default: '0};
        decomp_mem_re[g_stage] <= '{default: '0};
        normcheck_mem_re[g_stage] <= '{default: '0};
        compress_mem_re[g_stage] <= '{default: '0};
        ntt_mem_re0_bank[g_stage] <= '{default: '0};
        pwo_a_mem_re0_bank[g_stage] <= '{default: '0};
        pwo_b_mem_re0_bank[g_stage] <= '{default: '0};
        decomp_mem_re0_bank[g_stage] <= '{default: '0};
        normcheck_mem_re0_bank[g_stage] <= '{default: '0};
        compress_mem_re0_bank[g_stage] <= '{default: '0};
        makehint_mem_re[g_stage] <= '{default: '0};
        skencode_mem_re0_bank[g_stage] <= '{default: '0};
        sigencode_mem_re0_bank[g_stage] <= '{default: '0};
        pwr2rnd_mem_re0_bank[g_stage] <= '{default: '0}; 
      end
      else begin
        ntt_mem_re[g_stage] <= ntt_mem_re[g_stage-1];
        pwo_a_mem_re[g_stage]<= pwo_a_mem_re[g_stage-1];
        pwo_b_mem_re[g_stage] <= pwo_b_mem_re[g_stage-1];
        decomp_mem_re[g_stage] <= decomp_mem_re[g_stage-1];
        normcheck_mem_re[g_stage] <= normcheck_mem_re[g_stage-1];
        compress_mem_re[g_stage] <= compress_mem_re[g_stage-1];
        ntt_mem_re0_bank[g_stage] <= ntt_mem_re0_bank[g_stage-1];
        pwo_a_mem_re0_bank[g_stage] <= pwo_a_mem_re0_bank[g_stage-1];
        pwo_b_mem_re0_bank[g_stage] <= pwo_b_mem_re0_bank[g_stage-1];
        decomp_mem_re0_bank[g_stage] <= decomp_mem_re0_bank[g_stage-1];
        normcheck_mem_re0_bank[g_stage] <= normcheck_mem_re0_bank[g_stage-1];
        compress_mem_re0_bank[g_stage] <= compress_mem_re0_bank[g_stage-1];
        makehint_mem_re[g_stage] <= makehint_mem_re[g_stage-1];
        skencode_mem_re0_bank[g_stage] <= skencode_mem_re0_bank[g_stage-1];
        sigencode_mem_re0_bank[g_stage] <= sigencode_mem_re0_bank[g_stage-1];
        pwr2rnd_mem_re0_bank[g_stage] <= pwr2rnd_mem_re0_bank[g_stage-1]; 
      end
    end  
  end
endgenerate

generate
  for (genvar g_stage = 1; g_stage <= 1; g_stage++) begin : sib_read_en_stage
    always_ff @(posedge clk or negedge rst_b) begin : sib_read_en_flops
      if (!rst_b) begin
        sib_mem_re[g_stage] <= '0; 
      end
      else if (zeroize_reg) begin
        sib_mem_re[g_stage] <= '0; 
      end
      else begin
        sib_mem_re[g_stage] <= sib_mem_re[g_stage-1]; 
      end
    end  
  end
endgenerate

//Read data muxes — NTT[0] from regular memory, NTT[1] from masked memory
always_comb begin
  ntt_mem_rd_data = 0;
  pwm_a_rd_data = 0;
  pwm_b_rd_data = 0;
  decomp_mem_rd_data = 0;
  normcheck_mem_rd_data = 0;
  compress_mem_rd_data = 0;

  for (int unsigned i = 0; i < 3; i++) begin
    if (i == 0) begin
      for (int unsigned bank = 0; bank < 2; bank++) begin
        for (int unsigned ntt = 0; ntt < ABR_NUM_NTT; ntt++) begin
          ntt_mem_rd_data[ntt] |= ({ABR_MEM_DATA_WIDTH{ntt_mem_re0_bank[SRAM_LATENCY][ntt][bank]}} & abr_mem_rdata0_bank[ntt][bank]);
          pwm_a_rd_data[ntt]   |= ({ABR_MEM_DATA_WIDTH{pwo_a_mem_re0_bank[SRAM_LATENCY][ntt][bank]}} & abr_mem_rdata0_bank[ntt][bank]);
          pwm_b_rd_data[ntt]   |= ({ABR_MEM_DATA_WIDTH{pwo_b_mem_re0_bank[SRAM_LATENCY][ntt][bank]}} & abr_mem_rdata0_bank[ntt][bank]);
        end
        decomp_mem_rd_data[0] |= ({ABR_MEM_DATA_WIDTH{decomp_mem_re0_bank[SRAM_LATENCY][0][bank]}} & abr_mem_rdata0_bank[0][bank]);
        decomp_mem_rd_data[1] |= ({ABR_MEM_DATA_WIDTH{decomp_mem_re0_bank[SRAM_LATENCY][1][bank]}} & abr_mem_rdata0_bank[0][bank]);
        normcheck_mem_rd_data |= ({ABR_MEM_DATA_WIDTH{normcheck_mem_re0_bank[SRAM_LATENCY][bank]}} & abr_mem_rdata0_bank[0][bank]);
        compress_mem_rd_data  |= ({ABR_MEM_DATA_WIDTH{compress_mem_re0_bank[SRAM_LATENCY][bank]}} & abr_mem_rdata0_bank[0][bank]);
      end
    end else begin
      for (int unsigned ntt = 0; ntt < ABR_NUM_NTT; ntt++) begin
        ntt_mem_rd_data[ntt] |= ({ABR_MEM_DATA_WIDTH{ntt_mem_re[SRAM_LATENCY][ntt][i]}} & abr_mem_rdata[ntt][i]);
        pwm_a_rd_data[ntt]   |= ({ABR_MEM_DATA_WIDTH{pwo_a_mem_re[SRAM_LATENCY][ntt][i]}} & abr_mem_rdata[ntt][i]);
        pwm_b_rd_data[ntt]   |= ({ABR_MEM_DATA_WIDTH{pwo_b_mem_re[SRAM_LATENCY][ntt][i]}} & abr_mem_rdata[ntt][i]);
      end
      decomp_mem_rd_data[0] |= ({ABR_MEM_DATA_WIDTH{decomp_mem_re[SRAM_LATENCY][0][i]}} & abr_mem_rdata[0][i]);
      decomp_mem_rd_data[1] |= ({ABR_MEM_DATA_WIDTH{decomp_mem_re[SRAM_LATENCY][1][i]}} & abr_mem_rdata[0][i]);
      normcheck_mem_rd_data |= ({ABR_MEM_DATA_WIDTH{normcheck_mem_re[SRAM_LATENCY][i]}} & abr_mem_rdata[0][i]);
      compress_mem_rd_data  |= ({ABR_MEM_DATA_WIDTH{compress_mem_re[SRAM_LATENCY][i]}} & abr_mem_rdata[0][i]);
    end
  end
  for (int unsigned ntt = 0; ntt < ABR_NUM_NTT; ntt++)
    ntt_mem_rd_data[ntt] |= ({ABR_MEM_DATA_WIDTH{sib_mem_re[1]}} & sib_mem_rd_data);

  // Fused-recombiner override on NTT[0] consumer muxes (PWS_R / NORMCHK_R /
  // COMPRESS_R / DECOMPOSE_R port[0]). Single-issue mutex: only one fires per cycle.
  if (MASKING_EN && recombine_en_pipe[SRAM_LATENCY]) begin
    pwm_b_rd_data[0]      = recombine_data[0] | recombine_data[1];
    normcheck_mem_rd_data = recombine_data[0] | recombine_data[1];
    compress_mem_rd_data  = recombine_data[0] | recombine_data[1];
    decomp_mem_rd_data[0] = recombine_data[0] | recombine_data[1];
  end
  // The decaps ciphertext comparison and message decode are done on the shares
  // (g_ct_check); the compress engine only sequences the pass and gets no data.
  if (MASKING_EN && share_tap_pipe[SRAM_LATENCY]) begin
    compress_mem_rd_data = '0;
  end
end

//======================================================================
// Shared consumer-recombiner. recombine_en/_mode from abr_ctrl, pipelined
// SRAM_LATENCY deep to align with mem-read return. Recombiner is
// combinational (LATENCY=0).
//======================================================================

assign recombine_en_pipe[0] = recombine_en;
assign share_tap_pipe[0]    = MASKING_EN & (mlkem_ct_check | mlkem_decode);

generate
  for (genvar g_stage = 1; g_stage <= SRAM_LATENCY; g_stage++) begin : recombine_en_pipe_gen
    always_ff @(posedge clk or negedge rst_b) begin
      if (!rst_b) begin
        recombine_en_pipe[g_stage] <= 1'b0;
        share_tap_pipe[g_stage]    <= 1'b0;
      end else if (zeroize_reg) begin
        recombine_en_pipe[g_stage] <= 1'b0;
        share_tap_pipe[g_stage]    <= 1'b0;
      end else begin
        recombine_en_pipe[g_stage] <= recombine_en_pipe[g_stage-1];
        share_tap_pipe[g_stage]    <= share_tap_pipe[g_stage-1];
      end
    end
  end
endgenerate

// Per-bank share capture. For PWS_R, operand1 (to-be-recombined) is on pwm_b
// (abr_ctrl operand1→pw_base_addr_b swap). Single-port consumers fire on one
// bank/cycle; the inactive bank sees share0=share1=0 → recombine=0, harmless.
// SIGENCODE_R/SKENCODE_R/PWR2RND_R fire both banks concurrently (port↔bank fixed).
// COMPRESS_R reads of the decaps ciphertext comparison and message decode are
// excluded (share_tap_pipe).
always_comb begin
  for (int unsigned bank = 0; bank < 2; bank++) begin
    recombine_share0[bank] = '0;
    recombine_share1[bank] = '0;
  end
  // Banked memory (i==0): per-bank one-hot source selector OR-reduces the 7
  // fused-consumer read-enables (already mutexed by ERR_MEM_0_*_RD_ACCESS_MUTEX
  // and the recombine-scoped mutex below).
  for (int unsigned bank = 0; bank < 2; bank++) begin
    automatic logic bank_src_sel;
    bank_src_sel = recombine_en_pipe[SRAM_LATENCY] &
                   (pwo_b_mem_re0_bank[SRAM_LATENCY][0][bank] |
                    normcheck_mem_re0_bank[SRAM_LATENCY][bank] |
                    sigencode_mem_re0_bank[SRAM_LATENCY][bank] |
                    (compress_mem_re0_bank[SRAM_LATENCY][bank] & ~share_tap_pipe[SRAM_LATENCY]) |
                    skencode_mem_re0_bank[SRAM_LATENCY][bank]  |
                    decomp_mem_re0_bank[SRAM_LATENCY][0][bank] |
                    pwr2rnd_mem_re0_bank[SRAM_LATENCY][bank]);
    recombine_share0[bank] |= ({ABR_MEM_DATA_WIDTH{bank_src_sel}} & abr_mem_rdata0_bank[0][bank]);
    if (MASKING_EN)
      recombine_share1[bank] |= ({ABR_MEM_DATA_WIDTH{bank_src_sel}} & abr_mem_rdata0_bank[MASKED_IDX][bank]);
  end
  // Non-banked memories (i==1,2): only PWS_R, NORMCHK_R, COMPRESS_R, DECOMPOSE_R
  // contribute (SIGENCODE/SKENCODE/PWR2RND are banked-only). Broadcast to both
  // bank recombiners — the single-port consumer mux below OR-merges harmlessly.
  for (int unsigned i = 1; i < 3; i++) begin
    automatic logic other_src_sel;
    other_src_sel = recombine_en_pipe[SRAM_LATENCY] &
                    (pwo_b_mem_re[SRAM_LATENCY][0][i] |
                     normcheck_mem_re[SRAM_LATENCY][i] |
                     (compress_mem_re[SRAM_LATENCY][i] & ~share_tap_pipe[SRAM_LATENCY]) |
                     decomp_mem_re[SRAM_LATENCY][0][i]);
    for (int unsigned bank = 0; bank < 2; bank++) begin
      recombine_share0[bank] |= ({ABR_MEM_DATA_WIDTH{other_src_sel}} & abr_mem_rdata[0][i]);
      if (MASKING_EN)
        recombine_share1[bank] |= ({ABR_MEM_DATA_WIDTH{other_src_sel}} & abr_mem_rdata[MASKED_IDX][i]);
    end
  end
end

generate if (MASKING_EN) begin : g_recombiner
  // Per-bank dual recombiner — required by dual-port consumers
  // (SIGENCODE_R/SKENCODE_R/PWR2RND_R). Single-port consumers see
  // share0=share1=0 on the inactive bank → output 0, OR-merges harmlessly.
  for (genvar bank = 0; bank < 2; bank++) begin : g_per_bank
    abr_recombiner u_recombiner (
      .mode     (recombine_mode),
      .share0_i (recombine_share0[bank]),
      .share1_i (recombine_share1[bank]),
      .data_o   (recombine_data[bank])
    );
  end
end else begin : g_no_recombiner
  assign recombine_data  = '0;
end endgenerate

// SKENCODE_R / SIGENCODE_R / PWR2RND_R consumer muxes — dual-port: each port
// maps to its own bank's recombiner output. Dormant case falls through to the
// regular-mem path (bit-identical to baseline).
always_comb begin
  skencode_mem_rd_data[0] = (MASKING_EN && recombine_en_pipe[SRAM_LATENCY]) ? recombine_data[0]
                                                                            : abr_mem_rdata0_bank[0][0];
  skencode_mem_rd_data[1] = (MASKING_EN && recombine_en_pipe[SRAM_LATENCY]) ? recombine_data[1]
                                                                            : abr_mem_rdata0_bank[0][1];
end
always_comb makehint_mem_rd_data = abr_mem_rdata[0][2];
always_comb begin
  sigencode_mem_rd_data[0] = (MASKING_EN && recombine_en_pipe[SRAM_LATENCY]) ? recombine_data[0]
                                                                             : abr_mem_rdata0_bank[0][0];
  sigencode_mem_rd_data[1] = (MASKING_EN && recombine_en_pipe[SRAM_LATENCY]) ? recombine_data[1]
                                                                             : abr_mem_rdata0_bank[0][1];
end
always_comb begin
  pwr2rnd_mem_rd_data[0] = (MASKING_EN && recombine_en_pipe[SRAM_LATENCY]) ? recombine_data[0]
                                                                           : abr_mem_rdata0_bank[0][0];
  pwr2rnd_mem_rd_data[1] = (MASKING_EN && recombine_en_pipe[SRAM_LATENCY]) ? recombine_data[1]
                                                                           : abr_mem_rdata0_bank[0][1];
end

//Read data valids
always_comb compress_mem_rd_data_valid = (|compress_mem_re[SRAM_LATENCY]) || (|compress_mem_re0_bank[SRAM_LATENCY]);

//======================================================================
// Masked ciphertext comparison for ML-KEM decapsulation. During the decaps
// COMPRESS_R compare passes (u', v'), the two shares of every beat are tapped
// separately from the regular and masked memories (same read enables as the
// compress consumer) and compared, share-wise, against the public ciphertext
// words the compress engine reads from the API memory. The compress engine
// gets no c' data in these passes (its compare result is unused), and the
// Boolean-shared result is never recombined: it selects K in the abr_ctrl
// masked key selection (gen_ksel).
//======================================================================
generate if (MASKING_EN) begin : g_ct_check
  logic [ABR_MEM_DATA_WIDTH-1:0] ct_share0, ct_share1;
  always_comb begin
    ct_share0 = '0;
    ct_share1 = '0;
    for (int unsigned bank = 0; bank < 2; bank++) begin
      ct_share0 |= ({ABR_MEM_DATA_WIDTH{compress_mem_re0_bank[SRAM_LATENCY][bank]}} & abr_mem_rdata0_bank[0][bank]);
      ct_share1 |= ({ABR_MEM_DATA_WIDTH{compress_mem_re0_bank[SRAM_LATENCY][bank]}} & abr_mem_rdata0_bank[MASKED_IDX][bank]);
    end
    for (int unsigned i = 1; i < 3; i++) begin
      ct_share0 |= ({ABR_MEM_DATA_WIDTH{compress_mem_re[SRAM_LATENCY][i]}} & abr_mem_rdata[0][i]);
      ct_share1 |= ({ABR_MEM_DATA_WIDTH{compress_mem_re[SRAM_LATENCY][i]}} & abr_mem_rdata[MASKED_IDX][i]);
    end
  end

  if (CT_RAND_W > MASK_PRNG_W) begin : gen_ct_rand_w_check
    $error("CT_RAND_W exceeds MASK_PRNG_W");
  end

  // Interval lanes shared by the comparison and the decode (never both busy).
  logic                                 ct_lane_v, dec_lane_v;
  logic [COEFF_PER_CLK*MLKEM_Q_WIDTH-1:0] ct_lane_s0, ct_lane_s1, ct_lane_lo, ct_lane_len;
  logic [COEFF_PER_CLK*MLKEM_Q_WIDTH-1:0] dec_lane_s0, dec_lane_s1;
  logic [MLKEM_Q_WIDTH-1:0]             dec_lane_lo, dec_lane_len;
  logic                                 ct_res_v, dec_res_v;
  logic [COEFF_PER_CLK-1:0]             ct_res_s0, ct_res_s1, dec_res_s0, dec_res_s1;

  abr_mlkem_masked_interval_bank #(
    .Q     (MLKEM_Q),
    .QW    (MLKEM_Q_WIDTH),
    .LANES (COEFF_PER_CLK)
  ) ival_bank_inst (
    .clk_i          (clk),
    .rst_b          (rst_b),
    .zeroize_i      (zeroize_reg),
    .ct_busy_i      (ct_busy),
    .ct_valid_i     (ct_lane_v),
    .ct_s0_i        (ct_lane_s0),
    .ct_s1_i        (ct_lane_s1),
    .ct_lo_i        (ct_lane_lo),
    .ct_len_i       (ct_lane_len),
    .ct_valid_o     (ct_res_v),
    .ct_match_s0_o  (ct_res_s0),
    .ct_match_s1_o  (ct_res_s1),
    .dec_busy_i     (dec_busy),
    .dec_valid_i    (dec_lane_v),
    .dec_s0_i       (dec_lane_s0),
    .dec_s1_i       (dec_lane_s1),
    .dec_lo_i       (dec_lane_lo),
    .dec_len_i      (dec_lane_len),
    .dec_valid_o    (dec_res_v),
    .dec_match_s0_o (dec_res_s0),
    .dec_match_s1_o (dec_res_s1),
    .rand_i         (mask_prng_rand[0 +: IVAL_RAND_W])
  );

  abr_mlkem_masked_ct_check #(
    .Q          (MLKEM_Q),
    .QW         (MLKEM_Q_WIDTH),
    .LANES      (COEFF_PER_CLK),
    .SLOT_W     (REG_SIZE),
    .WORD_W     (ABR_REG_WIDTH),
    .N          (MLKEM_N),
    .MODE_W     ($bits(compress_mode_t)),
    .MODE_DU11  (compress_mode_t'(compress_defines_pkg::compress11)),
    .MODE_DV5   (compress_mode_t'(compress_defines_pkg::compress5)),
    .MODE_DU10  (compress_mode_t'(compress_defines_pkg::compress10)),
    .MODE_DV4   (compress_mode_t'(compress_defines_pkg::compress4)),
    // Share beats arrive one SRAM read ahead of their ciphertext codes; the
    // peak occupancy is SRAM_LATENCY + 4 beats. Three spare entries, 8 at the
    // default latency.
    .FIFO_DEPTH (SRAM_LATENCY + 7)
  ) ct_check_inst (
    .clk_i          (clk),
    .rst_b          (rst_b),
    .zeroize_i      (zeroize_reg),
    .ct_mode_i      (mlkem_ct_check),
    .cmp_enable_i   (compress_enable),
    .cmp_done_i     (compress_done),
    .cmp_mode_i     (compress_mode),
    .k_i            (mlkem_k),
    .share_valid_i  (compress_mem_rd_data_valid),
    .share0_i       (ct_share0),
    .share1_i       (ct_share1),
    .code_valid_i   (compress_api_rd_data_valid),
    .code_i         (compress_api_rd_data),
    .rand_i         (mask_prng_rand[IVAL_RAND_W +: CT_EQ_RAND_W]),
    .lane_valid_o   (ct_lane_v),
    .lane_s0_o      (ct_lane_s0),
    .lane_s1_o      (ct_lane_s1),
    .lane_lo_o      (ct_lane_lo),
    .lane_len_o     (ct_lane_len),
    .lane_valid_i   (ct_res_v),
    .lane_match_s0_i(ct_res_s0),
    .lane_match_s1_i(ct_res_s1),
    .busy_o         (ct_busy),
    .result_valid_o (ct_result_valid),
    .eq_s0_o        (ct_eq_s0),
    .eq_s1_o        (ct_eq_s1)
  );

  // Masked message decode: the shares of w = w_s0 - w_s1 at SU_BASE are tapped
  // from the COMPRESS_R pass; m' leaves as per-share message words.

  abr_mlkem_masked_decode #(
    .Q      (MLKEM_Q),
    .QW     (MLKEM_Q_WIDTH),
    .LANES  (COEFF_PER_CLK),
    .SLOT_W (REG_SIZE),
    .WORD_W (ABR_REG_WIDTH),
    .N      (MLKEM_N)
  ) decode_inst (
    .clk_i         (clk),
    .rst_b         (rst_b),
    .zeroize_i     (zeroize_reg),
    .dec_mode_i    (mlkem_decode),
    .cmp_enable_i  (compress_enable),
    .cmp_done_i    (compress_done),
    .share_valid_i (compress_mem_rd_data_valid),
    .share0_i      (ct_share0),
    .share1_i      (ct_share1),
    .lane_valid_o  (dec_lane_v),
    .lane_s0_o     (dec_lane_s0),
    .lane_s1_o     (dec_lane_s1),
    .lane_lo_o     (dec_lane_lo),
    .lane_len_o    (dec_lane_len),
    .lane_valid_i  (dec_res_v),
    .lane_match_s0_i(dec_res_s0),
    .lane_match_s1_i(dec_res_s1),
    .busy_o        (dec_busy),
    .wr_en_o       (dec_wr_en),
    .wr_idx_o      (dec_wr_idx),
    .wr_s0_o       (dec_wr_s0),
    .wr_s1_o       (dec_wr_s1),
    .done_o        (dec_done)
  );

`ifndef SYNTHESIS
  // Every decaps message compression is the masked decode.
  `ABR_ASSERT(MlkemDecObserved_A,
    compress_enable && (compress_mode == compress_mode_t'(compress_defines_pkg::compress1)) &&
      abr_ctrl_inst.mlkem_decaps_process |-> mlkem_decode,
    clk, !rst_b || zeroize_reg)
  // The masked comparison and the decode never overlap (shared randomness, taps
  // and interval lanes).
  `ABR_ASSERT(MlkemCtDecExclusive_A, !(ct_busy && dec_busy), clk, !rst_b || zeroize_reg)
  // The comparison gets a fresh word (lanes and accumulator) in every busy
  // cycle (false-fire probability 2^-247 per cycle).
  logic [CT_RAND_W-1:0] sva_ct_rnd;
  assign sva_ct_rnd = {ct_check_inst.rnd, ival_bank_inst.rnd};
  `ABR_ASSERT(MlkemCtRandFresh_A, ct_busy && $past(ct_busy) |-> (sva_ct_rnd != $past(sva_ct_rnd)),
    clk, !rst_b || zeroize_reg)
  // m' is complete before it is read (G input, mu).
  `ABR_ASSERT(MlkemDecBeforeMsgRead_A,
    (abr_ctrl_inst.sampler_src == MLKEM_MSG_ID) && abr_ctrl_inst.sampler_sk_rd_en[0] |-> !dec_busy,
    clk, !rst_b || zeroize_reg)
  `ABR_COVER(MlkemDecDone_C, dec_done, clk, !rst_b)
  // No unmasked w is formed during the decode instruction (independent of share_tap_pipe).
  `ABR_ASSERT(MlkemDecNoRecombine_A,
    mlkem_decode && compress_mem_rd_data_valid |->
      (recombine_share0 == '0) && (recombine_share1 == '0) && (compress_mem_rd_data == '0),
    clk, !rst_b || zeroize_reg)
  // abr_ctrl receives exactly one write per message word, inside the message
  // region, before the decode completes.
  localparam int SVA_DEC_NW = MLKEM_N/ABR_REG_WIDTH;
  logic [SVA_DEC_NW-1:0] sva_dec_wr_mask;
  logic sva_dec_wr_bad;
  logic [ABR_MEM_ADDR_WIDTH-1:0] sva_dec_wr_off;
  assign sva_dec_wr_off = ctrl_compress_api_rw_addr - aux_dest_base_addr;
  always_ff @(posedge clk or negedge rst_b) begin
    if (!rst_b) begin
      sva_dec_wr_mask <= '0;
      sva_dec_wr_bad  <= 1'b0;
    end else if (zeroize_reg || (mlkem_decode && compress_enable)) begin
      sva_dec_wr_mask <= '0;
      sva_dec_wr_bad  <= 1'b0;
    end else if (mlkem_decode && ctrl_compress_api_rw_en[0]) begin
      if ((sva_dec_wr_off < SVA_DEC_NW) && !sva_dec_wr_mask[sva_dec_wr_off]) begin
        sva_dec_wr_mask[sva_dec_wr_off] <= 1'b1;
      end else begin
        sva_dec_wr_bad <= 1'b1;
      end
    end
  end
  `ABR_ASSERT(MlkemDecWrites_A,
    mlkem_decode && ctrl_compress_done |-> (sva_dec_wr_mask == '1) && !sva_dec_wr_bad,
    clk, !rst_b || zeroize_reg)
  `ABR_ASSERT(MlkemDecNoRead_A, mlkem_decode |-> !ctrl_compress_api_rw_en[1], clk, !rst_b || zeroize_reg)
  // Every decaps compare pass is observed by the masked comparison.
  `ABR_ASSERT(MlkemCtObserved_A,
    compress_enable && compress_compare_mode && abr_ctrl_inst.mlkem_decaps_process |-> mlkem_ct_check,
    clk, !rst_b || zeroize_reg)
  // No unmasked c' or w is formed: during the masked comparison and decode the
  // recombiners get no shares and the compress engine gets no data.
  `ABR_ASSERT(MlkemCtNoRecombine_A,
    share_tap_pipe[SRAM_LATENCY] |-> (recombine_share0 == '0) && (recombine_share1 == '0) && (compress_mem_rd_data == '0),
    clk, !rst_b || zeroize_reg)
  // The masked comparison is the only way a decaps becomes valid.
  logic sva_ct_result_seen;
  always_ff @(posedge clk or negedge rst_b) begin
    if (!rst_b) begin
      sva_ct_result_seen <= 1'b0;
    end else if (zeroize_reg) begin
      sva_ct_result_seen <= 1'b0;
    end else if (mlkem_ct_check && compress_enable && !ct_busy) begin
      sva_ct_result_seen <= 1'b0;
    end else if (ct_result_valid) begin
      sva_ct_result_seen <= 1'b1;
    end
  end
  // No recombined validity bit: decaps_valid is unused with masking.
  `ABR_ASSERT(MlkemNoAcceptBit_A, !abr_ctrl_inst.decaps_valid, clk, !rst_b)
  // The result is available before the decaps shared-key write.
  `ABR_ASSERT(MlkemCtBeforeK_A,
    sampler_state_dv && (abr_ctrl_inst.abr_instr.operand3 == MLKEM_DEST_K_REG_ID) && abr_ctrl_inst.mlkem_decaps_process |->
      sva_ct_result_seen && !ct_busy, clk, !rst_b || zeroize_reg)
  `ABR_COVER(MlkemCtAccept_C, ct_result_valid && (ct_eq_s0 ^ ct_eq_s1), clk, !rst_b)
  `ABR_COVER(MlkemCtReject_C, ct_result_valid && !(ct_eq_s0 ^ ct_eq_s1), clk, !rst_b)
`endif
end else begin : g_no_ct_check
  assign ct_busy         = 1'b0;
  assign ct_result_valid = 1'b0;
  assign ct_eq_s0        = 1'b0;
  assign ct_eq_s1        = 1'b0;
  assign dec_busy        = 1'b0;
  assign dec_wr_en       = 1'b0;
  assign dec_wr_idx      = '0;
  assign dec_wr_s0       = '0;
  assign dec_wr_s1       = '0;
  assign dec_done        = 1'b0;
end endgenerate

// During the masked decode pass abr_ctrl sees the decode's message writes and
// done instead of the compress engine's (which only sequenced the reads).
// Share 0 of each m' word goes to the message memory, share 1 to msg_s1_q.
always_comb begin
  ctrl_compress_done        = compress_done;
  ctrl_compress_api_rw_en   = compress_api_rw_en;
  ctrl_compress_api_rw_addr = compress_api_rw_addr;
  ctrl_compress_api_wr_data = compress_api_wr_data;
  if (MASKING_EN && mlkem_decode) begin
    ctrl_compress_done        = dec_done;
    ctrl_compress_api_rw_en   = {1'b0, dec_wr_en};
    ctrl_compress_api_rw_addr = aux_dest_base_addr + ABR_MEM_ADDR_WIDTH'(dec_wr_idx);
    ctrl_compress_api_wr_data = dec_wr_s0;
  end
end

// Share-wise consumers of the decaps m' (decode output m' = m'_s0 ^ m'_s1):
//  - msg_s1_q holds m'_s1 (bit i of dword d at d*32+i); the message memory holds m'_s0.
//  - G(m' || h): the sampler's message reads return m'_s0 and msg_s1_word adds the
//    matching 64-bit slice of m'_s1 as the second Keccak share.
//  - mu = Decompress_1(m'): abr_mlkem_masked_mu converts each bit pair into
//    arithmetic shares, on masked CBD lane 0 in message mode when the CBD bank
//    exists (MU_ON_CBD; the bank is idle in the mu pass, MaskedMuNoCbd_A);
//    it also runs in encaps (m'_s1 = 0), so the masked PWA at
//    ENCAPS_S+54 always sees a fresh arithmetic sharing of mu.
// msg_s1_q is cleared on zeroize, at the start of every decode and after mu.
generate if (MASKING_EN) begin : g_msg_shares
  always_ff @(posedge clk or negedge rst_b) begin
    if (!rst_b) begin
      msg_s1_q <= '0;
    end else if (zeroize_reg || (mlkem_decode && compress_enable) || (mlkem_mu_s1_en && mu_done)) begin
      msg_s1_q <= '0;
    end else if (mlkem_decode && dec_wr_en) begin
      msg_s1_q[dec_wr_idx*ABR_REG_WIDTH +: ABR_REG_WIDTH] <= dec_wr_s1;
    end
  end
  always_comb msg_s1_word = mlkem_msg_s1_rd ? msg_s1_q[mlkem_msg_s1_sel*MsgWidth +: MsgWidth] : '0;

  abr_mlkem_masked_mu #(
    .Q      (MLKEM_Q),
    .QW     (MLKEM_Q_WIDTH),
    .LANES  (COEFF_PER_CLK),
    .SLOT_W (REG_SIZE),
    .N      (MLKEM_N),
    .ADDR_W (ABR_MEM_ADDR_WIDTH),
    .RK     (MU_RAND_W/COEFF_PER_CLK),
    .EXT_B2A(MU_ON_CBD)
  ) mu_inst (
    .clk_i     (clk),
    .rst_b     (rst_b),
    .zeroize_i (zeroize_reg),
    .mode_i    (mlkem_mu),
    .base_i    (aux_dest_base_addr),
    .wr_en_i   (decompress_mem_wr_req_raw.rd_wr_en == RW_WRITE),
    .wr_addr_i (decompress_mem_wr_req_raw.addr),
    .wr_data_i (decompress_mem_wr_data_raw[0]),
    .done_i    (decompress_done),
    .m_s1_i    (mlkem_mu_s1_en ? msg_s1_q : '0),
    .rand_i    (mask_prng_rand[MU_RAND_W-1:0]),
    .wr_en_o   (mu_wr_en),
    .wr_addr_o (mu_wr_addr),
    .wr_s0_o   (mu_wr_s0),
    .wr_s1_o   (mu_wr_s1),
    .done_o    (mu_done),
    .b2a_v_o   (mu_lane_valid),
    .b2a_x_s0_o(mu_lane_b_s0),
    .b2a_x_s1_o(mu_lane_b_s1),
    .b2a_a_s0_i(mu_lane_s0),
    .b2a_a_s1_i(mu_lane_s1)
  );
  assign mu_lane_mode = MU_ON_CBD ? mlkem_mu : 1'b0;

  if (MU_ON_CBD && ((COEFF_PER_CLK != abr_sampler_pkg::CBD_SAMPLE_W) ||
                    (MU_RAND_W != abr_sampler_pkg::CBD_SAMPLE_W * abr_sampler_pkg::CBD_MASK_RAND_K))) begin : g_mu_lane_check
    $error("Masked mu on CBD lane 0 needs COEFF_PER_CLK bits and MU_RAND_W rand bits per lane");
  end

`ifndef SYNTHESIS
  // With the converters on CBD lane 0: a stand-alone masked mu (own B2A and
  // rand_modq on the same rand word) as reference. Same inputs, so the write
  // stream must be bit-identical, and lane 0 returns exactly the mu rows.
  if (MU_ON_CBD) begin : g_mu_ref
    logic                          ref_wr_en, ref_done;
    logic [ABR_MEM_ADDR_WIDTH-1:0] ref_wr_addr;
    logic [ABR_MEM_DATA_WIDTH-1:0] ref_wr_s0, ref_wr_s1;
    abr_mlkem_masked_mu #(
      .Q      (MLKEM_Q),
      .QW     (MLKEM_Q_WIDTH),
      .LANES  (COEFF_PER_CLK),
      .SLOT_W (REG_SIZE),
      .N      (MLKEM_N),
      .ADDR_W (ABR_MEM_ADDR_WIDTH),
      .RK     (MU_RAND_W/COEFF_PER_CLK),
      .EXT_B2A(1'b0)
    ) sva_mu_ref (
      .clk_i     (clk),
      .rst_b     (rst_b),
      .zeroize_i (zeroize_reg),
      .mode_i    (mlkem_mu),
      .base_i    (aux_dest_base_addr),
      .wr_en_i   (decompress_mem_wr_req_raw.rd_wr_en == RW_WRITE),
      .wr_addr_i (decompress_mem_wr_req_raw.addr),
      .wr_data_i (decompress_mem_wr_data_raw[0]),
      .done_i    (decompress_done),
      .m_s1_i    (mlkem_mu_s1_en ? msg_s1_q : '0),
      .rand_i    (mask_prng_rand[MU_RAND_W-1:0]),
      .wr_en_o   (ref_wr_en),
      .wr_addr_o (ref_wr_addr),
      .wr_s0_o   (ref_wr_s0),
      .wr_s1_o   (ref_wr_s1),
      .done_o    (ref_done),
      .b2a_v_o   (),
      .b2a_x_s0_o(),
      .b2a_x_s1_o(),
      .b2a_a_s0_i('0),
      .b2a_a_s1_i('0)
    );
    `ABR_ASSERT(MlkemMuLaneEquiv_A,
      (mu_wr_en == ref_wr_en) && (mu_done == ref_done) && (mu_wr_addr == ref_wr_addr) &&
        (!mu_wr_en || ((mu_wr_s0 == ref_wr_s0) && (mu_wr_s1 == ref_wr_s1))),
      clk, !rst_b)
    `ABR_ASSERT(MlkemMuLaneValid_A, mu_wr_en == sampler_top_inst.g_masked_cbd.mu_lane_valid, clk, !rst_b)
    `ABR_COVER(MlkemMuLaneWrite_C, mu_wr_en && (mu_wr_s1 != '0), clk, !rst_b)
  end
  // Share 1 of m' only enters a masked Keccak, as the second share. Without
  // the masked Keccak (SHA3_MASKING_EN = 0) it is XORed into the G input.
  `ABR_ASSERT(MlkemMsgS1Masked_A, mlkem_msg_s1_rd |-> (sha3_masked || !SHA3_MASKING_EN) && msg_valid,
    clk, !rst_b || zeroize_reg)
  // The two Keccak shares of each m' word recombine to the decode reference
  // (independent of the share-1 register and the read pipeline).
  if (SHA3_MASKING_EN) begin : g_msg_ref
    `ABR_ASSERT(MlkemMsgS1RefMatch_A,
      mlkem_msg_s1_rd |-> ((msg_data_i[0] ^ msg_data_i[1]) ==
                           g_ct_check.decode_inst.sva_ref_q[mlkem_msg_s1_sel*MsgWidth +: MsgWidth]),
      clk, !rst_b || zeroize_reg)
  end
  // Every decaps read of the message for G uses the shared path.
  `ABR_ASSERT(MlkemMsgS1Observed_A,
    abr_ctrl_inst.mlkem_decaps_process && abr_ctrl_inst.sampler_sk_rd_en[0] &&
      (abr_ctrl_inst.sampler_src == MLKEM_MSG_ID) |-> ##SRAM_LATENCY mlkem_msg_s1_rd,
    clk, !rst_b || zeroize_reg)
  // Every Decompress_1 (mu) of an ML-KEM operation goes through the masked mu,
  // with m'_s1 in decaps.
  `ABR_ASSERT(MlkemMuObserved_A,
    decompress_enable && (decompress_mode == decompress_mode_t'(decompress_defines_pkg::DECOMPRESS1)) &&
      (abr_ctrl_inst.mlkem_encaps_process || abr_ctrl_inst.mlkem_decaps_process) |->
      mlkem_mu && (mlkem_mu_s1_en == abr_ctrl_inst.mlkem_decaps_process),
    clk, !rst_b || zeroize_reg)
  // The share-0 bits the decompress engine read from the message memory and
  // m'_s1 recombine to the decode reference, row by row.
  logic [ABR_MEM_ADDR_WIDTH-1:0] sva_mu_row;
  assign sva_mu_row = decompress_mem_wr_req_raw.addr - aux_dest_base_addr;
  function automatic logic mu_bits_ok(input logic [ABR_MEM_DATA_WIDTH-1:0] d,
                                      input logic [COEFF_PER_CLK-1:0] s1,
                                      input logic [COEFF_PER_CLK-1:0] ref_bits);
    logic ok;
    ok = 1'b1;
    for (int l = 0; l < COEFF_PER_CLK; l++) begin
      ok &= (((d[l*REG_SIZE +: MLKEM_Q_WIDTH] != '0) ^ s1[l]) == ref_bits[l]);
    end
    return ok;
  endfunction
  `ABR_ASSERT(MlkemMuS1Ref_A,
    mlkem_mu_s1_en && (decompress_mem_wr_req_raw.rd_wr_en == RW_WRITE) |->
      mu_bits_ok(decompress_mem_wr_data_raw[0], msg_s1_q[sva_mu_row[5:0]*COEFF_PER_CLK +: COEFF_PER_CLK],
                 g_ct_check.decode_inst.sva_ref_q[sva_mu_row[5:0]*COEFF_PER_CLK +: COEFF_PER_CLK]),
    clk, !rst_b || zeroize_reg)
  // The masked mu output shares are canonical and recombine to 1665 * bit of
  // the decode reference (decaps) or to the bypass value written 2 cycles
  // earlier (encaps). Independent of the B2A internals and its row index.
  logic [ABR_MEM_ADDR_WIDTH-1:0] sva_mu_wr_row;
  assign sva_mu_wr_row = mu_wr_addr - aux_dest_base_addr;
  function automatic logic mu_sum_ok(input logic [ABR_MEM_DATA_WIDTH-1:0] s0,
                                     input logic [ABR_MEM_DATA_WIDTH-1:0] s1,
                                     input logic [COEFF_PER_CLK-1:0] ref_bits);
    logic ok;
    int unsigned a0, a1;
    ok = 1'b1;
    for (int l = 0; l < COEFF_PER_CLK; l++) begin
      a0 = 32'(s0[l*REG_SIZE +: REG_SIZE]);
      a1 = 32'(s1[l*REG_SIZE +: REG_SIZE]);
      ok &= (a0 < MLKEM_Q) && (a1 < MLKEM_Q) &&
            (((a0 + a1) % MLKEM_Q) == (ref_bits[l] ? (MLKEM_Q + 1) / 2 : 0));
    end
    return ok;
  endfunction
  function automatic logic [COEFF_PER_CLK-1:0] dec1_bits(input logic [ABR_MEM_DATA_WIDTH-1:0] d);
    for (int l = 0; l < COEFF_PER_CLK; l++) dec1_bits[l] = (d[l*REG_SIZE +: REG_SIZE] != '0);
  endfunction
  `ABR_ASSERT(MlkemMuRef_A,
    mlkem_mu_s1_en && mu_wr_en |->
      mu_sum_ok(mu_wr_s0, mu_wr_s1,
                g_ct_check.decode_inst.sva_ref_q[sva_mu_wr_row[5:0]*COEFF_PER_CLK +: COEFF_PER_CLK]),
    clk, !rst_b || zeroize_reg)
  `ABR_ASSERT(MlkemMuEncRef_A,
    mlkem_mu && !mlkem_mu_s1_en && mu_wr_en |->
      $past(decompress_mem_wr_req_raw.rd_wr_en == RW_WRITE, 2) &&
      (mu_wr_addr == $past(decompress_mem_wr_req_raw.addr, 2)) &&
      mu_sum_ok(mu_wr_s0, mu_wr_s1, dec1_bits($past(decompress_mem_wr_data_raw[0], 2))),
    clk, !rst_b || zeroize_reg)
  // Outside decaps m' is unshared; m'_s1 does not outlive the decaps mu.
  `ABR_ASSERT(MlkemMuEncapsUnshared_A, mlkem_mu && !mlkem_mu_s1_en |-> (msg_s1_q == '0), clk, !rst_b || zeroize_reg)
  `ABR_ASSERT(MlkemMsgS1Cleared_A, mlkem_mu_s1_en && mu_done |=> (msg_s1_q == '0), clk, !rst_b || zeroize_reg)
  `ABR_ASSERT(MlkemMsgS1Zeroized_A, $past(zeroize_reg) |-> (msg_s1_q == '0), clk, !rst_b)
  // The masked mu writes the destination rows only, in both memories.
  `ABR_ASSERT(MlkemMuWritesBoth_A,
    mlkem_mu && mu_wr_en |-> (decompress_mem_wr_req.rd_wr_en == RW_WRITE) &&
      (decompress_mem_wr_data[0] == mu_wr_s0) && (decompress_mem_wr_data[MASKED_IDX] == mu_wr_s1),
    clk, !rst_b || zeroize_reg)
  `ABR_ASSERT(MlkemMuNoRawWrite_A,
    mlkem_mu && !mu_wr_en |-> (decompress_mem_wr_req.rd_wr_en == RW_IDLE), clk, !rst_b || zeroize_reg)
  `ABR_COVER(MlkemMsgS1Rd_C, mlkem_msg_s1_rd && (msg_s1_word != '0), clk, !rst_b)
  `ABR_COVER(MlkemMuDecaps_C, mlkem_mu_s1_en && mu_done, clk, !rst_b)
  `ABR_COVER(MlkemMuEncaps_C, mlkem_mu && !mlkem_mu_s1_en && mu_done, clk, !rst_b)
`endif
end else begin : g_no_msg_shares
  assign msg_s1_q    = '0;
  assign msg_s1_word = '0;
  assign mu_wr_en    = 1'b0;
  assign mu_wr_addr  = '0;
  assign mu_wr_s0    = '0;
  assign mu_wr_s1    = '0;
  assign mu_done     = 1'b0;
  assign mu_lane_mode  = 1'b0;
  assign mu_lane_valid = 1'b0;
  assign mu_lane_b_s0  = '0;
  assign mu_lane_b_s1  = '0;
end endgenerate

// Shared G output (K', r), simulation checks. The reference is the digest
// recombined from the two Keccak shares at the G write (independent of the
// sampler gate, the share-1 register and the scratch-register writes).
generate if (MASKING_EN && SHA3_MASKING_EN) begin : g_kr_shares
`ifndef SYNTHESIS
  logic         sva_kr_g_wr, sva_j_wr, sva_r_msg;
  logic [511:0] sva_kr_ref_q;
  logic [2:0]   sva_r_beat;
  // Decaps K reference: the comparison result recombined from the masked
  // comparison outputs, the J output recombined from the Keccak shares.
  logic         sva_eq_s0_q, sva_eq_s1_q, sva_sel_ref;
  logic [255:0] sva_j_ref, sva_k_ref_q;
  always_comb sva_sel_ref = sva_eq_s0_q ^ sva_eq_s1_q;
  always_comb sva_j_ref   = sampler_top_inst.sha3_state_o[0][255:0] ^ sampler_top_inst.sha3_state_o[1][255:0];
  always_ff @(posedge clk or negedge rst_b) begin
    if (!rst_b) begin
      sva_eq_s0_q <= 1'b0;
      sva_eq_s1_q <= 1'b0;
      sva_k_ref_q <= '0;
    end else if (zeroize_reg) begin
      sva_eq_s0_q <= 1'b0;
      sva_eq_s1_q <= 1'b0;
      sva_k_ref_q <= '0;
    end else begin
      if (abr_ctrl_inst.set_decaps_valid) begin
        sva_eq_s0_q <= 1'b0;
        sva_eq_s1_q <= 1'b0;
      end else if (ct_result_valid && abr_ctrl_inst.mlkem_decaps_process) begin
        sva_eq_s0_q <= ct_eq_s0;
        sva_eq_s1_q <= ct_eq_s1;
      end
      if (sva_j_wr)
        sva_k_ref_q <= sva_sel_ref ? sva_kr_ref_q[255:0] : sva_j_ref;
    end
  end
  always_comb sva_kr_g_wr = sampler_state_dv && (abr_ctrl_inst.abr_instr.operand3 == MLKEM_DEST_K_R_REG_ID) &&
                            (abr_ctrl_inst.mlkem_encaps_process || abr_ctrl_inst.mlkem_decaps_process);
  always_comb sva_j_wr    = sampler_state_dv && (abr_ctrl_inst.abr_instr.operand3 == MLKEM_DEST_K_REG_ID) &&
                            abr_ctrl_inst.mlkem_decaps_process;
  always_comb sva_r_msg   = msg_valid && abr_ctrl_inst.abr_instr.opcode.keccak_en &&
                            (abr_ctrl_inst.abr_instr.operand1 == MLKEM_R_ID) &&
                            (abr_ctrl_inst.mlkem_encaps_process || abr_ctrl_inst.mlkem_decaps_process);
  always_ff @(posedge clk or negedge rst_b) begin
    if (!rst_b) begin
      sva_kr_ref_q <= '0;
      sva_r_beat   <= '0;
    end else begin
      if (sva_kr_g_wr)
        sva_kr_ref_q <= sampler_top_inst.sha3_state_o[0][511:0] ^ sampler_top_inst.sha3_state_o[1][511:0];
      if (msg_start)                              sva_r_beat <= '0;
      else if (sva_r_msg && (sva_r_beat != '1))   sva_r_beat <= sva_r_beat + 3'd1;
    end
  end

  // The G write is a shared-output operation and both K' and r are stored shared.
  `ABR_ASSERT(MlkemKrSharedObserved_A, sva_kr_g_wr |-> mlkem_kr_shared && sampler_top_inst.state_shared_q,
    clk, !rst_b || zeroize_reg)
  `ABR_ASSERT(MlkemRStoredShared_A,
    $past(sva_kr_g_wr) && !$past(zeroize_reg) |->
      (abr_ctrl_inst.abr_scratch_reg.mlkem_enc.sigma != sva_kr_ref_q[511:256]) &&
      ((abr_ctrl_inst.abr_scratch_reg.mlkem_enc.sigma ^ abr_ctrl_inst.mlkem_kr_s1[511:256]) == sva_kr_ref_q[511:256]),
    clk, !rst_b || zeroize_reg)
  // Encaps: K' is the result and is folded at the G write.
  `ABR_ASSERT(MlkemKEncFold_A,
    $past(sva_kr_g_wr && !abr_ctrl_inst.mlkem_decaps_process) && !$past(zeroize_reg) |->
      (abr_ctrl_inst.abr_scratch_reg.mlkem_enc.shared_key == sva_kr_ref_q[255:0]),
    clk, !rst_b || zeroize_reg)
  `ABR_ASSERT(MlkemKS1EncapsZero_A,
    abr_ctrl_inst.mlkem_encaps_process && !abr_ctrl_inst.mlkem_decaps_process |-> (abr_ctrl_inst.mlkem_kr_s1[255:0] == '0),
    clk, !rst_b || zeroize_reg)
  // Decaps: K' stays shared until J.
  `ABR_ASSERT(MlkemKDecapsShared_A,
    $past(sva_kr_g_wr && abr_ctrl_inst.mlkem_decaps_process) && !$past(zeroize_reg) |->
      (abr_ctrl_inst.abr_scratch_reg.mlkem_enc.shared_key != sva_kr_ref_q[255:0]) &&
      ((abr_ctrl_inst.abr_scratch_reg.mlkem_enc.shared_key ^ abr_ctrl_inst.mlkem_kr_s1[255:0]) == sva_kr_ref_q[255:0]),
    clk, !rst_b || zeroize_reg)
  // Masked K selection. At J the key select gets the K', J output and comparison
  // shares, unrecombined (share 0 of K' is not K', the selector shares are the
  // comparison output shares); it runs only at J and its inputs are gated.
  `ABR_ASSERT(MlkemKselOnJ_A, sva_j_wr == abr_ctrl_inst.ksel_go, clk, !rst_b || zeroize_reg)
  `ABR_ASSERT(MlkemKselInputs_A,
    sva_j_wr |->
      ((abr_ctrl_inst.ksel_kp_s0 ^ abr_ctrl_inst.ksel_kp_s1) == sva_kr_ref_q[255:0]) &&
      ((abr_ctrl_inst.ksel_kr_s0 ^ abr_ctrl_inst.ksel_kr_s1) == sva_j_ref) &&
      ((abr_ctrl_inst.ksel_sel_s0 ^ abr_ctrl_inst.ksel_sel_s1) == sva_sel_ref) &&
      (abr_ctrl_inst.ksel_z == mask_prng_rand[255:0]),
    clk, !rst_b || zeroize_reg)
  `ABR_ASSERT(MlkemKselShared_A,
    sva_j_wr |->
      (abr_ctrl_inst.ksel_sel_s0 == sva_eq_s0_q) && (abr_ctrl_inst.ksel_sel_s1 == sva_eq_s1_q) &&
      (abr_ctrl_inst.ksel_kp_s0 != sva_kr_ref_q[255:0]),
    clk, !rst_b || zeroize_reg)
  `ABR_ASSERT(MlkemKselInGated_A,
    !abr_ctrl_inst.ksel_go |->
      !abr_ctrl_inst.ksel_sel_s0 && !abr_ctrl_inst.ksel_sel_s1 &&
      (abr_ctrl_inst.ksel_kp_s0 == '0) && (abr_ctrl_inst.ksel_kp_s1 == '0) &&
      (abr_ctrl_inst.ksel_kr_s0 == '0) && (abr_ctrl_inst.ksel_kr_s1 == '0) && (abr_ctrl_inst.ksel_z == '0),
    clk, !rst_b)
  // The result write does not collide with a sampler write; K' share 1 is cleared at J.
  `ABR_ASSERT(MlkemKselNoOverlap_A, abr_ctrl_inst.ksel_valid |-> !sampler_state_dv, clk, !rst_b || zeroize_reg)
  // Accept -> K = K', reject -> K = J output.
  `ABR_ASSERT(MlkemKDecapsFold_A,
    $past(abr_ctrl_inst.ksel_valid) && !$past(zeroize_reg) |->
      (abr_ctrl_inst.abr_scratch_reg.mlkem_enc.shared_key == sva_k_ref_q) &&
      (abr_ctrl_inst.mlkem_kr_s1[255:0] == '0),
    clk, !rst_b || zeroize_reg)
  // Decaps completes only after the selected K is written.
  `ABR_ASSERT(MlkemKAtDone_A,
    abr_ctrl_inst.mlkem_decaps_process && abr_ctrl_inst.mlkem_process_done |->
      !abr_ctrl_inst.ksel_busy && (abr_ctrl_inst.abr_scratch_reg.mlkem_enc.shared_key == sva_k_ref_q),
    clk, !rst_b || zeroize_reg)
  `ABR_ASSERT(MlkemEqSharesCleared_A,
    $past(abr_ctrl_inst.mlkem_process_done || zeroize_reg) |->
      !abr_ctrl_inst.mlkem_eq_s0_q && !abr_ctrl_inst.mlkem_eq_s1_q, clk, !rst_b)
  `ABR_ASSERT(MlkemKrS1Cleared_A,
    $past(abr_ctrl_inst.mlkem_process_done || zeroize_reg) |-> (abr_ctrl_inst.mlkem_kr_s1 == '0), clk, !rst_b)
  // r: each PRF(r, i) word recombines to the reference (beats 0-3; beat 4 holds i).
  `ABR_ASSERT(MlkemRS1RefMatch_A,
    sva_r_msg && (sva_r_beat < 3'd4) |->
      sha3_masked && ((msg_data_i[0] ^ msg_data_i[1]) == sva_kr_ref_q[256 + sva_r_beat*64 +: 64]),
    clk, !rst_b || zeroize_reg)
  // Share 1 of r only enters a masked Keccak that absorbs r.
  `ABR_ASSERT(MlkemRS1OnlyR_A,
    (mlkem_r_s1_data != '0) |-> sha3_masked && (abr_ctrl_inst.abr_instr.operand1 == MLKEM_R_ID),
    clk, !rst_b || zeroize_reg)
  `ABR_COVER(MlkemKEncFold_C, sva_kr_g_wr && !abr_ctrl_inst.mlkem_decaps_process, clk, !rst_b)
  `ABR_COVER(MlkemKDecapsAccept_C, sva_j_wr && sva_sel_ref, clk, !rst_b)
  `ABR_COVER(MlkemKDecapsReject_C, sva_j_wr && !sva_sel_ref, clk, !rst_b)
  `ABR_COVER(MlkemKselStall_C,
    (abr_ctrl_inst.abr_prog_cntr == MLKEM_DECAPS_E) && abr_ctrl_inst.mlkem_decaps_process && abr_ctrl_inst.ksel_busy,
    clk, !rst_b)
  `ABR_COVER(MlkemRS1Rd_C, sva_r_msg && (sva_r_beat == 3'd3) && (mlkem_r_s1_data != '0), clk, !rst_b)
  // Decaps J(z||c) is a masked Keccak with a shared output: z enters as two
  // shares (share 0 is not z) and the J output reaches the key select shared.
  logic sva_z_msg;
  always_comb sva_z_msg = msg_valid && (&msg_strobe) && abr_ctrl_inst.abr_instr.opcode.keccak_en &&
                          (abr_ctrl_inst.abr_instr.operand1 == MLKEM_SEED_Z_ID) && abr_ctrl_inst.mlkem_decaps_process;
  `ABR_ASSERT(MlkemZShared_A,
    sva_z_msg |-> sha3_masked && (msg_data_i[0] != msg_data) && ((msg_data_i[0] ^ msg_data_i[1]) == msg_data),
    clk, !rst_b || zeroize_reg)
  `ABR_ASSERT(MlkemJShared_A,
    sva_j_wr |-> sha3_masked && mlkem_kr_shared && sampler_top_inst.state_shared_q &&
                 (abr_ctrl_inst.ksel_kr_s0 != sva_j_ref),
    clk, !rst_b || zeroize_reg)
  `ABR_COVER(MlkemZShared_C, sva_z_msg && sha3_masked, clk, !rst_b)
`endif
end endgenerate

// Message interface, simulation checks. The controller does not observe msg_rdy
// for its beat issue: a full beat offered while the sha3pad holds a full block
// for the Keccak is dropped and changes the digest. Masked messages longer than
// a block are paced by the issue stall in abr_ctrl (msg_fc_*).
`ifndef SYNTHESIS
`ABR_ASSERT(MsgNoDrop_A, (msg_valid || decomp_msg_valid) |-> msg_rdy, clk, !rst_b || zeroize_reg)
`endif
generate if (SHA3_MASKING_EN) begin : g_msg_fc_sva
`ifndef SYNTHESIS
  logic sva_fc_load;
  always_comb sva_fc_load = sha3_masked && (abr_ctrl_inst.abr_ctrl_fsm_ps == ABR_CTRL_MSG_LOAD);
  // The issue stall uses the sha3pad block size and its delivered-beat count
  // tracks the sha3pad block fill.
  `ABR_ASSERT(MsgFcBlkBeats_A,
    sva_fc_load |-> (abr_ctrl_inst.msg_fc_blk_beats == sampler_top_inst.sha3_inst.u_pad.block_addr_limit),
    clk, !rst_b || zeroize_reg)
  `ABR_ASSERT(MsgFcPadCount_A,
    sha3_masked && (abr_ctrl_inst.abr_ctrl_fsm_ps inside {ABR_CTRL_MSG_LOAD, ABR_CTRL_MSG_WAIT}) |->
      (sampler_top_inst.sha3_inst.u_pad.wr_message == abr_ctrl_inst.msg_fc_dlv_cnt),
    clk, !rst_b || zeroize_reg)
  `ABR_ASSERT(MsgFcCntBound_A,
    sva_fc_load |-> (abr_ctrl_inst.msg_fc_dlv_cnt <= abr_ctrl_inst.msg_fc_iss_cnt) &&
                    (abr_ctrl_inst.msg_fc_iss_cnt <= abr_ctrl_inst.msg_fc_blk_beats),
    clk, !rst_b || zeroize_reg)
  // Masked messages only come from sources with issue control.
  `ABR_ASSERT(MsgFcSrc_A,
    sva_fc_load |-> !abr_ctrl_inst.stream_msg_ip &&
                    !(abr_ctrl_inst.sampler_src inside {MLKEM_EK_REG_ID, MLDSA_PK_REG_ID}),
    clk, !rst_b || zeroize_reg)
  `ABR_ASSERT(MsgFcNoDecomp_A, decomp_msg_valid |-> !sha3_masked, clk, !rst_b || zeroize_reg)
  `ABR_COVER(MsgFcStall_C, sva_fc_load && abr_ctrl_inst.msg_fc_stall, clk, !rst_b)
  `ABR_COVER(MsgFcHold_C, sva_fc_load && abr_ctrl_inst.msg_fc_stall && !msg_rdy, clk, !rst_b)
  `ABR_COVER(MsgFcHandoff_C, sha3_masked && abr_ctrl_inst.msg_fc_handoff, clk, !rst_b)
`endif
end endgenerate

// In the mu pass the masked mu replaces the decompress engine's bypass writes and done.
always_comb begin
  decompress_mem_wr_req  = decompress_mem_wr_req_raw;
  decompress_mem_wr_data = decompress_mem_wr_data_raw;
  ctrl_decompress_done   = decompress_done;
  if (MASKING_EN && mlkem_mu) begin
    decompress_mem_wr_req.rd_wr_en     = mu_wr_en ? RW_WRITE : RW_IDLE;
    decompress_mem_wr_req.addr         = mu_wr_addr;
    decompress_mem_wr_data[0]          = mu_wr_s0;
    decompress_mem_wr_data[MASKED_IDX] = mu_wr_s1;
    ctrl_decompress_done               = mu_done;
  end
end

always_comb makehint_mem_rd_data_valid = (|makehint_mem_re[SRAM_LATENCY]);
always_comb sib_mem_rd_data_valid = (|sib_mem_re[1]);
always_comb normcheck_mem_rd_data_valid = (|normcheck_mem_re[SRAM_LATENCY]) || (|normcheck_mem_re0_bank[SRAM_LATENCY]);
always_comb decomp_mem_rd_data_valid = (|decomp_mem_re[SRAM_LATENCY]) || (|decomp_mem_re0_bank[SRAM_LATENCY]);
always_comb begin: ntt_rd_data_valid_gen
  for (int unsigned ntt = 0; ntt < ABR_NUM_NTT; ntt++) begin
    // SIB valid: Both NTTs use NTT[0]'s SIB read detect (pipelined 1 cycle).
    // Only NTT[0] actually drives the SIB read port — NTT[1]'s SIB-range addresses
    // go nowhere in the memory mux (no inst4 decode). Since NOSHUF guarantees both
    // NTTs are cycle-aligned (same addresses, same timing), NTT[0]'s SIB read detect
    // fires at exactly the cycles NTT[1] also needs valid. SIB data is already
    // broadcast to all NTTs on line 1548.
    ntt_mem_rd_data_valid[ntt] = (|ntt_mem_re[SRAM_LATENCY][ntt]) || (|ntt_mem_re0_bank[SRAM_LATENCY][ntt]) ||
                                 ntt_sib_rd_detect_d1[0];
    pwm_a_rd_data_valid[ntt] = (|pwo_a_mem_re[SRAM_LATENCY][ntt]) || (|pwo_a_mem_re0_bank[SRAM_LATENCY][ntt]);
    pwm_b_rd_data_valid[ntt] = (|pwo_b_mem_re[SRAM_LATENCY][ntt]) || (|pwo_b_mem_re0_bank[SRAM_LATENCY][ntt]);
  end
end

always_comb skencode_mem_rd_data_valid = (|skencode_mem_re0_bank[SRAM_LATENCY]);
always_comb sigencode_mem_rd_data_valid = (|sigencode_mem_re0_bank[SRAM_LATENCY]);
always_comb pwr2rnd_mem_rd_data_valid = (|pwr2rnd_mem_re0_bank[SRAM_LATENCY]);  

///Memory instance 0 bank 0 — regular (NTT[0])
always_comb abr_memory_export.mem_inst0_bank0_we_i = (abr_mem_we0_bank[0][0]);
always_comb abr_memory_export.mem_inst0_bank0_waddr_i = (abr_mem_waddr0_bank[0][0][ABR_MEM_INST0_ADDR_W-1:0]);
always_comb abr_memory_export.mem_inst0_bank0_wdata_i = (abr_mem_wdata0_bank[0][0]);
always_comb abr_memory_export.mem_inst0_bank0_re_i = zeroize_mem_re ? 1'b1: (abr_mem_re0_bank[0][0]);
always_comb abr_memory_export.mem_inst0_bank0_raddr_i = zeroize_mem_re ? '0: (abr_mem_raddr0_bank[0][0][ABR_MEM_INST0_ADDR_W-1:0]);
always_comb abr_mem_rdata0_bank[0][0] = abr_memory_export.mem_inst0_bank0_rdata_o;

//Memory instance 0 bank 1 — regular (NTT[0])
always_comb abr_memory_export.mem_inst0_bank1_we_i = (abr_mem_we0_bank[0][1]);
always_comb abr_memory_export.mem_inst0_bank1_waddr_i = (abr_mem_waddr0_bank[0][1][ABR_MEM_INST0_ADDR_W-1:0]);
always_comb abr_memory_export.mem_inst0_bank1_wdata_i = (abr_mem_wdata0_bank[0][1]);
always_comb abr_memory_export.mem_inst0_bank1_re_i = zeroize_mem_re ? 1'b1: (abr_mem_re0_bank[0][1]);
always_comb abr_memory_export.mem_inst0_bank1_raddr_i = zeroize_mem_re ? '0: (abr_mem_raddr0_bank[0][1][ABR_MEM_INST0_ADDR_W-1:0]);
always_comb abr_mem_rdata0_bank[0][1] = abr_memory_export.mem_inst0_bank1_rdata_o;

//Memory instance 1 — regular (NTT[0])
always_comb abr_memory_export.mem_inst1_we_i = (abr_mem_we[0][1]);
always_comb abr_memory_export.mem_inst1_waddr_i = (abr_mem_waddr[0][1][ABR_MEM_INST1_ADDR_W-1:0]);
always_comb abr_memory_export.mem_inst1_wdata_i = (abr_mem_wdata[0][1]);
always_comb abr_memory_export.mem_inst1_re_i = zeroize_mem_re ? 1'b1: (abr_mem_re[0][1]);
always_comb abr_memory_export.mem_inst1_raddr_i = zeroize_mem_re ? '0: (abr_mem_raddr[0][1][ABR_MEM_INST1_ADDR_W-1:0]);
always_comb abr_mem_rdata[0][1] = abr_memory_export.mem_inst1_rdata_o;

//Memory instance 2 — regular (NTT[0])
always_comb abr_memory_export.mem_inst2_we_i = (abr_mem_we[0][2]);
always_comb abr_memory_export.mem_inst2_waddr_i = (abr_mem_waddr[0][2][ABR_MEM_INST2_ADDR_W-1:0]);
always_comb abr_memory_export.mem_inst2_wdata_i = (abr_mem_wdata[0][2]);
always_comb abr_memory_export.mem_inst2_re_i = zeroize_mem_re ? 1'b1: (abr_mem_re[0][2]);
always_comb abr_memory_export.mem_inst2_raddr_i = zeroize_mem_re ? '0: (abr_mem_raddr[0][2][ABR_MEM_INST2_ADDR_W-1:0]);
always_comb abr_mem_rdata[0][2] = abr_memory_export.mem_inst2_rdata_o;

// Masked memory exports — NTT[1] (only when MASKING_EN=1)
generate if (MASKING_EN) begin : masked_mem_export_gen
  always_comb abr_memory_export.mem_inst0_bank0_masked_we_i = abr_mem_we0_bank[1][0];
  always_comb abr_memory_export.mem_inst0_bank0_masked_waddr_i = abr_mem_waddr0_bank[1][0][ABR_MEM_INST0_ADDR_W-1:0];
  always_comb abr_memory_export.mem_inst0_bank0_masked_wdata_i = abr_mem_wdata0_bank[1][0];
  always_comb abr_memory_export.mem_inst0_bank0_masked_re_i = zeroize_mem_re ? 1'b1 : abr_mem_re0_bank[1][0];
  always_comb abr_memory_export.mem_inst0_bank0_masked_raddr_i = zeroize_mem_re ? '0 : abr_mem_raddr0_bank[1][0][ABR_MEM_INST0_ADDR_W-1:0];
  always_comb abr_mem_rdata0_bank[1][0] = abr_memory_export.mem_inst0_bank0_masked_rdata_o;

  always_comb abr_memory_export.mem_inst0_bank1_masked_we_i = abr_mem_we0_bank[1][1];
  always_comb abr_memory_export.mem_inst0_bank1_masked_waddr_i = abr_mem_waddr0_bank[1][1][ABR_MEM_INST0_ADDR_W-1:0];
  always_comb abr_memory_export.mem_inst0_bank1_masked_wdata_i = abr_mem_wdata0_bank[1][1];
  always_comb abr_memory_export.mem_inst0_bank1_masked_re_i = zeroize_mem_re ? 1'b1 : abr_mem_re0_bank[1][1];
  always_comb abr_memory_export.mem_inst0_bank1_masked_raddr_i = zeroize_mem_re ? '0 : abr_mem_raddr0_bank[1][1][ABR_MEM_INST0_ADDR_W-1:0];
  always_comb abr_mem_rdata0_bank[1][1] = abr_memory_export.mem_inst0_bank1_masked_rdata_o;

  always_comb abr_memory_export.mem_inst1_masked_we_i = abr_mem_we[1][1];
  always_comb abr_memory_export.mem_inst1_masked_waddr_i = abr_mem_waddr[1][1][ABR_MEM_INST1_ADDR_W-1:0];
  always_comb abr_memory_export.mem_inst1_masked_wdata_i = abr_mem_wdata[1][1];
  always_comb abr_memory_export.mem_inst1_masked_re_i = zeroize_mem_re ? 1'b1 : abr_mem_re[1][1];
  always_comb abr_memory_export.mem_inst1_masked_raddr_i = zeroize_mem_re ? '0 : abr_mem_raddr[1][1][ABR_MEM_INST1_ADDR_W-1:0];
  always_comb abr_mem_rdata[1][1] = abr_memory_export.mem_inst1_masked_rdata_o;

  always_comb abr_memory_export.mem_inst2_masked_we_i = abr_mem_we[1][2];
  always_comb abr_memory_export.mem_inst2_masked_waddr_i = abr_mem_waddr[1][2][ABR_MEM_INST2_ADDR_W-1:0];
  always_comb abr_memory_export.mem_inst2_masked_wdata_i = abr_mem_wdata[1][2];
  always_comb abr_memory_export.mem_inst2_masked_re_i = zeroize_mem_re ? 1'b1 : abr_mem_re[1][2];
  always_comb abr_memory_export.mem_inst2_masked_raddr_i = zeroize_mem_re ? '0 : abr_mem_raddr[1][2][ABR_MEM_INST2_ADDR_W-1:0];
  always_comb abr_mem_rdata[1][2] = abr_memory_export.mem_inst2_masked_rdata_o;
end else begin : no_masked_mem_export_gen
  // Tie off masked memory write ports when MASKING_EN=0
  always_comb abr_memory_export.mem_inst0_bank0_masked_we_i = '0;
  always_comb abr_memory_export.mem_inst0_bank0_masked_waddr_i = '0;
  always_comb abr_memory_export.mem_inst0_bank0_masked_wdata_i = '0;
  always_comb abr_memory_export.mem_inst0_bank0_masked_re_i = '0;
  always_comb abr_memory_export.mem_inst0_bank0_masked_raddr_i = '0;
  always_comb abr_memory_export.mem_inst0_bank1_masked_we_i = '0;
  always_comb abr_memory_export.mem_inst0_bank1_masked_waddr_i = '0;
  always_comb abr_memory_export.mem_inst0_bank1_masked_wdata_i = '0;
  always_comb abr_memory_export.mem_inst0_bank1_masked_re_i = '0;
  always_comb abr_memory_export.mem_inst0_bank1_masked_raddr_i = '0;
  always_comb abr_memory_export.mem_inst1_masked_we_i = '0;
  always_comb abr_memory_export.mem_inst1_masked_waddr_i = '0;
  always_comb abr_memory_export.mem_inst1_masked_wdata_i = '0;
  always_comb abr_memory_export.mem_inst1_masked_re_i = '0;
  always_comb abr_memory_export.mem_inst1_masked_raddr_i = '0;
  always_comb abr_memory_export.mem_inst2_masked_we_i = '0;
  always_comb abr_memory_export.mem_inst2_masked_waddr_i = '0;
  always_comb abr_memory_export.mem_inst2_masked_wdata_i = '0;
  always_comb abr_memory_export.mem_inst2_masked_re_i = '0;
  always_comb abr_memory_export.mem_inst2_masked_raddr_i = '0;
end endgenerate

//SK Memory Bank 0
always_comb abr_memory_export.sk_mem_bank0_we_i = sk_bank0_mem_if.we_i;
always_comb abr_memory_export.sk_mem_bank0_waddr_i = sk_bank0_mem_if.waddr_i;
always_comb abr_memory_export.sk_mem_bank0_wdata_i = sk_bank0_mem_if.wdata_i;
always_comb abr_memory_export.sk_mem_bank0_re_i = zeroize_mem_re ? 1'b1: sk_bank0_mem_if.re_i;
always_comb abr_memory_export.sk_mem_bank0_raddr_i = zeroize_mem_re ? '0: sk_bank0_mem_if.raddr_i;
always_comb sk_bank0_mem_if.rdata_o = abr_memory_export.sk_mem_bank0_rdata_o;

//SK Memory Bank 1
always_comb abr_memory_export.sk_mem_bank1_we_i = sk_bank1_mem_if.we_i;
always_comb abr_memory_export.sk_mem_bank1_waddr_i = sk_bank1_mem_if.waddr_i;
always_comb abr_memory_export.sk_mem_bank1_wdata_i = sk_bank1_mem_if.wdata_i;
always_comb abr_memory_export.sk_mem_bank1_re_i = zeroize_mem_re ? 1'b1: sk_bank1_mem_if.re_i;
always_comb abr_memory_export.sk_mem_bank1_raddr_i = zeroize_mem_re ? '0: sk_bank1_mem_if.raddr_i;
always_comb sk_bank1_mem_if.rdata_o = abr_memory_export.sk_mem_bank1_rdata_o;

//Sig Z Memory
always_comb abr_memory_export.sig_z_mem_we_i = sig_z_mem_if.we_i;
always_comb abr_memory_export.sig_z_mem_waddr_i = sig_z_mem_if.waddr_i;
always_comb abr_memory_export.sig_z_mem_wdata_i = sig_z_mem_if.wdata_i;
always_comb abr_memory_export.sig_z_mem_wstrobe_i = sig_z_mem_if.wstrobe_i;
always_comb abr_memory_export.sig_z_mem_re_i = zeroize_mem_re ? 1'b1: sig_z_mem_if.re_i;
always_comb abr_memory_export.sig_z_mem_raddr_i = zeroize_mem_re ? '0: sig_z_mem_if.raddr_i;
always_comb sig_z_mem_if.rdata_o = abr_memory_export.sig_z_mem_rdata_o;

//PK Memory
always_comb abr_memory_export.pk_mem_we_i = pk_mem_if.we_i;
always_comb abr_memory_export.pk_mem_waddr_i = pk_mem_if.waddr_i;
always_comb abr_memory_export.pk_mem_wdata_i = pk_mem_if.wdata_i;
always_comb abr_memory_export.pk_mem_wstrobe_i = pk_mem_if.wstrobe_i;
always_comb abr_memory_export.pk_mem_re_i = zeroize_mem_re ? 1'b1: pk_mem_if.re_i;
always_comb abr_memory_export.pk_mem_raddr_i = zeroize_mem_re ? '0: pk_mem_if.raddr_i;
always_comb pk_mem_if.rdata_o = abr_memory_export.pk_mem_rdata_o;

`ABR_ASSERT_MUTEX(ERR_MEM_0_0_RD_ACCESS_MUTEX, {ntt_mem_re0_bank_mux[0][0],pwo_a_mem_re0_bank_mux[0][0],pwo_b_mem_re0_bank_mux[0][0],
                                                decomp_mem_re0_bank[0][0][0],decomp_mem_re0_bank[0][1][0], pwr2rnd_mem_re0_bank[0][0],
                                                skencode_mem_re0_bank[0][0], normcheck_mem_re0_bank[0][0], sigencode_mem_re0_bank[0][0],
                                                compress_mem_re0_bank[0][0]}, clk, !rst_b)
`ABR_ASSERT_MUTEX(ERR_MEM_0_1_RD_ACCESS_MUTEX, {ntt_mem_re0_bank_mux[0][1],pwo_a_mem_re0_bank_mux[0][1],pwo_b_mem_re0_bank_mux[0][1],
                                                decomp_mem_re0_bank[0][0][1],decomp_mem_re0_bank[0][1][1], pwr2rnd_mem_re0_bank[0][1], 
                                                skencode_mem_re0_bank[0][1],normcheck_mem_re0_bank[0][1],sigencode_mem_re0_bank[0][1],
                                                compress_mem_re0_bank[0][1]}, clk, !rst_b)
`ABR_ASSERT_MUTEX(ERR_MEM_1_RD_ACCESS_MUTEX, {ntt_mem_re_mux[0][1],pwo_a_mem_re_mux[0][1],pwo_b_mem_re_mux[0][1],compress_mem_re[0][1],
                                              normcheck_mem_re[0][1], decomp_mem_re[0][0][1],decomp_mem_re[0][1][1],makehint_mem_re[0][1]}, clk, !rst_b)
`ABR_ASSERT_MUTEX(ERR_MEM_2_RD_ACCESS_MUTEX, {ntt_mem_re_mux[0][2],pwo_a_mem_re_mux[0][2],pwo_b_mem_re_mux[0][2],compress_mem_re[0][2],
                                              normcheck_mem_re[0][2], decomp_mem_re[0][0][2],decomp_mem_re[0][1][2],makehint_mem_re[0][2]}, clk, !rst_b)

`ABR_ASSERT_MUTEX(ERR_MEM_0_0_WR_ACCESS_MUTEX, {sampler_mem_we0_bank[0],ntt_mem_we0_bank[0][0],decomp_mem_we0_bank[0],decompress_mem_we0_bank[0],
                                                skdecode_mem_we0_bank[0], pkdecode_mem_we0_bank[0], sigdecode_h_mem_we0_bank[0],
                                                sigdecode_z_mem_we0_bank[0]}, clk, !rst_b)
`ABR_ASSERT_MUTEX(ERR_MEM_0_1_WR_ACCESS_MUTEX, {sampler_mem_we0_bank[1],ntt_mem_we0_bank[0][1],decomp_mem_we0_bank[1],decompress_mem_we0_bank[1],
                                                skdecode_mem_we0_bank[1], pkdecode_mem_we0_bank[1], sigdecode_h_mem_we0_bank[1],
                                                sigdecode_z_mem_we0_bank[1]}, clk, !rst_b)

`ABR_ASSERT_MUTEX(ERR_MEM_1_WR_ACCESS_MUTEX, {sampler_mem_we[1],ntt_mem_we_mux[0][1],decomp_mem_we[1],decompress_mem_we[1],sigdecode_h_mem_we[1]}, clk, !rst_b)
`ABR_ASSERT_MUTEX(ERR_MEM_2_WR_ACCESS_MUTEX, {sampler_mem_we[2],ntt_mem_we_mux[0][2],decomp_mem_we[2],decompress_mem_we[2],sigdecode_h_mem_we[2]}, clk, !rst_b)

`ABR_ASSERT_KNOWN(ERR_MEM_0_0_WDATA_X, {abr_mem_wdata0_bank[0][0]}, clk, !rst_b, abr_mem_we0_bank[0][0])
`ABR_ASSERT_KNOWN(ERR_MEM_0_1_WDATA_X, {abr_mem_wdata0_bank[0][1]}, clk, !rst_b, abr_mem_we0_bank[0][1])
`ABR_ASSERT_KNOWN(ERR_MEM_1_WDATA_X, {abr_mem_wdata[0][1]}, clk, !rst_b, abr_mem_we[0][1])
`ABR_ASSERT_KNOWN(ERR_MEM_2_WDATA_X, {abr_mem_wdata[0][2]}, clk, !rst_b, abr_mem_we[0][2])

`ABR_ASSERT_KNOWN(ERR_MEM_0_RDATA_X, {ntt_mem_rd_data}, clk, !rst_b)
`ABR_ASSERT_KNOWN(ERR_MEM_1_RDATA_X, {pwm_a_rd_data}, clk, !rst_b)
`ABR_ASSERT_KNOWN(ERR_MEM_2_RDATA_X, {pwm_b_rd_data}, clk, !rst_b)

// ---------------------------------------------------------------------------
// Recombine-fusion assertions
// ---------------------------------------------------------------------------
`ABR_ASSERT_MUTEX(ERR_RECOMBINE_BANK0_SRC_MUTEX,
    {pwo_b_mem_re0_bank[SRAM_LATENCY][0][0], normcheck_mem_re0_bank[SRAM_LATENCY][0],
     sigencode_mem_re0_bank[SRAM_LATENCY][0], compress_mem_re0_bank[SRAM_LATENCY][0],
     skencode_mem_re0_bank[SRAM_LATENCY][0],  decomp_mem_re0_bank[SRAM_LATENCY][0][0],
     pwr2rnd_mem_re0_bank[SRAM_LATENCY][0]},
    clk, !rst_b, recombine_en_pipe[SRAM_LATENCY])
`ABR_ASSERT_MUTEX(ERR_RECOMBINE_BANK1_SRC_MUTEX,
    {pwo_b_mem_re0_bank[SRAM_LATENCY][0][1], normcheck_mem_re0_bank[SRAM_LATENCY][1],
     sigencode_mem_re0_bank[SRAM_LATENCY][1], compress_mem_re0_bank[SRAM_LATENCY][1],
     skencode_mem_re0_bank[SRAM_LATENCY][1],  decomp_mem_re0_bank[SRAM_LATENCY][0][1],
     pwr2rnd_mem_re0_bank[SRAM_LATENCY][1]},
    clk, !rst_b, recombine_en_pipe[SRAM_LATENCY])

  abr_prim_alert_pkg::alert_tx_t [NumAlerts-1:0] alert_tx_o;
  logic clk_i;

  assign clk_i = clk;

  `ABR_ASSERT_PRIM_FSM_ERROR_TRIGGER_ALERT(SHA3FsmCheck_A,
  sampler_top_inst.sha3_inst.u_state_regs, alert_tx_o[1])

  `ABR_ASSERT_PRIM_FSM_ERROR_TRIGGER_ALERT(KeccakRoundFsmCheck_A,
  sampler_top_inst.sha3_inst.u_keccak.u_state_regs, alert_tx_o[1])

  `ABR_ASSERT_PRIM_FSM_ERROR_TRIGGER_ALERT(SHA3padFsmCheck_A,
  sampler_top_inst.sha3_inst.u_pad.u_state_regs, alert_tx_o[1])

  `ABR_ASSERT_PRIM_COUNT_ERROR_TRIGGER_ALERT(WrMsgCountCheck_A,
  sampler_top_inst.sha3_inst.u_pad.u_wrmsg_count, alert_tx_o[1])

  `ABR_ASSERT_PRIM_COUNT_ERROR_TRIGGER_ALERT(RoundCountCheck_A,
  sampler_top_inst.sha3_inst.u_keccak.u_round_count, alert_tx_o[1])

endmodule
