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
//
//======================================================================
//
// abr_mlkem_masked_ct_check.sv
// --------
// First-order masked ciphertext comparison for ML-KEM decapsulation
// (FIPS 203 Alg. 18, c == c'). The re-encrypted u' and v' coefficients stay
// arithmetically shared; the received ciphertext c is public. For every
// coefficient a with code x = c[i]:
//   match = [Compress_d(a) == x] = [((a - lo(x, d)) mod Q) < len(x, d)]
// is computed by the masked interval lanes of abr_mlkem_masked_interval_bank
// (shared with the message decode, lane_* ports), and the Boolean-shared
// matches of all beats are ANDed by abr_mlkem_masked_eq_acc. Only the final
// one-bit sharing of eq leaves this module and the lane bank.
//
// The module observes the existing compare-mode COMPRESS_R pass of the
// compress engine, which reads the shares from memory and the ciphertext
// words from the API memory:
//   share_valid_i / share{0,1}_i : one beat = LANES coefficients (SLOT_W-bit
//                                  slots, value in [QW-1:0], < Q per share)
//   code_valid_i / code_i        : ciphertext words, LSB-first packing of
//                                  LANES*d-bit groups (coefficient 0 at bit 0)
// Codes always lag their shares (the words are produced from the beats), so
// shares wait in a small FIFO until the matching code group is complete.
//
// Two segments make up one check: u' (d = du, k polynomials) and v'
// (d = dv, one polynomial). The public module rank k_i selects the FIPS 203
// parameter set (Table 2): du = 11 and dv = 5 for k = 4 (ML-KEM-1024),
// du = 10 and dv = 4 for k = 2 or 3 (ML-KEM-512/768); a check spans
// (k + 1) * N / LANES beats. The compress-mode codes of the four degrees are
// parameters. The check owns rand_i and the lane bank from the first segment
// start until the result has been delivered (busy_o); rand_i is ignored
// otherwise. Every beat issued to the lanes (lane_valid_o, shares zero in all
// other cycles) has returned (lane_valid_i) before busy_o drops.
// After the result pulse, the accumulator is restarted and the FIFO zeroed,
// so no share of the comparison stays in the module.
//
// rand_i layout (fresh every cycle while busy_o; the lanes draw theirs in
// the bank):
//   [0 +: LANES]                    eq_acc z_acc
//   [LANES +: NT]                   eq_acc z_tree
//
// Control, segment boundaries, codes and beat counts are public.
//
//======================================================================

`include "abr_prim_assert.sv"

module abr_mlkem_masked_ct_check #(
  parameter int unsigned Q          = 3329,
  parameter int unsigned QW         = 12,
  parameter int unsigned LANES      = 4,
  parameter int unsigned SLOT_W     = 24,
  parameter int unsigned WORD_W     = 32,
  parameter int unsigned N          = 256,
  parameter int unsigned MODE_W     = 3,
  parameter logic [MODE_W-1:0] MODE_DU11 = MODE_W'(2),
  parameter logic [MODE_W-1:0] MODE_DV5  = MODE_W'(1),
  parameter logic [MODE_W-1:0] MODE_DU10 = MODE_W'(5),
  parameter logic [MODE_W-1:0] MODE_DV4  = MODE_W'(4),
  parameter int unsigned FIFO_DEPTH = 8,
  localparam int unsigned NT        = 2*LANES - 1,
  localparam int unsigned RAND_W    = LANES + NT
) (
  input  wire                      clk_i,
  input  wire                      rst_b,
  input  wire                      zeroize_i,
  // public control of the compress pass
  input  wire                      ct_mode_i,     // decaps ciphertext compare active
  input  wire                      cmp_enable_i,
  input  wire                      cmp_done_i,
  input  wire  [MODE_W-1:0]        cmp_mode_i,
  input  wire  [2:0]               k_i,           // module rank (2, 3 or 4), stable while busy_o
  // shared re-encrypted coefficients
  input  wire                      share_valid_i,
  input  wire  [LANES*SLOT_W-1:0]  share0_i,
  input  wire  [LANES*SLOT_W-1:0]  share1_i,
  // public ciphertext words
  input  wire                      code_valid_i,
  input  wire  [WORD_W-1:0]        code_i,
  input  wire  [RAND_W-1:0]        rand_i,
  // masked interval lanes (abr_mlkem_masked_interval_bank, neg1 = 0)
  output logic                     lane_valid_o,
  output logic [LANES*QW-1:0]      lane_s0_o,
  output logic [LANES*QW-1:0]      lane_s1_o,
  output logic [LANES*QW-1:0]      lane_lo_o,
  output logic [LANES*QW-1:0]      lane_len_o,
  input  wire                      lane_valid_i,
  input  wire  [LANES-1:0]         lane_match_s0_i,
  input  wire  [LANES-1:0]         lane_match_s1_i,
  output logic                     busy_o,
  output logic                     result_valid_o,
  output logic                     eq_s0_o,
  output logic                     eq_s1_o
);

  // FIPS 203 Table 2 compression degrees: (du, dv) = (11, 5) for k = 4,
  // (10, 4) for k = 2 and 3.
  localparam int unsigned DU_HI = 11;
  localparam int unsigned DV_HI = 5;
  localparam int unsigned DU_LO = 10;
  localparam int unsigned DV_LO = 4;
  localparam int unsigned K_MAX = 4;
  localparam int unsigned BPP   = N / LANES;   // beats per polynomial
  localparam int unsigned GU    = LANES*DU_HI;
  localparam int unsigned CB_W  = GU + WORD_W + 4;
  localparam int unsigned CB_PW = $clog2(CB_W + WORD_W + 1);
  localparam int unsigned FP_W  = (FIFO_DEPTH > 1) ? $clog2(FIFO_DEPTH) : 1;
  localparam int unsigned FC_W  = $clog2(FIFO_DEPTH + 1);
  localparam int unsigned DW    = $clog2(DU_HI + 1);
  localparam int unsigned BC_W  = $clog2((K_MAX + 1)*BPP + 2);
  localparam int unsigned IF_W  = 6;

  typedef enum logic [2:0] {
    CT_IDLE  = 3'd0,
    CT_RUN   = 3'd1,
    CT_DRAIN = 3'd2,
    CT_WAIT  = 3'd3,
    CT_CLEAR = 3'd4
  } ct_state_e;

  ct_state_e state_q, state_d;

  logic seg_start, seg_done;
  logic push, pop;
  logic eq_start, eq_finish;
  logic eq_valid, eq_s0, eq_s1;
  logic d_is_u_q;

  // ---------------- public parameter-set selection ----------------
  logic              k_hi;
  logic [DW-1:0]     du, dv, d_cur;
  logic [MODE_W-1:0] mode_du, mode_dv;
  logic [BC_W-1:0]   exp_beats;

  assign k_hi      = (k_i == 3'(K_MAX));
  assign du        = k_hi ? DW'(DU_HI) : DW'(DU_LO);
  assign dv        = k_hi ? DW'(DV_HI) : DW'(DV_LO);
  assign mode_du   = k_hi ? MODE_DU11 : MODE_DU10;
  assign mode_dv   = k_hi ? MODE_DV5  : MODE_DV4;
  assign exp_beats = BC_W'((32'(k_i) + 1) * BPP);
  assign d_cur     = d_is_u_q ? du : dv;

  assign seg_start = ct_mode_i & cmp_enable_i;
  assign seg_done  = ct_mode_i & cmp_done_i;
  assign busy_o    = (state_q != CT_IDLE);

  // ---------------- share FIFO (secret, share-separated) ----------------
  logic [LANES*QW-1:0] f_s0 [FIFO_DEPTH];
  logic [LANES*QW-1:0] f_s1 [FIFO_DEPTH];
  logic [FP_W-1:0]     wr_ptr_q, rd_ptr_q;
  logic [FC_W-1:0]     f_cnt_q;
  logic [LANES*QW-1:0] in_s0, in_s1;

  for (genvar l = 0; l < LANES; l++) begin : g_pack
    assign in_s0[l*QW +: QW] = share0_i[l*SLOT_W +: QW];
    assign in_s1[l*QW +: QW] = share1_i[l*SLOT_W +: QW];
  end

  assign push = share_valid_i & ct_mode_i & (state_q == CT_RUN);

  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      for (int k = 0; k < FIFO_DEPTH; k++) begin
        f_s0[k] <= '0;
        f_s1[k] <= '0;
      end
      wr_ptr_q <= '0;
      rd_ptr_q <= '0;
      f_cnt_q  <= '0;
    end else if (zeroize_i || (state_q == CT_CLEAR)) begin
      for (int k = 0; k < FIFO_DEPTH; k++) begin
        f_s0[k] <= '0;
        f_s1[k] <= '0;
      end
      wr_ptr_q <= '0;
      rd_ptr_q <= '0;
      f_cnt_q  <= '0;
    end else begin
      if (push) begin
        f_s0[wr_ptr_q] <= in_s0;
        f_s1[wr_ptr_q] <= in_s1;
        wr_ptr_q       <= (wr_ptr_q == FP_W'(FIFO_DEPTH-1)) ? '0 : wr_ptr_q + 1'b1;
      end
      if (pop) begin
        rd_ptr_q <= (rd_ptr_q == FP_W'(FIFO_DEPTH-1)) ? '0 : rd_ptr_q + 1'b1;
      end
      f_cnt_q <= f_cnt_q + FC_W'(push) - FC_W'(pop);
    end
  end

  // ---------------- public code unpacker ----------------
  logic [CB_W-1:0]  cb_q, cb_base;
  logic [CB_PW-1:0] cb_cnt_q, cb_cnt_base, cb_cnt_d;
  logic [CB_PW-1:0] grp_w;
  logic             grp_ready;
  logic             code_in;

  assign grp_w     = CB_PW'(LANES) * CB_PW'(d_cur);
  assign grp_ready = (cb_cnt_q >= grp_w);
  assign pop       = grp_ready & (f_cnt_q != '0);
  assign code_in   = code_valid_i & ct_mode_i & (state_q == CT_RUN);

  always_comb begin
    cb_base     = cb_q;
    cb_cnt_base = cb_cnt_q;
    if (pop) begin
      unique case (d_cur)
        DW'(DU_HI): cb_base = CB_W'(cb_q >> (LANES*DU_HI));
        DW'(DU_LO): cb_base = CB_W'(cb_q >> (LANES*DU_LO));
        DW'(DV_HI): cb_base = CB_W'(cb_q >> (LANES*DV_HI));
        DW'(DV_LO): cb_base = CB_W'(cb_q >> (LANES*DV_LO));
        default:    cb_base = '0;
      endcase
      cb_cnt_base = cb_cnt_q - grp_w;
    end
    cb_cnt_d = cb_cnt_base + (code_in ? CB_PW'(WORD_W) : '0);
  end

  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      cb_q     <= '0;
      cb_cnt_q <= '0;
      d_is_u_q <= 1'b0;
    end else if (zeroize_i || (state_q == CT_CLEAR)) begin
      cb_q     <= '0;
      cb_cnt_q <= '0;
      d_is_u_q <= 1'b0;
    end else begin
      if (code_in) begin
        cb_q <= cb_base | (CB_W'(code_i) << cb_cnt_base);
      end else begin
        cb_q <= cb_base;
      end
      cb_cnt_q <= cb_cnt_d;
      if (seg_start) begin
        d_is_u_q <= (cmp_mode_i == mode_du);
      end
    end
  end

  // ---------------- per-lane interval bounds (public) ----------------
  logic [LANES-1:0][QW-1:0] lo, len;

  for (genvar l = 0; l < LANES; l++) begin : g_bounds
    // Code group of lane l at the current degree (LSB-first packing), zero-extended.
    logic [DU_HI-1:0] code_l;
    always_comb begin
      unique case (d_cur)
        DW'(DU_HI): code_l = DU_HI'(cb_q[l*DU_HI +: DU_HI]);
        DW'(DU_LO): code_l = DU_HI'(cb_q[l*DU_LO +: DU_LO]);
        DW'(DV_HI): code_l = DU_HI'(cb_q[l*DV_HI +: DV_HI]);
        DW'(DV_LO): code_l = DU_HI'(cb_q[l*DV_LO +: DV_LO]);
        default:    code_l = '0;
      endcase
    end
    abr_mlkem_interval_bounds #(
      .Q    (Q),
      .QW   (QW),
      .DMAX (DU_HI)
    ) u_bounds (
      .code_i (code_l),
      .d_i    (d_cur),
      .lo_o   (lo[l]),
      .len_o  (len[l])
    );
  end

  // ---------------- masked interval lanes (in the shared bank) ----------------
  logic [RAND_W-1:0]  rnd;
  logic [LANES*QW-1:0] h_s0, h_s1;

  assign rnd  = busy_o ? rand_i : '0;
  assign h_s0 = pop ? f_s0[rd_ptr_q] : '0;
  assign h_s1 = pop ? f_s1[rd_ptr_q] : '0;

  assign lane_valid_o = pop;
  assign lane_s0_o    = h_s0;
  assign lane_s1_o    = h_s1;
  assign lane_lo_o    = lo;
  assign lane_len_o   = len;

  // ---------------- masked AND over all beats ----------------
  abr_mlkem_masked_eq_acc #(
    .LANES (LANES),
    .CW    (16)
  ) u_eq (
    .clk_i       (clk_i),
    .rst_b       (rst_b),
    .zeroize_i   (zeroize_i),
    .start_i     (eq_start),
    .valid_i     (lane_valid_i),
    .finish_i    (eq_finish),
    .exp_count_i (16'(exp_beats)),
    .match_s0_i  (lane_match_s0_i),
    .match_s1_i  (lane_match_s1_i),
    .z_acc_i     (rnd[0 +: LANES]),
    .z_tree_i    (rnd[LANES +: NT]),
    .eq_valid_o  (eq_valid),
    .eq_s0_o     (eq_s0),
    .eq_s1_o     (eq_s1)
  );

  // ---------------- public sequencing ----------------
  logic [IF_W-1:0] inflight_q;
  logic [BC_W-1:0] beats_q;
  logic            drained;

  assign drained = (f_cnt_q == '0) && (cb_cnt_q == '0) && (inflight_q == '0);

  always_comb begin
    state_d   = state_q;
    eq_start  = 1'b0;
    eq_finish = 1'b0;
    unique case (state_q)
      CT_IDLE: begin
        if (seg_start) begin
          eq_start = 1'b1;
          state_d  = CT_RUN;
        end
      end
      CT_RUN: begin
        if (seg_done && !d_is_u_q) begin
          state_d = CT_DRAIN;
        end
      end
      CT_DRAIN: begin
        if (drained) begin
          eq_finish = 1'b1;
          state_d   = CT_WAIT;
        end
      end
      CT_WAIT: begin
        if (eq_valid) begin
          state_d = CT_CLEAR;
        end
      end
      CT_CLEAR: begin
        eq_start = 1'b1;
        state_d  = CT_IDLE;
      end
      default: state_d = CT_IDLE;
    endcase
  end

  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      state_q    <= CT_IDLE;
      inflight_q <= '0;
      beats_q    <= '0;
    end else if (zeroize_i) begin
      state_q    <= CT_IDLE;
      inflight_q <= '0;
      beats_q    <= '0;
    end else begin
      state_q    <= state_d;
      inflight_q <= inflight_q + IF_W'(pop) - IF_W'(lane_valid_i);
      if (eq_start) begin
        beats_q <= '0;
      end else if (pop && (beats_q != '1)) begin
        beats_q <= beats_q + 1'b1;
      end
    end
  end

  assign result_valid_o = (state_q == CT_WAIT) & eq_valid;
  assign eq_s0_o        = result_valid_o & eq_s0;
  assign eq_s1_o        = result_valid_o & eq_s1;

  // ---------------- checks (public signals only) ----------------
  `ABR_ASSERT(CtRank_A, seg_start || busy_o |-> (k_i >= 3'd2) && (k_i <= 3'(K_MAX)), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtRankStable_A, busy_o && $past(busy_o) |-> $stable(k_i), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtSegMode_A, seg_start |-> (cmp_mode_i == mode_du) || (cmp_mode_i == mode_dv), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtSegOrderU_A, seg_start && (state_q == CT_IDLE) |-> (cmp_mode_i == mode_du), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtSegOrderV_A, seg_start && (state_q != CT_IDLE) |->
    (state_q == CT_RUN) && d_is_u_q && (cmp_mode_i == mode_dv), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtSegStartEmpty_A, seg_start |-> (f_cnt_q == '0) && (cb_cnt_q == '0), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtShareInRun_A, share_valid_i && ct_mode_i |-> (state_q == CT_RUN), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtCodeInRun_A, code_valid_i && ct_mode_i |-> (state_q == CT_RUN), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtFifoNoOverflow_A, push && !pop |-> (f_cnt_q < FC_W'(FIFO_DEPTH)), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtCodeNoOverflow_A, cb_cnt_d <= CB_PW'(CB_W), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtCodeNoStarve_A, grp_ready |-> (f_cnt_q != '0), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtInflightBound_A, inflight_q <= IF_W'(QW + 5), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtBeatCount_A, eq_finish |-> (beats_q == exp_beats), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtResultKnown_A, result_valid_o |-> !$isunknown({eq_s0, eq_s1}), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtRandKnown_A, busy_o |-> !$isunknown(rand_i), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtLaneResultBusy_A, lane_valid_i |-> busy_o && (inflight_q != '0), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtIdleNoInflight_A, !busy_o |-> (inflight_q == '0), clk_i, !rst_b || zeroize_i)

`ifndef SYNTHESIS
  // Simulation-only range check on the incoming shares (each < Q, upper
  // slot bits zero). The two shares are only ever inspected separately.
  function automatic logic shares_canon(input logic [LANES*SLOT_W-1:0] s);
    logic ok;
    ok = 1'b1;
    for (int l = 0; l < LANES; l++) begin
      ok &= (s[l*SLOT_W +: SLOT_W] < SLOT_W'(Q));
    end
    return ok;
  endfunction
  `ABR_ASSERT(CtShare0Canon_A, push |-> shares_canon(share0_i), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtShare1Canon_A, push |-> shares_canon(share1_i), clk_i, !rst_b || zeroize_i)
  // Unmasked reference over the same beat/code pairing: each popped beat is
  // recombined, compressed (FIPS 203 Compress_d) and compared with the code
  // bits read directly from the code buffer, lane by lane. Independent of the
  // interval bounds, lanes and accumulator; shares the FIFO/unpacker pairing.
  function automatic logic [LANES-1:0] ref_lane_match(input logic [LANES*QW-1:0] s0,
                                                      input logic [LANES*QW-1:0] s1,
                                                      input logic [CB_W-1:0]     cb,
                                                      input int unsigned         d);
    logic [LANES-1:0] ok;
    int unsigned a, c, x;
    for (int l = 0; l < LANES; l++) begin
      a = (32'(s0[l*QW +: QW]) + 32'(s1[l*QW +: QW])) % Q;
      c = (((a << (d + 1)) + Q) / (2*Q)) % (32'd1 << d);
      x = 32'((cb >> (l*d)) & ((CB_W'(1) << d) - 1'b1));
      ok[l] = (c == x);
    end
    return ok;
  endfunction
  logic sva_ref_fail_q;
  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      sva_ref_fail_q <= 1'b0;
    end else if (zeroize_i || eq_start) begin
      sva_ref_fail_q <= 1'b0;
    end else if (pop && !(&ref_lane_match(h_s0, h_s1, cb_q, 32'(d_cur)))) begin
      sva_ref_fail_q <= 1'b1;
    end
  end
  `ABR_ASSERT(CtRefMatch_A, result_valid_o |-> ((eq_s0 ^ eq_s1) == !sva_ref_fail_q), clk_i, !rst_b || zeroize_i)
  // Per-lane reference at the lane-bank hand-off. CtRefMatch_A only sees the
  // AND over all lanes and beats, so a lane stuck at "equal" is invisible
  // whenever another lane differs (dense rejects) or every lane is equal
  // (accepts). Lane results return in issue order; the per-lane reference
  // of each issued beat waits in a queue until its result returns.
  logic [LANES-1:0] sva_lane_ref_q [2**IF_W];
  logic [IF_W-1:0]  sva_lane_wr_q, sva_lane_rd_q;
  logic [LANES-1:0] sva_lane_match;
  assign sva_lane_match = lane_match_s0_i ^ lane_match_s1_i;
  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      sva_lane_wr_q <= '0;
      sva_lane_rd_q <= '0;
    end else if (zeroize_i) begin
      sva_lane_wr_q <= '0;
      sva_lane_rd_q <= '0;
    end else begin
      if (pop) begin
        sva_lane_ref_q[sva_lane_wr_q] <= ref_lane_match(h_s0, h_s1, cb_q, 32'(d_cur));
        sva_lane_wr_q                 <= sva_lane_wr_q + 1'b1;
      end
      if (lane_valid_i) begin
        sva_lane_rd_q <= sva_lane_rd_q + 1'b1;
      end
    end
  end
  `ABR_ASSERT(CtLaneKnown_A, lane_valid_i |-> !$isunknown({lane_match_s0_i, lane_match_s1_i}), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtLaneRefPending_A, lane_valid_i |-> (sva_lane_wr_q != sva_lane_rd_q), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtLaneRefMatch_A, lane_valid_i |-> (sva_lane_match == sva_lane_ref_q[sva_lane_rd_q]), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(CtLaneRefDone_A, result_valid_o |-> (sva_lane_wr_q == sva_lane_rd_q), clk_i, !rst_b || zeroize_i)
  `ABR_COVER(CtLaneMixed_C, lane_valid_i && (sva_lane_match != '0) && (sva_lane_match != '1), clk_i, !rst_b)
  `ABR_COVER(CtResult_C, result_valid_o, clk_i, !rst_b)
  `ABR_COVER(CtResultEq_C, result_valid_o && (eq_s0 ^ eq_s1), clk_i, !rst_b)
  `ABR_COVER(CtResultNe_C, result_valid_o && !(eq_s0 ^ eq_s1), clk_i, !rst_b)
  `ABR_COVER(CtFifoDeep_C, f_cnt_q >= FC_W'(3), clk_i, !rst_b)
  `ABR_COVER(CtResultK2_C, result_valid_o && (k_i == 3'd2), clk_i, !rst_b)
  `ABR_COVER(CtResultK3_C, result_valid_o && (k_i == 3'd3), clk_i, !rst_b)
  `ABR_COVER(CtResultK4_C, result_valid_o && (k_i == 3'd4), clk_i, !rst_b)
`endif

endmodule
