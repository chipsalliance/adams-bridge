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
// abr_mlkem_masked_decode.sv
// --------
// First-order masked message decode for ML-KEM decapsulation
// (FIPS 203 Alg. 15, m' = ByteEncode_1(Compress_1(w)), w = v - s^T u).
// The coefficients arrive as two arithmetic shares with
//   w = (w_s0 - w_s1) mod Q,   w_s0 = v - (s^T u)_0,   w_s1 = (s^T u)_1
// so the subtraction of v is done on share 0 only and share 1 is the
// unchanged second share of s^T u (neg1 = 1 in the interval lanes). Each
// message bit is
//   m'_i = [Compress_1(w_i) == 1] = [((w_i - 833) mod Q) < 1664]
// computed as a Boolean sharing by the masked interval lanes of
// abr_mlkem_masked_interval_bank (shared with the ciphertext comparison,
// lane_* ports). Every beat issued to the lanes (lane_valid_o, shares zero in
// all other cycles) has returned (lane_valid_i) before busy_o drops.
// ByteEncode_1 is a per-share packing: the two shares of every message word
// are collected in separate registers and leave the module as two words.
//
// The module observes the compress pass that reads the shares (one beat =
// LANES coefficients, coefficient LANES*j + l in lane l of beat j). Message
// bit i is bit i mod WORD_W of word i / WORD_W (LSB-first, as the compress
// engine packs Compress_1 output). One word is emitted per WORD_W/LANES beats
// (wr_en_o pulse, shares in wr_s0_o / wr_s1_o); done_o follows the last
// word once the compress pass has also completed. The word registers are
// cleared in the cycle after each write.
//
// The lanes draw their randomness in the bank while busy_o is set.
// Control, counters and the word index are public.
//
//======================================================================

`include "abr_prim_assert.sv"

module abr_mlkem_masked_decode #(
  parameter int unsigned Q       = 3329,
  parameter int unsigned QW      = 12,
  parameter int unsigned LANES   = 4,
  parameter int unsigned SLOT_W  = 24,
  parameter int unsigned WORD_W  = 32,
  parameter int unsigned N       = 256,
  localparam int unsigned NWORDS  = N / WORD_W,
  localparam int unsigned WI_W    = (NWORDS > 1) ? $clog2(NWORDS) : 1
) (
  input  wire                      clk_i,
  input  wire                      rst_b,
  input  wire                      zeroize_i,
  // public control of the compress pass
  input  wire                      dec_mode_i,
  input  wire                      cmp_enable_i,
  input  wire                      cmp_done_i,
  // shared coefficients (w_s0, w_s1)
  input  wire                      share_valid_i,
  input  wire  [LANES*SLOT_W-1:0]  share0_i,
  input  wire  [LANES*SLOT_W-1:0]  share1_i,
  // masked interval lanes (abr_mlkem_masked_interval_bank, neg1 = 1)
  output logic                     lane_valid_o,
  output logic [LANES*QW-1:0]      lane_s0_o,
  output logic [LANES*QW-1:0]      lane_s1_o,
  output logic [QW-1:0]            lane_lo_o,
  output logic [QW-1:0]            lane_len_o,
  input  wire                      lane_valid_i,
  input  wire  [LANES-1:0]         lane_match_s0_i,
  input  wire  [LANES-1:0]         lane_match_s1_i,
  output logic                     busy_o,
  output logic                     wr_en_o,
  output logic [WI_W-1:0]          wr_idx_o,
  output logic [WORD_W-1:0]        wr_s0_o,
  output logic [WORD_W-1:0]        wr_s1_o,
  output logic                     done_o
);

  localparam int unsigned BPW    = WORD_W / LANES;     // beats per word
  localparam int unsigned NBEATS = N / LANES;
  localparam int unsigned BW_W   = (BPW > 1) ? $clog2(BPW) : 1;
  localparam int unsigned BC_W   = $clog2(NBEATS + 2);
  localparam int unsigned WC_W   = $clog2(NWORDS + 1);
  localparam int unsigned IF_W   = 6;

  typedef enum logic [1:0] {
    DEC_IDLE  = 2'd0,
    DEC_RUN   = 2'd1,
    DEC_CLEAR = 2'd2
  } dec_state_e;

  dec_state_e state_q, state_d;

  logic start, in_v;
  logic cmp_done_seen_q;
  logic [BC_W-1:0] beats_q;
  logic [WC_W-1:0] words_q;
  logic [IF_W-1:0] inflight_q;
  logic finish;

  assign start  = dec_mode_i & cmp_enable_i & (state_q == DEC_IDLE);
  assign in_v   = share_valid_i & dec_mode_i & (state_q == DEC_RUN);
  assign busy_o = (state_q != DEC_IDLE);

  // ---------------- public interval bounds of code 1 for d = 1 ----------------
  logic [QW-1:0] lo, len;
  abr_mlkem_interval_bounds #(
    .Q    (Q),
    .QW   (QW),
    .DMAX (1)
  ) u_bounds (
    .code_i (1'b1),
    .d_i    (1'b1),
    .lo_o   (lo),
    .len_o  (len)
  );

  // ---------------- masked interval lanes (in the shared bank) ----------------
  logic [LANES-1:0] m_s0, m_s1;

  for (genvar l = 0; l < LANES; l++) begin : g_lane_in
    assign lane_s0_o[l*QW +: QW] = in_v ? share0_i[l*SLOT_W +: QW] : '0;
    assign lane_s1_o[l*QW +: QW] = in_v ? share1_i[l*SLOT_W +: QW] : '0;
  end
  assign lane_valid_o = in_v;
  assign lane_lo_o    = lo;
  assign lane_len_o   = len;
  assign m_s0         = lane_match_s0_i;
  assign m_s1         = lane_match_s1_i;

  // ---------------- per-share ByteEncode_1 ----------------
  logic [WORD_W-1:0] acc_s0_q, acc_s1_q;
  logic [BW_W-1:0]   bw_q;
  logic [WI_W-1:0]   wi_q;
  logic              word_last;

  assign word_last = lane_valid_i & (bw_q == BW_W'(BPW-1));

  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      acc_s0_q <= '0;
      acc_s1_q <= '0;
      bw_q     <= '0;
      wi_q     <= '0;
      wr_en_o  <= 1'b0;
      wr_idx_o <= '0;
      wr_s0_o  <= '0;
      wr_s1_o  <= '0;
    end else if (zeroize_i || (state_q == DEC_CLEAR)) begin
      acc_s0_q <= '0;
      acc_s1_q <= '0;
      bw_q     <= '0;
      wi_q     <= '0;
      wr_en_o  <= 1'b0;
      wr_idx_o <= '0;
      wr_s0_o  <= '0;
      wr_s1_o  <= '0;
    end else begin
      wr_en_o <= word_last;
      if (lane_valid_i) begin
        bw_q <= word_last ? '0 : bw_q + 1'b1;
      end
      if (word_last) begin
        acc_s0_q <= '0;
        acc_s1_q <= '0;
        wr_s0_o  <= acc_s0_q | (WORD_W'(m_s0) << (LANES*(BPW-1)));
        wr_s1_o  <= acc_s1_q | (WORD_W'(m_s1) << (LANES*(BPW-1)));
        wr_idx_o <= wi_q;
        wi_q     <= wi_q + 1'b1;
      end else begin
        if (lane_valid_i) begin
          acc_s0_q <= acc_s0_q | (WORD_W'(m_s0) << (LANES*bw_q));
          acc_s1_q <= acc_s1_q | (WORD_W'(m_s1) << (LANES*bw_q));
        end
        wr_s0_o <= '0;
        wr_s1_o <= '0;
      end
    end
  end

  // ---------------- public sequencing ----------------
  assign finish = (state_q == DEC_RUN) & cmp_done_seen_q & (inflight_q == '0) &
                  (words_q == WC_W'(NWORDS)) & ~wr_en_o;

  always_comb begin
    state_d = state_q;
    unique case (state_q)
      DEC_IDLE:  if (start)  state_d = DEC_RUN;
      DEC_RUN:   if (finish) state_d = DEC_CLEAR;
      DEC_CLEAR: state_d = DEC_IDLE;
      default:   state_d = DEC_IDLE;
    endcase
  end

  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      state_q         <= DEC_IDLE;
      cmp_done_seen_q <= 1'b0;
      beats_q         <= '0;
      words_q         <= '0;
      inflight_q      <= '0;
      done_o          <= 1'b0;
    end else if (zeroize_i) begin
      state_q         <= DEC_IDLE;
      cmp_done_seen_q <= 1'b0;
      beats_q         <= '0;
      words_q         <= '0;
      inflight_q      <= '0;
      done_o          <= 1'b0;
    end else begin
      state_q    <= state_d;
      done_o     <= finish;
      inflight_q <= inflight_q + IF_W'(in_v) - IF_W'(lane_valid_i);
      if (start) begin
        cmp_done_seen_q <= 1'b0;
        beats_q         <= '0;
        words_q         <= '0;
      end else begin
        if (dec_mode_i && cmp_done_i && (state_q == DEC_RUN)) cmp_done_seen_q <= 1'b1;
        if (in_v && (beats_q != '1)) beats_q <= beats_q + 1'b1;
        if (wr_en_o) words_q <= words_q + 1'b1;
      end
    end
  end

  // ---------------- checks (public signals only) ----------------
  `ABR_ASSERT(DecShareInRun_A, share_valid_i && dec_mode_i |-> (state_q == DEC_RUN), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(DecNoRestart_A, dec_mode_i && cmp_enable_i |-> (state_q == DEC_IDLE), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(DecInflightBound_A, inflight_q <= IF_W'(QW + 5), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(DecBeatCount_A, finish |-> (beats_q == BC_W'(NBEATS)), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(DecNoExtraBeat_A, in_v |-> (beats_q < BC_W'(NBEATS)), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(DecWordKnown_A, wr_en_o |-> !$isunknown({wr_s0_o, wr_s1_o, wr_idx_o}), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(DecLaneResultBusy_A, lane_valid_i |-> busy_o && (inflight_q != '0), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(DecIdleNoInflight_A, !busy_o |-> (inflight_q == '0), clk_i, !rst_b || zeroize_i)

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
  `ABR_ASSERT(DecShare0Canon_A, in_v |-> shares_canon(share0_i), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(DecShare1Canon_A, in_v |-> shares_canon(share1_i), clk_i, !rst_b || zeroize_i)
  // Unmasked reference: every input beat is recombined as (s0 - s1) mod Q,
  // compressed with the FIPS 203 Compress_1 formula and packed by input
  // position; each emitted word must recombine to it. Independent of the
  // interval bounds, lanes and packing registers.
  function automatic logic ref_bit(input logic [QW-1:0] s0, input logic [QW-1:0] s1);
    int unsigned a, c;
    a = (32'(s0) + Q - 32'(s1)) % Q;
    c = (((a << 2) + Q) / (2*Q)) % 2;
    return c[0];
  endfunction
  logic [N-1:0] sva_ref_q;
  always_ff @(posedge clk_i) begin
    if (start) begin
      sva_ref_q <= '0;
    end else if (in_v) begin
      for (int l = 0; l < LANES; l++) begin
        sva_ref_q[beats_q*LANES + l] <= ref_bit(share0_i[l*SLOT_W +: QW], share1_i[l*SLOT_W +: QW]);
      end
    end
  end
  `ABR_ASSERT(DecRefMatch_A, wr_en_o |-> ((wr_s0_o ^ wr_s1_o) == sva_ref_q[wr_idx_o*WORD_W +: WORD_W]), clk_i, !rst_b || zeroize_i)
  `ABR_COVER(DecWord_C, wr_en_o, clk_i, !rst_b)
  `ABR_COVER(DecDone_C, done_o, clk_i, !rst_b)
  `ABR_COVER(DecCmpBeforeLastWord_C, cmp_done_seen_q && wr_en_o && (words_q == WC_W'(NWORDS-1)), clk_i, !rst_b)
`endif

endmodule
