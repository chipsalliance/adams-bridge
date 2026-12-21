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
// abr_mlkem_masked_interval_bank.sv
// --------
// LANES masked interval lanes (abr_mlkem_masked_interval_lane) shared by the
// two users of the decaps compress pass, which never overlap:
//   ct  : masked ciphertext comparison (abr_mlkem_masked_ct_check),
//         neg1 = 0, per-lane bounds from the ciphertext codes
//   dec : masked message decode (abr_mlkem_masked_decode),
//         neg1 = 1, bounds of code 1 for d = 1
//
// Each user drives its shares only in the cycles it issues a beat (zero
// otherwise), so the lane inputs are the OR of the two requests and the two
// shares are never combined. neg1 and the bounds are public and selected by
// dec_busy_i; the lanes use them in the issue cycle only. A user keeps its
// busy flag until all of its beats have left the lanes (both drain their
// in-flight count before going idle), so the lane outputs are routed by the
// busy flags, and each user only ever sees its own results.
//
// rand_i (fresh every cycle while either user is busy, ignored otherwise):
//   [l*LANE_RW +: LANE_RW]  interval lane l
//
// Control, busy flags and bounds are public.
//
//======================================================================

`include "abr_prim_assert.sv"

module abr_mlkem_masked_interval_bank #(
  parameter int unsigned Q       = 3329,
  parameter int unsigned QW      = 12,
  parameter int unsigned LANES   = 4,
  localparam int unsigned LANE_RW = 5*QW - 1,
  localparam int unsigned RAND_W  = LANES*LANE_RW
) (
  input  wire                      clk_i,
  input  wire                      rst_b,
  input  wire                      zeroize_i,
  // ciphertext comparison (neg1 = 0)
  input  wire                      ct_busy_i,
  input  wire                      ct_valid_i,
  input  wire  [LANES*QW-1:0]      ct_s0_i,
  input  wire  [LANES*QW-1:0]      ct_s1_i,
  input  wire  [LANES*QW-1:0]      ct_lo_i,
  input  wire  [LANES*QW-1:0]      ct_len_i,
  output logic                     ct_valid_o,
  output logic [LANES-1:0]         ct_match_s0_o,
  output logic [LANES-1:0]         ct_match_s1_o,
  // message decode (neg1 = 1, same bounds for all lanes)
  input  wire                      dec_busy_i,
  input  wire                      dec_valid_i,
  input  wire  [LANES*QW-1:0]      dec_s0_i,
  input  wire  [LANES*QW-1:0]      dec_s1_i,
  input  wire  [QW-1:0]            dec_lo_i,
  input  wire  [QW-1:0]            dec_len_i,
  output logic                     dec_valid_o,
  output logic [LANES-1:0]         dec_match_s0_o,
  output logic [LANES-1:0]         dec_match_s1_o,
  input  wire  [RAND_W-1:0]        rand_i
);

  localparam int unsigned LAT = QW + 4;  // abr_mlkem_masked_interval_lane latency

  logic                busy;
  logic [RAND_W-1:0]   rnd;
  logic                in_v;
  logic [LANES*QW-1:0] in_s0, in_s1;
  logic [LANES-1:0]    lane_v, m_s0, m_s1;

  assign busy  = ct_busy_i | dec_busy_i;
  assign rnd   = busy ? rand_i : '0;
  assign in_v  = ct_valid_i | dec_valid_i;
  assign in_s0 = ct_s0_i | dec_s0_i;
  assign in_s1 = ct_s1_i | dec_s1_i;

  for (genvar l = 0; l < LANES; l++) begin : g_lane
    logic [QW-1:0] lo, len;
    assign lo  = dec_busy_i ? dec_lo_i  : ct_lo_i[l*QW +: QW];
    assign len = dec_busy_i ? dec_len_i : ct_len_i[l*QW +: QW];
    abr_mlkem_masked_interval_lane #(
      .Q  (Q),
      .QW (QW)
    ) u_lane (
      .clk_i      (clk_i),
      .rst_b      (rst_b),
      .zeroize_i  (zeroize_i),
      .valid_i    (in_v),
      .a_s0_i     (in_s0[l*QW +: QW]),
      .a_s1_i     (in_s1[l*QW +: QW]),
      .neg1_i     (dec_busy_i),
      .lo_i       (lo),
      .len_i      (len),
      .rnd_i      (rnd[l*LANE_RW +: LANE_RW]),
      .valid_o    (lane_v[l]),
      .match_s0_o (m_s0[l]),
      .match_s1_o (m_s1[l])
    );
  end

  assign ct_valid_o     = lane_v[0] & ct_busy_i;
  assign ct_match_s0_o  = ct_busy_i  ? m_s0 : '0;
  assign ct_match_s1_o  = ct_busy_i  ? m_s1 : '0;
  assign dec_valid_o    = lane_v[0] & dec_busy_i;
  assign dec_match_s0_o = dec_busy_i ? m_s0 : '0;
  assign dec_match_s1_o = dec_busy_i ? m_s1 : '0;

  // ---------------- checks (public signals; shares only compared with zero) ----------------
  `ABR_ASSERT(BankUsersExclusive_A, !(ct_busy_i && dec_busy_i), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(BankCtValidBusy_A, ct_valid_i |-> ct_busy_i, clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(BankDecValidBusy_A, dec_valid_i |-> dec_busy_i, clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(BankCtIdleZero_A, !ct_valid_i |-> (ct_s0_i == '0) && (ct_s1_i == '0), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(BankDecIdleZero_A, !dec_valid_i |-> (dec_s0_i == '0) && (dec_s1_i == '0), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(BankLanesLockstep_A, (lane_v == '0) || (lane_v == '1), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(BankResultOwned_A, lane_v[0] |-> busy, clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(BankRandKnown_A, busy |-> !$isunknown(rand_i), clk_i, !rst_b || zeroize_i)

`ifndef SYNTHESIS
  // Each result goes to the user that issued the beat LAT cycles earlier.
  logic [LAT-1:0] sva_ct_q, sva_dec_q;
  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      sva_ct_q  <= '0;
      sva_dec_q <= '0;
    end else if (zeroize_i) begin
      sva_ct_q  <= '0;
      sva_dec_q <= '0;
    end else begin
      sva_ct_q  <= {sva_ct_q[LAT-2:0], ct_valid_i};
      sva_dec_q <= {sva_dec_q[LAT-2:0], dec_valid_i};
    end
  end
  `ABR_ASSERT(BankCtRoute_A, ct_valid_o == sva_ct_q[LAT-1], clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(BankDecRoute_A, dec_valid_o == sva_dec_q[LAT-1], clk_i, !rst_b || zeroize_i)
  // The lanes get a fresh randomness word in every busy cycle (false-fire
  // probability 2^-236 per cycle).
  `ABR_ASSERT(BankRandFresh_A, busy && $past(busy) |-> (rnd != $past(rnd)), clk_i, !rst_b || zeroize_i)
  `ABR_COVER(BankCt_C, ct_valid_o, clk_i, !rst_b)
  `ABR_COVER(BankDec_C, dec_valid_o, clk_i, !rst_b)
`endif

endmodule
