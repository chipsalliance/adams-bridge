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
// abr_mlkem_masked_eq_acc.sv
// --------
// First-order masked equality accumulator for the ciphertext comparison:
//   eq = AND over all beats and lanes of match[l]   (Boolean shared)
// and eq is forced to a sharing of 0 when the public beat count differs
// from exp_count_i (fail-safe towards implicit rejection).
//
// Per lane: one free-running DOM AND (abr_prim_dom_and_2share, Pipeline=1)
// and two accumulators used on alternate beats. The DOM result of a beat is
// written into its accumulator one cycle later (compression register), so
// consecutive DOM operations never combine a sharing with the DOM registers
// that produced it. Feeding the DOM output straight back into the DOM, or
// enable-gating the lane DOM (which holds a0*b1 ^ z next to the accumulator
// that consumed it), leaks under glitch+transition probing.
//
// finish_i starts a log2(2*LANES)-level DOM tree over the 2*LANES
// accumulators. eq_valid_o rises LOG2(2*LANES)+1 cycles after finish_i
// and eq_s0_o/eq_s1_o hold until start_i or zeroize_i.
//
// Protocol (public control):
//   start_i (1 cycle) -> valid_i beats (bubbles allowed) -> finish_i (1 cycle,
//   at least one cycle after the last valid_i) -> wait for eq_valid_o.
//   z_acc_i / z_tree_i carry fresh random bits every cycle.
//
//======================================================================

`include "abr_prim_assert.sv"

module abr_mlkem_masked_eq_acc #(
  parameter int unsigned LANES = 4,      // power of two
  parameter int unsigned CW    = 16,     // beat counter width
  localparam int unsigned NT   = 2*LANES - 1,
  localparam int unsigned LV   = $clog2(2*LANES)
) (
  input  wire                clk_i,
  input  wire                rst_b,
  input  wire                zeroize_i,
  input  wire                start_i,
  input  wire                valid_i,
  input  wire                finish_i,
  input  wire  [CW-1:0]      exp_count_i,  // public, expected number of valid beats
  input  wire  [LANES-1:0]   match_s0_i,
  input  wire  [LANES-1:0]   match_s1_i,
  input  wire  [LANES-1:0]   z_acc_i,
  input  wire  [NT-1:0]      z_tree_i,
  output logic               eq_valid_o,
  output logic               eq_s0_o,
  output logic               eq_s1_o
);

  logic clr;
  assign clr = zeroize_i | start_i;

  // ---------------- public control ----------------
  logic          par_q, pq_q, v_q;
  logic [CW-1:0] cnt_q;
  logic [LV:0]   fin_q;          // fin_q[k] = finish_i delayed by k+1 cycles

  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      par_q <= 1'b0;
      pq_q  <= 1'b0;
      v_q   <= 1'b0;
      cnt_q <= '0;
      fin_q <= '0;
    end else if (clr) begin
      par_q <= 1'b0;
      pq_q  <= 1'b0;
      v_q   <= 1'b0;
      cnt_q <= '0;
      fin_q <= '0;
    end else begin
      par_q <= par_q ^ valid_i;
      pq_q  <= par_q;
      v_q   <= valid_i;
      if (valid_i && (cnt_q != '1)) begin
        cnt_q <= cnt_q + 1'b1;
      end
      fin_q <= {fin_q[LV-1:0], finish_i};
    end
  end

  // ---------------- per-lane accumulation ----------------
  logic [LANES-1:0] acc0_s0, acc0_s1, acc1_s0, acc1_s1;

  for (genvar l = 0; l < LANES; l++) begin : g_lane
    logic [1:0] acc_s0_q, acc_s1_q;    // [parity]
    logic       a_s0, a_s1, q_s0, q_s1;

    assign a_s0 = par_q ? acc_s0_q[1] : acc_s0_q[0];
    assign a_s1 = par_q ? acc_s1_q[1] : acc_s1_q[0];

    abr_prim_dom_and_2share #(
      .DW       (1),
      .Pipeline (1'b1)
    ) u_acc (
      .clk_i     (clk_i),
      .rst_b     (rst_b),
      .a0_i      (a_s0),
      .a1_i      (a_s1),
      .b0_i      (match_s0_i[l]),
      .b1_i      (match_s1_i[l]),
      .z_valid_i (1'b1),
      .zeroize_i (clr),
      .z_i       (z_acc_i[l]),
      .q0_o      (q_s0),
      .q1_o      (q_s1),
      .prd_o     ()
    );

    // Accumulators start as the trivial sharing (1, 0) of "all equal".
    always_ff @(posedge clk_i or negedge rst_b) begin
      if (!rst_b) begin
        acc_s0_q <= 2'b11;
        acc_s1_q <= 2'b00;
      end else if (clr) begin
        acc_s0_q <= 2'b11;
        acc_s1_q <= 2'b00;
      end else if (v_q) begin
        acc_s0_q[pq_q] <= q_s0;
        acc_s1_q[pq_q] <= q_s1;
      end
    end

    assign acc0_s0[l] = acc_s0_q[0];
    assign acc0_s1[l] = acc_s1_q[0];
    assign acc1_s0[l] = acc_s0_q[1];
    assign acc1_s1[l] = acc_s1_q[1];
  end

  // ---------------- final DOM AND tree ----------------
  // Node layout: level k occupies [2*LANES - (2*LANES >> k) +: LANES >> k].
  logic [NT-1:0] t_s0, t_s1;

  for (genvar k = 0; k < LV; k++) begin : g_lvl
    localparam int unsigned W    = LANES >> k;
    localparam int unsigned OFF  = 2*LANES - ((2*LANES) >> k);
    localparam int unsigned POFF = (k == 0) ? 0 : 2*LANES - ((2*LANES) >> ((k == 0) ? 0 : k-1));
    logic [W-1:0] a_s0, a_s1, b_s0, b_s1;

    if (k == 0) begin : g_leaf
      assign a_s0 = acc0_s0;
      assign a_s1 = acc0_s1;
      assign b_s0 = acc1_s0;
      assign b_s1 = acc1_s1;
    end else begin : g_node
      for (genvar i = 0; i < W; i++) begin : g_in
        assign a_s0[i] = t_s0[POFF + 2*i];
        assign a_s1[i] = t_s1[POFF + 2*i];
        assign b_s0[i] = t_s0[POFF + 2*i + 1];
        assign b_s1[i] = t_s1[POFF + 2*i + 1];
      end
    end

    abr_prim_dom_and_2share #(
      .DW       (W),
      .Pipeline (1'b1)
    ) u_tree (
      .clk_i     (clk_i),
      .rst_b     (rst_b),
      .a0_i      (a_s0),
      .a1_i      (a_s1),
      .b0_i      (b_s0),
      .b1_i      (b_s1),
      .z_valid_i (fin_q[k]),
      .zeroize_i (clr),
      .z_i       (z_tree_i[OFF +: W]),
      .q0_o      (t_s0[OFF +: W]),
      .q1_o      (t_s1[OFF +: W]),
      .prd_o     ()
    );
  end

  // ---------------- output ----------------
  logic cnt_ok;
  logic eq_s0_q, eq_s1_q, eq_valid_q;

  assign cnt_ok = (cnt_q == exp_count_i);

  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      eq_s0_q    <= 1'b0;
      eq_s1_q    <= 1'b0;
      eq_valid_q <= 1'b0;
    end else if (clr) begin
      eq_s0_q    <= 1'b0;
      eq_s1_q    <= 1'b0;
      eq_valid_q <= 1'b0;
    end else if (fin_q[LV]) begin
      eq_s0_q    <= cnt_ok & t_s0[NT-1];
      eq_s1_q    <= cnt_ok & t_s1[NT-1];
      eq_valid_q <= 1'b1;
    end
  end

  assign eq_valid_o = eq_valid_q;
  assign eq_s0_o    = eq_s0_q;
  assign eq_s1_o    = eq_s1_q;

  // ---------------- protocol checks ----------------
  `ABR_ASSERT(EqAccNoValidWhileFinishing_A, (finish_i || (|fin_q)) |-> !valid_i, clk_i, !rst_b)
  `ABR_ASSERT(EqAccNoStartWithValid_A, start_i |-> !valid_i && !finish_i, clk_i, !rst_b)
  `ABR_ASSERT(EqAccNoValidAfterDone_A, eq_valid_q |-> !valid_i, clk_i, !rst_b)

endmodule
