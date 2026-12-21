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
// abr_mlkem_masked_interval_lane.sv
// --------
// First-order masked interval test on an arithmetically shared coefficient
//   a = (a_s0 + a_s1') mod Q,   a_s1' = neg1_i ? -a_s1 : a_s1
//   match = [ ((a - lo) mod Q) < len ]          (Boolean shared, 1 bit)
// with public lo and 1 <= len <= Q-1. With (lo, len) from
// abr_mlkem_interval_bounds this is  match = [Compress_d(a) == c].
//
// Used for the masked message decode (d = 1, c = 1, a = v - s^T u with
// neg1 = 1) and for the masked ciphertext comparison (d = du / dv).
//
// Datapath (reuses the v2.0.3 abr_masked_full_adder / abr_masked_AND):
//   stage 0  X = (a0r ^ r0, r0),   a0r = (a_s0 - lo) mod Q
//            Y = (y   ^ r1, r1),   y   = a_s1' + 2^QW - Q   (< 2^QW)
//   U = X + Y (QW+1 bits) with a skewed ripple of QW masked full adders.
//     c = U[QW] = [a0r + a_s1' >= Q]
//     Ul = U[QW-1:0] = c ? (a - lo) mod Q : (a - lo) mod Q + 2^QW - Q
//   g1 = [Ul >= len + 2^QW - Q], g2 = [Ul >= len]  (LSB-first masked
//     comparator chains, public constant: K bit 0 selects AND / OR)
//   match = ~(c ? g2 : g1) = ~(g1 ^ c & (g1 ^ g2))
//
// The masked full adder computes carry = x ^ (x^y)&(x^c), which is only
// first-order secure when x and y are both Boolean-masked; therefore both
// arithmetic shares are masked with independent fresh bits r0 and r1.
//
// rnd_i layout (fresh every cycle, 5*QW-1 bits):
//   [QW-1:0] r0 | [2QW-1:QW] r1 | [3QW-1:2QW] z_add |
//   [4QW-2:3QW] z_cmp1 | [5QW-3:4QW-1] z_cmp2 | [5QW-2] z_mux
// ANDs: QW (adder) + 2*(QW-1) (comparators) + 1 (mux).
// Latency QW+4, one coefficient per cycle.
// Pipeline registers must be preserved by synthesis (no retiming).
//
//======================================================================

`include "abr_prim_assert.sv"

module abr_mlkem_masked_interval_lane #(
  parameter int unsigned Q  = 3329,
  parameter int unsigned QW = 12,
  localparam int unsigned RW = 5*QW - 1
) (
  input  wire              clk_i,
  input  wire              rst_b,
  input  wire              zeroize_i,
  input  wire              valid_i,
  input  wire  [QW-1:0]    a_s0_i,
  input  wire  [QW-1:0]    a_s1_i,
  input  wire              neg1_i,   // public
  input  wire  [QW-1:0]    lo_i,     // public, lo < Q
  input  wire  [QW-1:0]    len_i,    // public, 1 <= len <= Q-1
  input  wire  [RW-1:0]    rnd_i,
  output logic             valid_o,
  output logic             match_s0_o,
  output logic             match_s1_o
);

  localparam logic [QW:0]   QX  = (QW+1)'(Q);
  localparam logic [QW:0]   OFS = (QW+1)'((1 << QW) - Q);
  localparam int unsigned   LAT = QW + 4;

  // ---------------- randomness ----------------
  logic [QW-1:0] r0, r1, z_add;
  logic [QW-2:0] z_cmp1, z_cmp2;
  logic          z_mux;

  assign r0     = rnd_i[0      +: QW];
  assign r1     = rnd_i[QW     +: QW];
  assign z_add  = rnd_i[2*QW   +: QW];
  assign z_cmp1 = rnd_i[3*QW   +: QW-1];
  assign z_cmp2 = rnd_i[4*QW-1 +: QW-1];
  assign z_mux  = rnd_i[5*QW-2];

  // ---------------- stage 0: share-wise affine maps + Boolean masking ----------------
  // a0r depends on a_s0 only; y depends on a_s1 only.
  logic [QW:0]   a0_diff, a0_wrap;
  logic [QW-1:0] a0r;
  logic [QW-1:0] a1n;
  logic [QW-1:0] y;
  logic [QW-1:0] k1, k2;

  always_comb begin
    a0_diff = {1'b0, a_s0_i} - {1'b0, lo_i};
    a0_wrap = a0_diff + QX;
    a0r     = a0_diff[QW] ? a0_wrap[QW-1:0] : a0_diff[QW-1:0];
  end

  always_comb begin
    a1n = (neg1_i && (a_s1_i != '0)) ? QW'(QX - {1'b0, a_s1_i}) : a_s1_i;
    y   = QW'({1'b0, a1n} + OFS);
  end

  assign k1 = QW'({1'b0, len_i} + OFS);
  assign k2 = len_i;

  // Skew pipelines: [j] holds the operand j cycles after stage 0; bit i is
  // consumed by full adder i from stage i.
  logic [QW-1:0] x_s0_q [QW];
  logic [QW-1:0] x_s1_q [QW];
  logic [QW-1:0] y_s0_q [QW];
  logic [QW-1:0] y_s1_q [QW];
  // Public comparator constants: k*_q[j] is valid j+1 cycles after the input.
  logic [QW-1:0] k1_q   [QW+2];
  logic [QW-1:0] k2_q   [QW+2];
  logic [LAT-1:0] v_q;

  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      for (int j = 0; j < QW; j++) begin
        x_s0_q[j] <= '0;
        x_s1_q[j] <= '0;
        y_s0_q[j] <= '0;
        y_s1_q[j] <= '0;
      end
      for (int j = 0; j < QW+2; j++) begin
        k1_q[j] <= '0;
        k2_q[j] <= '0;
      end
      v_q <= '0;
    end else if (zeroize_i) begin
      for (int j = 0; j < QW; j++) begin
        x_s0_q[j] <= '0;
        x_s1_q[j] <= '0;
        y_s0_q[j] <= '0;
        y_s1_q[j] <= '0;
      end
      for (int j = 0; j < QW+2; j++) begin
        k1_q[j] <= '0;
        k2_q[j] <= '0;
      end
      v_q <= '0;
    end else begin
      x_s0_q[0] <= a0r ^ r0;
      x_s1_q[0] <= r0;
      y_s0_q[0] <= y ^ r1;
      y_s1_q[0] <= r1;
      for (int j = 1; j < QW; j++) begin
        x_s0_q[j] <= x_s0_q[j-1];
        x_s1_q[j] <= x_s1_q[j-1];
        y_s0_q[j] <= y_s0_q[j-1];
        y_s1_q[j] <= y_s1_q[j-1];
      end
      k1_q[0] <= k1;
      k2_q[0] <= k2;
      for (int j = 1; j < QW+2; j++) begin
        k1_q[j] <= k1_q[j-1];
        k2_q[j] <= k2_q[j-1];
      end
      v_q <= {v_q[LAT-2:0], valid_i};
    end
  end

  // ---------------- masked ripple-carry adder (v2.0.3 cells) ----------------
  // Full adder i sees its operands j = i cycles after stage 0 and produces
  // sum bit u[i] and carry[i+1] one cycle later.
  logic [1:0] carry [QW+1];
  logic [1:0] u     [QW];

  assign carry[0] = 2'b00;

  for (genvar i = 0; i < QW; i++) begin : g_fa
    abr_masked_full_adder u_fa (
      .clk     (clk_i),
      .rst_n   (rst_b),
      .zeroize (zeroize_i),
      .x       ({x_s1_q[i][i], x_s0_q[i][i]}),
      .y       ({y_s1_q[i][i], y_s0_q[i][i]}),
      .c_in    (carry[i]),
      .rnd     (z_add[i]),
      .s       (u[i]),
      .c_out   (carry[i+1])
    );
  end

  // ---------------- masked comparators against public constants ----------------
  // ge_i = [u[i:0] >= K[i:0]] = K_i ? (u_i & ge_{i-1}) : (u_i | ge_{i-1}).
  // OR is evaluated as ~(~u & ~ge) by inverting share 0 (K is public).
  logic [1:0] ge1 [QW];
  logic [1:0] ge2 [QW];
  logic [1:0] ge1_q, ge2_q;

  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      ge1_q <= 2'b00;
      ge2_q <= 2'b00;
    end else if (zeroize_i) begin
      ge1_q <= 2'b00;
      ge2_q <= 2'b00;
    end else begin
      ge1_q <= k1_q[1][0] ? u[0] : 2'b01;
      ge2_q <= k2_q[1][0] ? u[0] : 2'b01;
    end
  end

  assign ge1[0] = ge1_q;
  assign ge2[0] = ge2_q;

  for (genvar i = 1; i < QW; i++) begin : g_cmp
    logic       inv1_in, inv1_out, inv2_in, inv2_out;
    logic [1:0] and1_out, and2_out;

    assign inv1_in  = ~k1_q[i+1][i];
    assign inv1_out = ~k1_q[i+2][i];
    assign inv2_in  = ~k2_q[i+1][i];
    assign inv2_out = ~k2_q[i+2][i];

    abr_masked_AND u_and1 (
      .clk     (clk_i),
      .rst_n   (rst_b),
      .zeroize (zeroize_i),
      .x       ({u[i][1],      u[i][0]      ^ inv1_in}),
      .y       ({ge1[i-1][1],  ge1[i-1][0]  ^ inv1_in}),
      .rnd     (z_cmp1[i-1]),
      .c       (and1_out)
    );

    abr_masked_AND u_and2 (
      .clk     (clk_i),
      .rst_n   (rst_b),
      .zeroize (zeroize_i),
      .x       ({u[i][1],      u[i][0]      ^ inv2_in}),
      .y       ({ge2[i-1][1],  ge2[i-1][0]  ^ inv2_in}),
      .rnd     (z_cmp2[i-1]),
      .c       (and2_out)
    );

    assign ge1[i] = {and1_out[1], and1_out[0] ^ inv1_out};
    assign ge2[i] = {and2_out[1], and2_out[0] ^ inv2_out};
  end

  // ---------------- final masked multiplexer ----------------
  logic [1:0] c_q, g1_q, e;
  logic       match_s0_q, match_s1_q;

  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      c_q  <= 2'b00;
      g1_q <= 2'b00;
    end else if (zeroize_i) begin
      c_q  <= 2'b00;
      g1_q <= 2'b00;
    end else begin
      c_q  <= carry[QW];
      g1_q <= ge1[QW-1];
    end
  end

  abr_masked_AND u_mux_and (
    .clk     (clk_i),
    .rst_n   (rst_b),
    .zeroize (zeroize_i),
    .x       (c_q),
    .y       (ge1[QW-1] ^ ge2[QW-1]),
    .rnd     (z_mux),
    .c       (e)
  );

  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      match_s0_q <= 1'b0;
      match_s1_q <= 1'b0;
    end else if (zeroize_i) begin
      match_s0_q <= 1'b0;
      match_s1_q <= 1'b0;
    end else begin
      match_s0_q <= ~(g1_q[0] ^ e[0]);
      match_s1_q <= g1_q[1] ^ e[1];
    end
  end

  assign valid_o    = v_q[LAT-1];
  assign match_s0_o = match_s0_q;
  assign match_s1_o = match_s1_q;

  `ABR_ASSERT(IntervalLoBelowQ_A, valid_i |-> (lo_i < QX[QW-1:0]), clk_i, !rst_b)
  `ABR_ASSERT(IntervalLenRange_A, valid_i |-> ((len_i != '0) && (len_i < QX[QW-1:0])), clk_i, !rst_b)
  `ABR_ASSERT(IntervalSharesBelowQ_A, valid_i |-> ((a_s0_i < QX[QW-1:0]) && (a_s1_i < QX[QW-1:0])),
              clk_i, !rst_b)

endmodule
