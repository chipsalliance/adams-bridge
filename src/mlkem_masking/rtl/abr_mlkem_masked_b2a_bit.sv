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
// abr_mlkem_masked_b2a_bit.sv
// --------
// First-order Boolean-to-arithmetic conversion of one bit with a public
// weight:  (x_s0 ^ x_s1)  ->  (a_s0 + a_s1) mod Q = w * x.
//
//   stage 1:  r0_q   = (x_s0 * w - r) mod Q        r_q = r     x_s1_q = x_s1
//   stage 2:  a_s0_q = x_s1_q ? (w - r0_q) mod Q : r0_q
//             a_s1_q = x_s1_q ? (-r_q)     mod Q : r_q
//
// x_s0 and x_s1 never meet in one combinational cone: stage 1 only sees
// x_s0 (masked by r), stage 2 only sees x_s1 plus registered masked data.
// Requires one fresh uniform r in [0, Q) per conversion (abr_mlkem_rand_modq).
// Latency 2, one conversion per cycle. The two stages must not be retimed
// or merged by synthesis (keep the r0_q / r_q / x_s1_q registers).
//
// Used for CBD sampling (w = 1 or Q-1) and for message encoding
// Decompress_1(m') (w = (Q+1)/2).
//
//======================================================================

`include "abr_prim_assert.sv"

module abr_mlkem_masked_b2a_bit #(
  parameter int unsigned Q  = 3329,
  parameter int unsigned QW = 12
) (
  input  wire              clk_i,
  input  wire              rst_b,
  input  wire              zeroize_i,
  input  wire              x_s0_i,
  input  wire              x_s1_i,
  input  wire  [QW-1:0]    w_i,      // public weight, w < Q
  input  wire  [QW-1:0]    r_i,      // fresh uniform in [0, Q)
  output logic [QW-1:0]    a_s0_o,
  output logic [QW-1:0]    a_s1_o
);

  localparam logic [QW:0] QX = (QW+1)'(Q);

  // ---------------- stage 1 ----------------
  logic [QW:0]   d1;
  logic [QW:0]   d1_wrap;
  logic [QW-1:0] r0_d;
  logic [QW-1:0] r0_q, r_q, w_q;
  logic          x_s1_q;

  always_comb begin
    d1      = {1'b0, (x_s0_i ? w_i : '0)} - {1'b0, r_i};
    d1_wrap = d1 + QX;
    r0_d    = d1[QW] ? d1_wrap[QW-1:0] : d1[QW-1:0];
  end

  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      r0_q   <= '0;
      r_q    <= '0;
      w_q    <= '0;
      x_s1_q <= 1'b0;
    end else if (zeroize_i) begin
      r0_q   <= '0;
      r_q    <= '0;
      w_q    <= '0;
      x_s1_q <= 1'b0;
    end else begin
      r0_q   <= r0_d;
      r_q    <= r_i;
      w_q    <= w_i;
      x_s1_q <= x_s1_i;
    end
  end

  // ---------------- stage 2 ----------------
  logic [QW:0]   d2;
  logic [QW:0]   d2_wrap;
  logic [QW-1:0] w_minus_r0;
  logic [QW-1:0] neg_r;
  logic [QW-1:0] a_s0_d, a_s1_d;
  logic [QW-1:0] a_s0_q, a_s1_q;

  // Share-0 path: depends on r0_q, w_q and x_s1_q only.
  always_comb begin
    d2         = {1'b0, w_q} - {1'b0, r0_q};
    d2_wrap    = d2 + QX;
    w_minus_r0 = d2[QW] ? d2_wrap[QW-1:0] : d2[QW-1:0];
    a_s0_d     = x_s1_q ? w_minus_r0 : r0_q;
  end

  // Share-1 path: depends on r_q and x_s1_q only.
  always_comb begin
    neg_r  = (r_q == '0) ? '0 : QW'(QX - {1'b0, r_q});
    a_s1_d = x_s1_q ? neg_r : r_q;
  end

  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      a_s0_q <= '0;
      a_s1_q <= '0;
    end else if (zeroize_i) begin
      a_s0_q <= '0;
      a_s1_q <= '0;
    end else begin
      a_s0_q <= a_s0_d;
      a_s1_q <= a_s1_d;
    end
  end

  assign a_s0_o = a_s0_q;
  assign a_s1_o = a_s1_q;

  `ABR_ASSERT(B2aWeightBelowQ_A, w_i < QX[QW-1:0], clk_i, !rst_b)
  `ABR_ASSERT(B2aRandBelowQ_A, r_i < QX[QW-1:0], clk_i, !rst_b)
  `ABR_ASSERT(B2aSharesBelowQ_A, (a_s0_q < QX[QW-1:0]) && (a_s1_q < QX[QW-1:0]), clk_i, !rst_b)

endmodule
