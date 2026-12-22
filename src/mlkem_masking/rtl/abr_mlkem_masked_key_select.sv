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
// abr_mlkem_masked_key_select.sv
// --------
// First-order masked selection between K' (re-encryption matched) and
// Krej = J(z || c) (implicit rejection), FIPS 203 Alg. 18 lines 9-11:
//   K = sel ? K' : Krej = Krej ^ sel & (K' ^ Krej)
// sel is the Boolean-shared result of abr_mlkem_masked_eq_acc. One DOM AND
// per key bit; free-running pipeline, one DW-bit beat per cycle, latency 2.
//
// Requirements: the sharing of sel must be independent of the K'/Krej
// sharings (it is produced by a different gadget with its own randomness),
// and z_i must be fresh every cycle. The same sel sharing may be reused for
// all beats of one key.
//
//======================================================================

`include "abr_prim_assert.sv"

module abr_mlkem_masked_key_select #(
  parameter int unsigned DW = 64
) (
  input  wire              clk_i,
  input  wire              rst_b,
  input  wire              zeroize_i,
  input  wire              valid_i,
  input  wire              sel_s0_i,
  input  wire              sel_s1_i,
  input  wire  [DW-1:0]    kp_s0_i,    // K'
  input  wire  [DW-1:0]    kp_s1_i,
  input  wire  [DW-1:0]    kr_s0_i,    // Krej
  input  wire  [DW-1:0]    kr_s1_i,
  input  wire  [DW-1:0]    z_i,
  output logic             valid_o,
  output logic [DW-1:0]    k_s0_o,
  output logic [DW-1:0]    k_s1_o
);

  logic [DW-1:0] d_s0, d_s1, e_s0, e_s1;
  logic [DW-1:0] kr_s0_q, kr_s1_q, k_s0_q, k_s1_q;
  logic [1:0]    v_q;

  assign d_s0 = kp_s0_i ^ kr_s0_i;
  assign d_s1 = kp_s1_i ^ kr_s1_i;

  abr_prim_dom_and_2share #(
    .DW       (DW),
    .Pipeline (1'b1)
  ) u_dom (
    .clk_i     (clk_i),
    .rst_b     (rst_b),
    .a0_i      ({DW{sel_s0_i}}),
    .a1_i      ({DW{sel_s1_i}}),
    .b0_i      (d_s0),
    .b1_i      (d_s1),
    .z_valid_i (1'b1),
    .zeroize_i (zeroize_i),
    .z_i       (z_i),
    .q0_o      (e_s0),
    .q1_o      (e_s1),
    .prd_o     ()
  );

  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      kr_s0_q <= '0;
      kr_s1_q <= '0;
      k_s0_q  <= '0;
      k_s1_q  <= '0;
      v_q     <= '0;
    end else if (zeroize_i) begin
      kr_s0_q <= '0;
      kr_s1_q <= '0;
      k_s0_q  <= '0;
      k_s1_q  <= '0;
      v_q     <= '0;
    end else begin
      kr_s0_q <= kr_s0_i;
      kr_s1_q <= kr_s1_i;
      k_s0_q  <= kr_s0_q ^ e_s0;
      k_s1_q  <= kr_s1_q ^ e_s1;
      v_q     <= {v_q[0], valid_i};
    end
  end

  assign valid_o = v_q[1];
  assign k_s0_o  = k_s0_q;
  assign k_s1_o  = k_s1_q;

endmodule
