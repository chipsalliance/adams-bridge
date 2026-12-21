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
// abr_mlkem_masked_cbd_lane.sv
// --------
// Masked SamplePolyCBD_eta coefficient (FIPS 203 Alg. 8) from 2*ETA
// Boolean-shared PRF bits, and masked Decompress_1 for 2*ETA message bits.
//
//   CBD mode (mode_msg_i = 0):
//     coef = sum_{j<ETA} b[j] - sum_{j<ETA} b[ETA+j]  (mod Q)
//     Each bit goes through abr_mlkem_masked_b2a_bit with weight 1 (first
//     ETA bits) or Q-1 (last ETA bits); the arithmetic shares are summed
//     share-wise and reduced into [0, Q).  Latency 3.
//   MSG mode (mode_msg_i = 1):
//     msg[k] = b[k] * (Q+1)/2 (mod Q) for every k (Decompress_1 of m').
//     The per-bit converter outputs are exposed directly.  Latency 2.
//
// Share sums only ever combine share-0 values of different bits (or
// share-1 values), never the two shares of the same bit.
// rnd_i carries 2*ETA fresh uniform values in [0, Q) every cycle.
//
//======================================================================

`include "abr_prim_assert.sv"

module abr_mlkem_masked_cbd_lane #(
  parameter int unsigned Q   = 3329,
  parameter int unsigned QW  = 12,
  parameter int unsigned ETA = 2
) (
  input  wire                      clk_i,
  input  wire                      rst_b,
  input  wire                      zeroize_i,
  input  wire                      valid_i,
  input  wire                      mode_msg_i,   // public
  input  wire  [2*ETA-1:0]         b_s0_i,
  input  wire  [2*ETA-1:0]         b_s1_i,
  input  wire  [2*ETA*QW-1:0]      rnd_i,

  output logic                     msg_valid_o,
  output logic [2*ETA*QW-1:0]      msg_s0_o,
  output logic [2*ETA*QW-1:0]      msg_s1_o,

  output logic                     coef_valid_o,
  output logic [QW-1:0]            coef_s0_o,
  output logic [QW-1:0]            coef_s1_o
);

  localparam int unsigned NB  = 2 * ETA;
  localparam int unsigned LGN = $clog2(NB);
  localparam int unsigned SW  = QW + LGN;
  localparam logic [QW-1:0] W_POS = QW'(1);
  localparam logic [QW-1:0] W_NEG = QW'(Q - 1);
  localparam logic [QW-1:0] W_MSG = QW'((Q + 1) / 2);

  logic [NB*QW-1:0] a_s0, a_s1;

  for (genvar k = 0; k < NB; k++) begin : g_b2a
    logic [QW-1:0] w;
    assign w = mode_msg_i ? W_MSG : ((k < ETA) ? W_POS : W_NEG);

    abr_mlkem_masked_b2a_bit #(
      .Q  (Q),
      .QW (QW)
    ) u_b2a (
      .clk_i     (clk_i),
      .rst_b     (rst_b),
      .zeroize_i (zeroize_i),
      .x_s0_i    (b_s0_i[k]),
      .x_s1_i    (b_s1_i[k]),
      .w_i       (w),
      .r_i       (rnd_i[k*QW +: QW]),
      .a_s0_o    (a_s0[k*QW +: QW]),
      .a_s1_o    (a_s1[k*QW +: QW])
    );
  end

  // Share-wise sum and reduction into [0, Q): s < NB*Q <= 2^LGN * Q.
  function automatic logic [QW-1:0] sum_reduce(input logic [NB*QW-1:0] v);
    logic [SW-1:0] s;
    s = '0;
    for (int k = 0; k < NB; k++) begin
      s = s + SW'(v[k*QW +: QW]);
    end
    for (int j = LGN - 1; j >= 0; j--) begin
      if (s >= SW'(Q << j)) begin
        s = s - SW'(Q << j);
      end
    end
    return s[QW-1:0];
  endfunction

  logic [QW-1:0] coef_s0_q, coef_s1_q;
  logic [2:0]    v_q, m_q;

  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      coef_s0_q <= '0;
      coef_s1_q <= '0;
      v_q       <= '0;
      m_q       <= '0;
    end else if (zeroize_i) begin
      coef_s0_q <= '0;
      coef_s1_q <= '0;
      v_q       <= '0;
      m_q       <= '0;
    end else begin
      coef_s0_q <= sum_reduce(a_s0);
      coef_s1_q <= sum_reduce(a_s1);
      v_q       <= {v_q[1:0], valid_i};
      m_q       <= {m_q[1:0], mode_msg_i};
    end
  end

  assign msg_valid_o  = v_q[1] & m_q[1];
  assign msg_s0_o     = a_s0;
  assign msg_s1_o     = a_s1;
  assign coef_valid_o = v_q[2] & ~m_q[2];
  assign coef_s0_o    = coef_s0_q;
  assign coef_s1_o    = coef_s1_q;

  `ABR_ASSERT(CbdCoefSharesBelowQ_A, (coef_s0_q < QW'(Q)) && (coef_s1_q < QW'(Q)), clk_i, !rst_b)

endmodule
