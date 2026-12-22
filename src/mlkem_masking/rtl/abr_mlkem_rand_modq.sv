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
// abr_mlkem_rand_modq.sv
// --------
// Maps N uniform K-bit words to N near-uniform values in [0, Q):
//   r = (R * Q) >> K
// Statistical distance from uniform is b*(Q-b) / (Q * 2^K) with
// b = 2^K mod Q (K = 24: 4.0e-5 for Q = 3329).
// Outputs are registered so that downstream gadgets see a glitch-free mask.
//
//======================================================================

`include "abr_prim_assert.sv"

module abr_mlkem_rand_modq #(
  parameter int unsigned Q  = 3329,
  parameter int unsigned QW = 12,
  parameter int unsigned K  = 24,
  parameter int unsigned N  = 1
) (
  input  wire              clk_i,
  input  wire              rst_b,
  input  wire              zeroize_i,
  input  wire  [N*K-1:0]   rnd_i,   // fresh uniform bits every cycle
  output logic [N*QW-1:0]  r_o      // registered, one cycle latency
);

  localparam logic [QW-1:0] QL = QW'(Q);

  for (genvar n = 0; n < N; n++) begin : g_conv
    logic [K+QW-1:0] prod;
    logic [QW-1:0]   r_q;

    assign prod = rnd_i[n*K +: K] * QL;

    always_ff @(posedge clk_i or negedge rst_b) begin
      if (!rst_b) begin
        r_q <= '0;
      end else if (zeroize_i) begin
        r_q <= '0;
      end else begin
        r_q <= prod[K +: QW];
      end
    end

    assign r_o[n*QW +: QW] = r_q;

    `ABR_ASSERT(RandBelowQ_A, r_q < QL, clk_i, !rst_b)
  end

endmodule
