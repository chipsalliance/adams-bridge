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
// abr_mlkem_interval_bounds.sv
// --------
// Public helper: the preimage of a code c under Compress_d (FIPS 203, 4.7),
//   {x in Z_Q : Compress_d(x) = c} = [lo, lo + len) mod Q,
// with
//   n_lo = (c == 0) ? 2^(d+1) - 1 : 2c - 1        n_hi = 2c + 1
//   lo   = ceil(n_lo * Q / 2^(d+1))  reduced into [0, Q)
//   hi   = ceil(n_hi * Q / 2^(d+1))
//   len  = (hi - lo) mod Q,  1 <= len <= Q - 1
// Q is odd, so no rounding ties occur. Inputs and outputs are public
// (ciphertext codes and constants); combinational only.
//
// Examples (Q = 3329): (c=1, d=1) -> (833, 1664); (c=0, d=5) -> (3277, 105);
// (c=0, d=11) -> (0, 1).
//
//======================================================================

module abr_mlkem_interval_bounds #(
  parameter int unsigned Q    = 3329,
  parameter int unsigned QW   = 12,
  parameter int unsigned DMAX = 11
) (
  input  wire  [DMAX-1:0]          code_i,
  input  wire  [$clog2(DMAX+1)-1:0] d_i,    // 1 <= d <= DMAX
  output logic [QW-1:0]            lo_o,
  output logic [QW-1:0]            len_o
);

  localparam int unsigned PW = DMAX + 2 + QW + 1;
  localparam logic [PW-1:0] QP = PW'(Q);

  logic [DMAX+1:0] den, n_lo, n_hi;
  logic [PW-1:0]   p_lo, p_hi, lo_full, hi_full;
  logic [QW:0]     lo_r, diff, diff_wrap;

  always_comb begin
    den     = (DMAX+2)'(1) << (d_i + 1);
    n_lo    = (code_i == '0) ? (den - 1'b1) : ({1'b0, code_i, 1'b0} - 1'b1);
    n_hi    = {1'b0, code_i, 1'b0} + 1'b1;
    p_lo    = PW'(n_lo) * QP + PW'(den) - 1'b1;
    p_hi    = PW'(n_hi) * QP + PW'(den) - 1'b1;
    lo_full = PW'(p_lo >> (d_i + 1));
    hi_full = PW'(p_hi >> (d_i + 1));
    lo_r    = (lo_full >= QP) ? (QW+1)'(lo_full - QP) : (QW+1)'(lo_full);
    diff    = (QW+1)'(hi_full) - lo_r;
    diff_wrap = diff + (QW+1)'(Q);
    // hi <= Q and lo < Q, so -Q < hi - lo <= Q.
    if (diff[QW]) begin
      len_o = diff_wrap[QW-1:0];
    end else if (diff >= (QW+1)'(Q)) begin
      len_o = QW'(diff - (QW+1)'(Q));
    end else begin
      len_o = diff[QW-1:0];
    end
    lo_o = lo_r[QW-1:0];
  end

endmodule
