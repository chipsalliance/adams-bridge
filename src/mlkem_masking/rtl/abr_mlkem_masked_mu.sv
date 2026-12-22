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
// abr_mlkem_masked_mu.sv
// --------
// First-order masked mu = Decompress_1(m) for ML-KEM (FIPS 203 Alg. 14,
// mu_i = m_i * (q+1)/2). The message bits are Boolean-shared,
// m = m_s0 ^ m_s1; share 0 is what the decompress engine read from the
// message memory, so its write data per lane is 1665 * m_s0[i] (0 or 1665).
// Share 1 (m_s1_i, all zero when m is unshared) comes from a register.
// Each lane converts (m_s0[i], m_s1[i]) with abr_mlkem_masked_b2a_bit
// (weight 1665) into arithmetic shares mu = (a_s0 + a_s1) mod q, which are
// written to the regular and masked memories at the decompress address.
//
// The decompress engine's bypass write (wr_*_i, one row of LANES
// coefficients per write, row = addr - base) and its done are delayed by
// the B2A latency (2). Control, addresses and counters are public.
// rand_i (fresh every cycle while mode_i): LANES words of RK bits, mapped
// to [0, q) by abr_mlkem_rand_modq.
//
// EXT_B2A = 1: the converters and the randomness are not instantiated here.
// The per-lane input bits leave on b2a_v_o / b2a_x_s0_o / b2a_x_s1_o (zero
// outside in_v) and the arithmetic shares return on b2a_a_s0_i / b2a_a_s1_i
// with the same latency 2 (the masked CBD lane 0 in message mode, see
// abr_sampler_top). rand_i is unused then.
//
//======================================================================

`include "abr_prim_assert.sv"

module abr_mlkem_masked_mu #(
  parameter int unsigned Q      = 3329,
  parameter int unsigned QW     = 12,
  parameter int unsigned LANES  = 4,
  parameter int unsigned SLOT_W = 24,
  parameter int unsigned N      = 256,
  parameter int unsigned ADDR_W = 15,
  parameter int unsigned RK     = 24,
  parameter bit          EXT_B2A = 0,
  localparam int unsigned MEM_W  = LANES*SLOT_W,
  localparam int unsigned RAND_W = LANES*RK,
  localparam int unsigned NROWS  = N / LANES
) (
  input  wire                 clk_i,
  input  wire                 rst_b,
  input  wire                 zeroize_i,
  input  wire                 mode_i,       // public: masked Decompress_1 pass
  input  wire  [ADDR_W-1:0]   base_i,       // public: destination base address
  input  wire                 wr_en_i,
  input  wire  [ADDR_W-1:0]   wr_addr_i,
  input  wire  [MEM_W-1:0]    wr_data_i,    // 1665 * m_s0 per lane
  input  wire                 done_i,
  input  wire  [N-1:0]        m_s1_i,
  input  wire  [RAND_W-1:0]   rand_i,
  output logic                wr_en_o,
  output logic [ADDR_W-1:0]   wr_addr_o,
  output logic [MEM_W-1:0]    wr_s0_o,
  output logic [MEM_W-1:0]    wr_s1_o,
  output logic                done_o,
  // External converters (EXT_B2A = 1)
  output logic                b2a_v_o,
  output logic [LANES-1:0]    b2a_x_s0_o,
  output logic [LANES-1:0]    b2a_x_s1_o,
  input  wire  [LANES*QW-1:0] b2a_a_s0_i,
  input  wire  [LANES*QW-1:0] b2a_a_s1_i
);

  localparam logic [QW-1:0] W_MSG = QW'((Q + 1) / 2);
  localparam int unsigned   ROW_W = $clog2(NROWS);

  logic          in_v;
  logic [ADDR_W-1:0] row_off;
  logic [ROW_W-1:0]  row;
  assign in_v    = mode_i & wr_en_i;
  assign row_off = wr_addr_i - base_i;
  assign row     = row_off[ROW_W-1:0];

  logic [LANES-1:0] x_s0, x_s1;
  logic [LANES*QW-1:0] a_s0, a_s1;

  for (genvar l = 0; l < LANES; l++) begin : g_x
    assign x_s0[l] = in_v & (wr_data_i[l*SLOT_W +: QW] != '0);
    assign x_s1[l] = in_v & m_s1_i[row*LANES + l];
  end

  if (EXT_B2A) begin : g_ext_b2a
    assign b2a_v_o    = in_v;
    assign b2a_x_s0_o = x_s0;
    assign b2a_x_s1_o = x_s1;
    assign a_s0       = b2a_a_s0_i;
    assign a_s1       = b2a_a_s1_i;
  end else begin : g_int_b2a
    // Fresh uniform values in [0, q), registered (independent of the data).
    logic [RAND_W-1:0]   rnd;
    logic [LANES*QW-1:0] r_modq;
    assign rnd = mode_i ? rand_i : '0;

    abr_mlkem_rand_modq #(
      .Q  (Q),
      .QW (QW),
      .K  (RK),
      .N  (LANES)
    ) u_rand (
      .clk_i     (clk_i),
      .rst_b     (rst_b),
      .zeroize_i (zeroize_i),
      .rnd_i     (rnd),
      .r_o       (r_modq)
    );

    for (genvar l = 0; l < LANES; l++) begin : g_lane
      abr_mlkem_masked_b2a_bit #(
        .Q  (Q),
        .QW (QW)
      ) u_b2a (
        .clk_i     (clk_i),
        .rst_b     (rst_b),
        .zeroize_i (zeroize_i),
        .x_s0_i    (x_s0[l]),
        .x_s1_i    (x_s1[l]),
        .w_i       (W_MSG),
        .r_i       (r_modq[l*QW +: QW]),
        .a_s0_o    (a_s0[l*QW +: QW]),
        .a_s1_o    (a_s1[l*QW +: QW])
      );
    end

    assign b2a_v_o    = 1'b0;
    assign b2a_x_s0_o = '0;
    assign b2a_x_s1_o = '0;

    `ABR_ASSERT(MuRandKnown_A, mode_i |-> !$isunknown(rand_i), clk_i, !rst_b || zeroize_i)
`ifndef SYNTHESIS
    // Simulation-only: the randomness changes every cycle of the pass.
    `ABR_ASSERT(MuRandFresh_A, mode_i && $past(mode_i) |-> (rnd != $past(rnd)), clk_i, !rst_b || zeroize_i)
`endif
  end

  for (genvar l = 0; l < LANES; l++) begin : g_out
    assign wr_s0_o[l*SLOT_W +: SLOT_W] = SLOT_W'(a_s0[l*QW +: QW]);
    assign wr_s1_o[l*SLOT_W +: SLOT_W] = SLOT_W'(a_s1[l*QW +: QW]);
  end

  // Public write request / done delayed by the B2A latency.
  logic [1:0]        v_q, d_q;
  logic [ADDR_W-1:0] a_q [2];

  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      v_q    <= '0;
      d_q    <= '0;
      a_q[0] <= '0;
      a_q[1] <= '0;
    end else if (zeroize_i) begin
      v_q    <= '0;
      d_q    <= '0;
      a_q[0] <= '0;
      a_q[1] <= '0;
    end else begin
      v_q    <= {v_q[0], in_v};
      d_q    <= {d_q[0], mode_i & done_i};
      a_q[0] <= in_v ? wr_addr_i : '0;
      a_q[1] <= a_q[0];
    end
  end

  assign wr_en_o   = v_q[1];
  assign wr_addr_o = a_q[1];
  assign done_o    = d_q[1];

  // ---------------- checks (public signals only) ----------------
  `ABR_ASSERT(MuRowInRange_A, in_v |-> (row_off < ADDR_W'(NROWS)), clk_i, !rst_b || zeroize_i)
  // A conversion at t uses r = modq(rand(t-1)): rand was not gated off then.
  `ABR_ASSERT(MuRandWarm_A, in_v |-> $past(mode_i), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(MuInputKnown_A, in_v |-> !$isunknown({x_s0, x_s1, row}), clk_i, !rst_b || zeroize_i)
  `ABR_ASSERT(MuWriteKnown_A, wr_en_o |-> !$isunknown({wr_addr_o, wr_s0_o, wr_s1_o}), clk_i, !rst_b || zeroize_i)

`ifndef SYNTHESIS
  // Simulation-only: the share-0 input lanes are Decompress_1 values (0 or 1665).
  function automatic logic lanes_dec1(input logic [MEM_W-1:0] d);
    logic ok;
    ok = 1'b1;
    for (int l = 0; l < LANES; l++) begin
      ok &= (d[l*SLOT_W +: SLOT_W] == '0) || (d[l*SLOT_W +: SLOT_W] == SLOT_W'(W_MSG));
    end
    return ok;
  endfunction
  `ABR_ASSERT(MuInputDec1_A, in_v |-> lanes_dec1(wr_data_i), clk_i, !rst_b || zeroize_i)
  // Unmasked reference: mu_i = 1665 * (m_s0[i] ^ m_s1[i]) per written lane,
  // compared with (a_s0 + a_s1) mod q. Independent of the B2A internals.
  logic [LANES-1:0] sva_m_q [2];
  always_ff @(posedge clk_i) begin
    sva_m_q[0] <= x_s0 ^ x_s1;
    sva_m_q[1] <= sva_m_q[0];
  end
  function automatic logic mu_ok(input logic [LANES*QW-1:0] s0, input logic [LANES*QW-1:0] s1,
                                 input logic [LANES-1:0] m);
    logic ok;
    int unsigned sum;
    ok = 1'b1;
    for (int l = 0; l < LANES; l++) begin
      sum = (32'(s0[l*QW +: QW]) + 32'(s1[l*QW +: QW])) % Q;
      ok &= (sum == (m[l] ? (Q + 1) / 2 : 0));
    end
    return ok;
  endfunction
  `ABR_ASSERT(MuRefMatch_A, wr_en_o |-> mu_ok(a_s0, a_s1, sva_m_q[1]), clk_i, !rst_b || zeroize_i)
  `ABR_COVER(MuWrite_C, wr_en_o, clk_i, !rst_b)
  `ABR_COVER(MuShared_C, in_v && (x_s1 != '0), clk_i, !rst_b)
`endif

endmodule
