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
// abr_mlkem_mask_prng.sv
// --------
// Masking-randomness generator: Trivium (eSTREAM) unrolled OUT_W steps per
// cycle (Cassiers et al., "Randomness Generation for Secure Hardware Masking -
// Unrolled Trivium to the Rescue", TCHES 2024(1)).
//
// - seed_en_i loads the 80-bit key and IV (bit i = K_{i+1} / IV_{i+1}, spec
//   numbering) and starts ceil(1152/OUT_W) warm-up cycles (>= 4*288 steps).
// - Afterwards the state advances OUT_W steps every cycle and rand_o carries
//   OUT_W fresh keystream bits per cycle (bit j = z_{base+j}); ready_o is high.
// - rand_o is registered when OUT_REG = 1 (default), so consumers see a
//   glitch-free word and the unrolled cone is cut from their timing paths.
// - zeroize_i clears state and outputs; ready_o is low until the next seed.
// The generator is free-running once seeded: consumers that need randomness
// every cycle (e.g. DOM gadgets) must not stall it.
//
//======================================================================

`include "abr_prim_assert.sv"

module abr_mlkem_mask_prng #(
  parameter int unsigned OUT_W   = 384,
  parameter bit          OUT_REG = 1'b1
) (
  input  wire              clk_i,
  input  wire              rst_b,
  input  wire              zeroize_i,
  input  wire              seed_en_i,
  input  wire  [79:0]      key_i,
  input  wire  [79:0]      iv_i,
  output logic [OUT_W-1:0] rand_o,
  output logic             ready_o
);

  localparam int unsigned WarmSteps = 4 * 288;
  localparam int unsigned WarmCyc   = (WarmSteps + OUT_W - 1) / OUT_W;
  localparam int unsigned CntW      = $clog2(WarmCyc + 1);

  // st_q[i] holds s_{i+1} of the specification.
  logic [287:0]     st_q, st_d, seed_state;
  logic [OUT_W-1:0] z;
  logic [CntW-1:0]  warm_cnt_q;
  logic             seeded_q;
  logic             ready_int;

  assign seed_state = {3'b111, 112'b0, iv_i, 13'b0, key_i};

  always_comb begin
    logic [287:0] s;
    logic t1, t2, t3;
    s = st_q;
    for (int unsigned j = 0; j < OUT_W; j++) begin
      t1   = s[65]  ^ s[92];
      t2   = s[161] ^ s[176];
      t3   = s[242] ^ s[287];
      z[j] = t1 ^ t2 ^ t3;
      t1   = t1 ^ (s[90]  & s[91])  ^ s[170];
      t2   = t2 ^ (s[174] & s[175]) ^ s[263];
      t3   = t3 ^ (s[285] & s[286]) ^ s[68];
      s    = {s[286:177], t2, s[175:93], t1, s[91:0], t3};
    end
    st_d = s;
  end

  always_ff @(posedge clk_i or negedge rst_b) begin
    if (!rst_b) begin
      st_q       <= '0;
      warm_cnt_q <= '0;
      seeded_q   <= 1'b0;
    end else if (zeroize_i) begin
      st_q       <= '0;
      warm_cnt_q <= '0;
      seeded_q   <= 1'b0;
    end else if (seed_en_i) begin
      st_q       <= seed_state;
      warm_cnt_q <= CntW'(WarmCyc);
      seeded_q   <= 1'b1;
    end else begin
      st_q       <= st_d;
      if (warm_cnt_q != '0) warm_cnt_q <= warm_cnt_q - 1'b1;
    end
  end

  assign ready_int = seeded_q & (warm_cnt_q == '0);

  if (OUT_REG) begin : g_out_reg
    logic [OUT_W-1:0] rand_q;
    logic             ready_q;
    always_ff @(posedge clk_i or negedge rst_b) begin
      if (!rst_b) begin
        rand_q  <= '0;
        ready_q <= 1'b0;
      end else if (zeroize_i || seed_en_i) begin
        rand_q  <= '0;
        ready_q <= 1'b0;
      end else begin
        rand_q  <= ready_int ? z : '0;
        ready_q <= ready_int;
      end
    end
    assign rand_o  = rand_q;
    assign ready_o = ready_q;
  end else begin : g_out_comb
    assign rand_o  = ready_int ? z : '0;
    assign ready_o = ready_int;
  end

  `ABR_ASSERT(PrngOutKnown_A, ready_o |-> !$isunknown(rand_o), clk_i, !rst_b)
  `ABR_ASSERT(PrngZeroizeClears_A, zeroize_i |=> !ready_o && (rand_o == '0), clk_i, !rst_b)
  `ABR_ASSERT(PrngSeedWarmup_A, seed_en_i |=> !ready_o, clk_i, !rst_b)

endmodule
