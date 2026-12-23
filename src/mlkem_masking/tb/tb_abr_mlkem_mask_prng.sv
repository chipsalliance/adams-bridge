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
// Testbench for abr_mlkem_mask_prng. The DUT keystream is dumped and checked by
// model/trivium_ref.py (bit-serial reference validated against the eSTREAM
// Trivium test vectors); this testbench has no Trivium model of its own.
// Phases: seed key A -> dump N words; zeroize (inline check: outputs cleared);
// seed key B -> dump N words (second file). Inline checks: ready_o low for the
// warm-up, then high every cycle (free-running).
// Controls: +MUTATE_ACTUAL (phase A only: flip rand_o bit 5%U at word N/2 before capture),
// +DROP_OUTPUT (omit the last word of phase A), +INJECT_X (X on key bit 7).
// +MUTATE_ACTUAL and +DROP_OUTPUT only corrupt the dump, so they are detected
// by trivium_ref.py, not by this testbench. The final line therefore reports
// the inline checks only and never claims the keystream was checked.

module tb_abr_mlkem_mask_prng;
  parameter int unsigned U    = 384;
  parameter bit          OREG = 1'b1;
  localparam int unsigned N   = 512;
  localparam int unsigned WARM = (1152 + U - 1) / U;

  logic clk = 0, rst_b = 0;
  always #5 clk = ~clk;

  logic          zeroize, seed_en;
  logic [79:0]   key, iv;
  logic [U-1:0]  rand_w;
  logic          ready;

  abr_mlkem_mask_prng #(.OUT_W(U), .OUT_REG(OREG)) dut (
    .clk_i(clk), .rst_b(rst_b), .zeroize_i(zeroize), .seed_en_i(seed_en),
    .key_i(key), .iv_i(iv), .rand_o(rand_w), .ready_o(ready));

  int errs = 0;
  string dump;
  bit mut_act, drop, injx;

  task automatic run_phase(string fname, logic [79:0] k, logic [79:0] v, bit allow_drop);
    int fd, lat;
    logic [U-1:0] w;
    @(negedge clk);
    key = k; iv = v; seed_en = 1;
    if (injx) key[7] = 1'bx;
    @(negedge clk);
    seed_en = 0;
    lat = 0;
    while (!ready && lat < WARM + 4) begin
      @(negedge clk); lat++;
    end
    if (lat != WARM + OREG) begin
      errs++; $display("ERROR warm-up latency %0d cycles, expected %0d", lat, WARM + OREG);
    end
    fd = $fopen(fname, "w");
    $fwrite(fd, "# key=%020h iv=%020h unroll=%0d warm_cycles=%0d cycles=%0d\n", k, v, U, WARM, N);
    for (int c = 0; c < N; c++) begin
      if (!ready) begin errs++; $display("ERROR ready_o dropped at word %0d", c); end
      w = rand_w;
      if (allow_drop && mut_act && c == N / 2) begin
        w[5 % U] = ~w[5 % U];
        $display("MUTATION applied: word %0d bit %0d", c, 5 % U);
      end
      if (!(allow_drop && drop && c == N - 1)) $fwrite(fd, "%0d %0h\n", c, w);
      @(negedge clk);
    end
    $fclose(fd);
  endtask

  initial begin
    int unsigned s;
    logic [79:0] ka, iva, kb, ivb;
    if (!$value$plusargs("SEED=%d", s)) s = 1;
    if (!$value$plusargs("DUMP=%s", dump)) dump = "prng";
    mut_act = $test$plusargs("MUTATE_ACTUAL");
    drop    = $test$plusargs("DROP_OUTPUT");
    injx    = $test$plusargs("INJECT_X");
    void'($urandom(s));
    ka  = {$urandom, $urandom, $urandom}; iva = {$urandom, $urandom, $urandom};
    kb  = {$urandom, $urandom, $urandom}; ivb = {$urandom, $urandom, $urandom};
    if (s == 0) begin  // eSTREAM Set 1 vector 0 in port convention: K73 = 1
      ka = 80'h0; ka[72] = 1'b1; iva = 80'h0;
    end
    zeroize = 0; seed_en = 0; key = '0; iv = '0;
    repeat (3) @(posedge clk);
    rst_b = 1;
    repeat (2) @(negedge clk);
    if (ready !== 1'b0) begin errs++; $display("ERROR ready_o high before seeding"); end
    run_phase({dump, "_a.txt"}, ka, iva, 1'b1);
    zeroize = 1;
    @(negedge clk);
    zeroize = 0;
    if (ready !== 1'b0 || rand_w !== '0) begin errs++; $display("ERROR zeroize did not clear outputs"); end
    run_phase({dump, "_b.txt"}, kb, ivb, 1'b0);
    $display("PRNG_TB U=%0d OREG=%0d words_per_phase=%0d inline_errors=%0d", U, OREG, N, errs);
    if (errs != 0) $fatal(1, "TEST FAILED inline_errors=%0d", errs);
    $display("INLINE CHECKS PASSED (keystream unchecked: run model/trivium_ref.py --rtl-dump %s_a.txt --unroll %0d, and the same for %s_b.txt)",
             dump, U, dump);
    $finish;
  end
endmodule
