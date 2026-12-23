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
// Testbench for abr_splitter with a registered mask (mask from the rand_i word
// of the previous cycle). Inline checks every accepted word, all four lanes:
//   share0 == f(R_used) with f = (R24*q)>>24 (ML-KEM) or R23 mod q by one
//   conditional subtraction (ML-DSA), share0 < q, share1 < q,
//   (share0 + share1) mod q == d, observed two cycles after data_i.
// Sources (+SRC=): prng (abr_mlkem_mask_prng, OUT_W=96, default), fresh
// ($urandom).
// +EXH: ML-KEM, lane-0 slot sweeps all 2^24 values; dumps the share0 histogram
//       (checked exactly by splitter_mask_check.py --hist).
// +DUMP=f: trace "t lane R d share1" for splitter_mask_check.py --rtl-trace,
//       where R is the 24-bit slot the mask of word t was derived from.
// Controls: +MUTATE_ACTUAL (flip share1 lane 1 bit 0 at word N/2 before the
// check and dump), +MUTATE_EXPECTED (expected d of lane 2 at word N/2 + 1),
// +DROP_OUTPUT (skip the last word), +INJECT_X (X on lane-0 data at N/2).

module tb_abr_splitter;
  import abr_params_pkg::*;

  logic clk = 0, rst_b = 0;
  always #5 clk = ~clk;

  int unsigned N;
  bit mldsa, exh, mut_act, mut_exp, drop, injx;
  string src, dump, hist;

  logic        pseed_en;
  logic [79:0] pkey, piv;
  logic [95:0] prng_w;
  logic        prng_ready;
  logic [ABR_MEM_DATA_WIDTH-1:0] rand_w, fresh_w, data_w, share0, share1;
  logic [23:0] exh_cnt;

  abr_mlkem_mask_prng #(.OUT_W(96)) u_prng (
    .clk_i(clk), .rst_b(rst_b), .zeroize_i(1'b0), .seed_en_i(pseed_en),
    .key_i(pkey), .iv_i(piv), .rand_o(prng_w), .ready_o(prng_ready));

  always_comb begin
    if (exh)                rand_w = {fresh_w[95:24], exh_cnt};
    else if (src == "fresh") rand_w = fresh_w;
    else                    rand_w = prng_w;
  end

  abr_splitter dut (
    .clk(clk), .reset_n(rst_b), .zeroize(1'b0), .en_i(1'b1), .mode(!mldsa),
    .data_i(data_w), .rand_i(rand_w), .share0_o(share0), .share1_o(share1), .ready_o());

  function automatic int unsigned qmod();
    return mldsa ? MLDSA_Q : MLKEM_Q;
  endfunction

  function automatic int unsigned fmask(int unsigned slot);
    longint unsigned p;
    if (!mldsa) begin
      p = longint'(slot & 24'hFFFFFF) * MLKEM_Q;
      return int'(p >> 24);
    end
    slot = slot & 23'h7FFFFF;
    return (slot >= MLDSA_Q) ? slot - MLDSA_Q : slot;
  endfunction

  // Ring buffers indexed by word number mod 8: Rr[t] = slot the mask of
  // word t is derived from (rand_w sampled one edge before data(t)).
  int unsigned Rr [8][COEFF_PER_CLK];
  int unsigned dr [8][COEFF_PER_CLK];
  int fd, errs, checked, n_words;
  int unsigned hcnt [];

  initial begin
    int unsigned s, q;
    if (!$value$plusargs("SEED=%d", s)) s = 1;
    if (!$value$plusargs("N=%d", N)) N = 4096;
    if (!$value$plusargs("SRC=%s", src)) src = "prng";
    mldsa   = $test$plusargs("MLDSA");
    exh     = $test$plusargs("EXH");
    mut_act = $test$plusargs("MUTATE_ACTUAL");
    mut_exp = $test$plusargs("MUTATE_EXPECTED");
    drop    = $test$plusargs("DROP_OUTPUT");
    injx    = $test$plusargs("INJECT_X");
    if (exh) begin N = 1 << 24; mldsa = 0; end
    void'($urandom(s));
    q = qmod();
    pkey = {$urandom, $urandom, $urandom}; piv = {$urandom, $urandom, $urandom};
    pseed_en = 0; data_w = '0; fresh_w = '0; exh_cnt = '0;
    errs = 0; checked = 0; n_words = 0;
    fd = 0;
    if ($value$plusargs("DUMP=%s", dump) && !exh) begin
      fd = $fopen(dump, "w");
      $fwrite(fd, "# t lane R d share1 src=%s mldsa=%0d seed=%0d\n", src, mldsa, s);
    end
    if (exh) hcnt = new[MLKEM_Q];
    repeat (3) @(posedge clk);
    rst_b = 1;
    @(negedge clk); pseed_en = 1;
    @(negedge clk); pseed_en = 0;
    while (!prng_ready) @(negedge clk);
    for (int k = 0; k < COEFF_PER_CLK; k++) Rr[0][k] = rand_w[k*REG_SIZE +: REG_SIZE];
    for (int unsigned t = 0; t < N + 2; t++) begin
      @(negedge clk);
      if (t < N) begin
        for (int k = 0; k < COEFF_PER_CLK; k++) begin
          int unsigned d;
          d = exh ? 0 : $urandom_range(q - 1);
          dr[t%8][k] = d;
          data_w[k*REG_SIZE +: REG_SIZE] = REG_SIZE'(d);
          fresh_w[k*REG_SIZE +: REG_SIZE] = REG_SIZE'($urandom);
        end
        if (injx && t == N / 2) data_w[0] = 1'bx;
        exh_cnt = 24'(t + 1);
        #1;
        for (int k = 0; k < COEFF_PER_CLK; k++) Rr[(t+1)%8][k] = rand_w[k*REG_SIZE +: REG_SIZE];
      end
      if (t >= 2 && !(drop && t == N + 1)) begin
        for (int k = 0; k < COEFF_PER_CLK; k++) begin
          logic [REG_SIZE-1:0] s1, s0;
          int unsigned r, d;
          s1 = share1[k*REG_SIZE +: REG_SIZE];
          s0 = share0[k*REG_SIZE +: REG_SIZE];
          if (mut_act && t - 2 == N / 2 && k == 1) s1[0] = ~s1[0];
          r = fmask(Rr[(t-2)%8][k]);
          d = dr[(t-2)%8][k];
          if (mut_exp && t - 2 == N / 2 && k == 2) d = (d + 1) % q;
          checked++;
          if ($isunknown({s0, s1}) || s0 != r || s1 >= q || s0 >= q || ((s0 + s1) % q) != d) begin
            errs++;
            if (errs < 5) $display("MISMATCH t=%0d lane=%0d s0=%0d r=%0d s1=%0d d=%0d", t-2, k, s0, r, s1, d);
          end
          if (exh && k == 0 && !$isunknown(s0) && s0 < MLKEM_Q) hcnt[s0]++;
          if (fd) $fwrite(fd, "%0d %0d %0d %0d %0d\n", t-2, k, Rr[(t-2)%8][k], dr[(t-2)%8][k], s1);
        end
        n_words++;
      end
    end
    if (fd) $fclose(fd);
    if (exh && $value$plusargs("HIST=%s", hist)) begin
      fd = $fopen(hist, "w");
      $fwrite(fd, "# r count (lane 0, all 2^24 slot values)\n");
      for (int r = 0; r < MLKEM_Q; r++) $fwrite(fd, "%0d %0d\n", r, hcnt[r]);
      $fclose(fd);
    end
    $display("SPLITTER_TB src=%s mldsa=%0d exh=%0d words=%0d checked=%0d errors=%0d",
             src, mldsa, exh, n_words, checked, errs);
    if (errs != 0 || checked != N * COEFF_PER_CLK)
      $fatal(1, "TEST FAILED errors=%0d checked=%0d expected=%0d", errs, checked, N * COEFF_PER_CLK);
    $display("TEST PASSED");
    $finish;
  end
endmodule
