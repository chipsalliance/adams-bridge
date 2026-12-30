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
// tb_abr_mlkem_masked_cbd.sv
// --------
// Self-checking testbench for abr_mlkem_rand_modq + abr_mlkem_masked_cbd_lane.
//   - rand_modq: r == (R * q) >> K for every cycle.
//   - CBD mode:  (coef_s0 + coef_s1) mod q == SamplePolyCBD_eta(b)  (FIPS 203 Alg. 8)
//   - MSG mode:  (msg_s0[k] + msg_s1[k]) mod q == Decompress_1(b[k])
// Modes and bubbles are randomly interleaved every cycle. Expected values
// come from abr_mlkem_mask_tb_pkg (written from FIPS 203).
// PAD_ETA2 = 1 (ETA = 3 only) drives eta = 2 samples b3..b0 as
// {0, b3, b2, 0, b1, b0} with zero padding in both shares, as the sampler's
// masked CBD bank does, and checks against SamplePolyCBD_2.
//
//======================================================================

`timescale 1ns/1ps

module tb_abr_mlkem_masked_cbd #(
  parameter int ETA      = 2,
  parameter bit PAD_ETA2 = 1'b0
);
  import abr_mlkem_mask_tb_pkg::*;

  localparam int QW   = 12;
  localparam int K    = 24;
  localparam int NB   = 2 * ETA;
  localparam int NTXN = 8000;

  logic clk = 1'b0;
  logic rst_b = 1'b0;
  logic zeroize = 1'b0;
  always #5 clk = ~clk;

  logic              valid, mode_msg;
  logic [NB-1:0]     b_s0, b_s1;
  logic [NB*K-1:0]   rbits;
  logic [NB*QW-1:0]  rnd;
  logic              msg_valid, coef_valid;
  logic [NB*QW-1:0]  msg_s0, msg_s1;
  logic [QW-1:0]     coef_s0, coef_s1;

  abr_mlkem_rand_modq #(
    .Q (Q), .QW (QW), .K (K), .N (NB)
  ) u_rand (
    .clk_i     (clk),
    .rst_b     (rst_b),
    .zeroize_i (zeroize),
    .rnd_i     (rbits),
    .r_o       (rnd)
  );

  abr_mlkem_masked_cbd_lane #(
    .Q (Q), .QW (QW), .ETA (ETA)
  ) dut (
    .clk_i        (clk),
    .rst_b        (rst_b),
    .zeroize_i    (zeroize),
    .valid_i      (valid),
    .mode_msg_i   (mode_msg),
    .b_s0_i       (b_s0),
    .b_s1_i       (b_s1),
    .rnd_i        (rnd),
    .msg_valid_o  (msg_valid),
    .msg_s0_o     (msg_s0),
    .msg_s1_o     (msg_s1),
    .coef_valid_o (coef_valid),
    .coef_s0_o    (coef_s0),
    .coef_s1_o    (coef_s1)
  );

  tb_ctrl ctrl;

  function automatic logic [NB-1:0] pad_eta2(input logic [3:0] v);
    return NB'({1'b0, v[3:2], 1'b0, v[1:0]});
  endfunction

  // ---------------- scoreboard ----------------
  logic [NB-1:0] exp_msg_q[$];
  int            exp_coef_q[$];
  int            n_exp_cmp;
  int            n_msg_out, n_coef_out;
  int            n_msg_s0_eq, n_coef_s0_eq;
  bit            dropped;
  bit            rand_chk_en;
  logic [NB*K-1:0] rbits_edge;

  always @(posedge clk) rbits_edge <= rbits;

  function automatic int rand_ref(input logic [K-1:0] r);
    longint p;
    p = longint'(r) * Q;
    return int'(p >>> K);
  endfunction

  always @(negedge clk) begin
    if (rst_b && ctrl != null) begin
      if ($isunknown({msg_valid, coef_valid})) begin
        ctrl.error("output valid is X");
      end

      if (rand_chk_en) begin
        for (int n = 0; n < NB; n++) begin
          ctrl.check(rnd[n*QW +: QW] === QW'(rand_ref(rbits_edge[n*K +: K])),
                     $sformatf("rand_modq[%0d] got %0d exp %0d", n, rnd[n*QW +: QW],
                               rand_ref(rbits_edge[n*K +: K])));
        end
      end

      if (msg_valid === 1'b1) begin
        n_msg_out++;
        if (ctrl.drop_output && !dropped && n_msg_out == 50) begin
          dropped = 1;
          $display("[%s] control: dropping message output %0d", ctrl.name, n_msg_out);
        end else if (exp_msg_q.size() == 0) begin
          ctrl.error("unexpected message output");
        end else begin
          logic [NB-1:0] bits;
          bits = exp_msg_q.pop_front();
          for (int k = 0; k < NB; k++) begin
            int exp_v, s0, s1;
            exp_v = decompress(int'(bits[k]), 1);
            if (ctrl.take_expected_mutation()) exp_v = (exp_v + 1) % Q;
            s0 = int'(msg_s0[k*QW +: QW]);
            s1 = int'(msg_s1[k*QW +: QW]);
            ctrl.check(!$isunknown({msg_s0[k*QW +: QW], msg_s1[k*QW +: QW]}) &&
                       (s0 < Q) && (s1 < Q) && (modq(s0 + s1) == exp_v),
                       $sformatf("msg[%0d] shares (%0h,%0h) exp %0d", k,
                                 msg_s0[k*QW +: QW], msg_s1[k*QW +: QW], exp_v));
            if (s0 == exp_v) n_msg_s0_eq++;
          end
        end
      end

      if (coef_valid === 1'b1) begin
        n_coef_out++;
        if (ctrl.drop_output && !dropped && n_coef_out == 50) begin
          dropped = 1;
          $display("[%s] control: dropping coefficient output %0d", ctrl.name, n_coef_out);
        end else if (exp_coef_q.size() == 0) begin
          ctrl.error("unexpected coefficient output");
        end else begin
          int exp_v, s0, s1;
          exp_v = exp_coef_q.pop_front();
          if (ctrl.take_expected_mutation()) exp_v = (exp_v + 1) % Q;
          s0 = int'(coef_s0);
          s1 = int'(coef_s1);
          ctrl.check(!$isunknown({coef_s0, coef_s1}) && (s0 < Q) && (s1 < Q) &&
                     (modq(s0 + s1) == exp_v),
                     $sformatf("coef shares (%0h,%0h) exp %0d", coef_s0, coef_s1, exp_v));
          if (s0 == exp_v) n_coef_s0_eq++;
        end
      end
    end
  end

  // ---------------- per-cycle trace for the model cross-check ----------------
  int dump_fd = 0;
  int dump_cycles = 4000;
  int cyc = 0;
  logic [QW-1:0] t_r0 [NB];
  logic [QW-1:0] t_r  [NB];
  logic [QW-1:0] t_a0 [NB];
  logic [QW-1:0] t_a1 [NB];
  logic          t_x1 [NB];

  for (genvar k = 0; k < NB; k++) begin : g_tap
    assign t_r0[k] = dut.g_b2a[k].u_b2a.r0_q;
    assign t_r[k]  = dut.g_b2a[k].u_b2a.r_q;
    assign t_a0[k] = dut.g_b2a[k].u_b2a.a_s0_q;
    assign t_a1[k] = dut.g_b2a[k].u_b2a.a_s1_q;
    assign t_x1[k] = dut.g_b2a[k].u_b2a.x_s1_q;
  end

  // Record at edge k: inputs consumed at edge k and registers after edge k-1.
  always @(posedge clk) begin
    if (dump_fd != 0 && rst_b && cyc < dump_cycles) begin
      string s;
      s = $sformatf("D %0d valid=%0h mode=%0h b_s0=%0h b_s1=%0h rnd=%0h coef_s0_q=%0h coef_s1_q=%0h",
                    cyc, valid, mode_msg, b_s0, b_s1, rnd, dut.coef_s0_q, dut.coef_s1_q);
      for (int k = 0; k < NB; k++) begin
        s = {s, $sformatf(" g_b2a[%0d].r0_q=%0h g_b2a[%0d].r_q=%0h g_b2a[%0d].x_s1_q=%0h g_b2a[%0d].a_s0_q=%0h g_b2a[%0d].a_s1_q=%0h",
                          k, t_r0[k], k, t_r[k], k, t_x1[k], k, t_a0[k], k, t_a1[k])};
      end
      $fdisplay(dump_fd, "%s", s);
    end
    if (rst_b) cyc++;
  end

  // ---------------- control: internal share corruption ----------------
  task automatic mutate_actual();
    repeat (2000) @(negedge clk);
    $display("[%s] control: forcing g_b2a[1].u_b2a.r0_q = 0 for 32 cycles", ctrl.name);
    force dut.g_b2a[1].u_b2a.r0_q = '0;
    repeat (32) @(negedge clk);
    release dut.g_b2a[1].u_b2a.r0_q;
  endtask

  // ---------------- stimulus ----------------
  initial begin
    string dump_file;
    int    n_txn, n_msg_txn, n_coef_txn;
    bit    x_done;

    ctrl = new($sformatf("tb_abr_mlkem_masked_cbd_eta%0d%s", ETA, PAD_ETA2 ? "_pad2" : ""));
    if (PAD_ETA2 && ETA != 3) $fatal(1, "PAD_ETA2 requires ETA = 3");
    if (ctrl.want_assert_off()) $assertoff(0, tb_abr_mlkem_masked_cbd);
    if ($value$plusargs("DUMP=%s", dump_file)) begin
      dump_fd = $fopen(dump_file, "w");
      if (dump_fd == 0) $fatal(1, "cannot open %s", dump_file);
      void'($value$plusargs("DUMP_CYCLES=%d", dump_cycles));
      $fdisplay(dump_fd, "H tb=cbd eta=%0d q=%0d qw=%0d", ETA, Q, QW);
    end

    valid    = 1'b0;
    mode_msg = 1'b0;
    b_s0     = '0;
    b_s1     = '0;
    rbits    = '0;
    n_exp_cmp = 0;
    x_done   = 0;

    repeat (5) @(negedge clk);
    rst_b = 1'b1;

    if (ctrl.mutate_actual) begin
      fork
        mutate_actual();
      join_none
    end

    n_txn = 0;
    n_msg_txn = 0;
    n_coef_txn = 0;
    while (n_txn < NTXN) begin
      logic [NB-1:0] b;
      logic [3:0]    b2;
      @(negedge clk);
      if (cyc >= 2) rand_chk_en = 1'b1;
      for (int n = 0; n < NB; n++) rbits[n*K +: K] = K'($urandom());
      valid    = ($urandom_range(0, 99) < 85);
      mode_msg = $urandom_range(0, 1);
      b        = NB'($urandom());
      b_s1     = NB'($urandom());
      b2       = 4'($urandom());
      if (PAD_ETA2) begin
        b    = pad_eta2(b2);
        b_s1 = pad_eta2(4'(b_s1));
      end
      b_s0     = b ^ b_s1;
      if (valid) begin
        n_txn++;
        if (mode_msg) begin
          exp_msg_q.push_back(b);
          n_msg_txn++;
          n_exp_cmp += NB;
        end else begin
          exp_coef_q.push_back(PAD_ETA2 ? cbd_ref(8'(b2), 2) : cbd_ref(8'(b), ETA));
          n_coef_txn++;
          n_exp_cmp += 1;
        end
        if (ctrl.inject_x && !x_done && n_txn == 300) begin
          x_done = 1;
          b_s0[0] = 1'bx;
          $display("[%s] control: driving X on b_s0_i[0] for transaction %0d", ctrl.name, n_txn);
        end
      end
    end

    @(negedge clk);
    valid = 1'b0;
    repeat (10) @(negedge clk);

    ctrl.check(exp_msg_q.size() == 0 && exp_coef_q.size() == 0,
               $sformatf("missing outputs: %0d message, %0d coefficient",
                         exp_msg_q.size(), exp_coef_q.size()));
    ctrl.check(n_msg_out == n_msg_txn && n_coef_out == n_coef_txn,
               $sformatf("output counts msg %0d/%0d coef %0d/%0d",
                         n_msg_out, n_msg_txn, n_coef_out, n_coef_txn));

    // Masking present: share 0 alone must not reveal the value (~1/q hits).
    ctrl.check(n_msg_s0_eq * 100 < n_msg_txn * NB,
               $sformatf("message share 0 equals value in %0d of %0d", n_msg_s0_eq, n_msg_txn * NB));
    ctrl.check(n_coef_s0_eq * 100 < n_coef_txn,
               $sformatf("coefficient share 0 equals value in %0d of %0d", n_coef_s0_eq, n_coef_txn));
    $display("[%s] msg_txn=%0d coef_txn=%0d share0==value: msg %0d coef %0d",
             ctrl.name, n_msg_txn, n_coef_txn, n_msg_s0_eq, n_coef_s0_eq);

    // Zeroize clears every share register.
    rand_chk_en = 1'b0;
    @(negedge clk);
    zeroize = 1'b1;
    @(negedge clk);
    zeroize = 1'b0;
    begin
      bit z_ok;
      z_ok = (dut.coef_s0_q == '0) && (dut.coef_s1_q == '0) && (u_rand.r_o == '0);
      for (int k = 0; k < NB; k++) begin
        z_ok &= (t_r0[k] == '0) && (t_r[k] == '0) && (t_a0[k] == '0) && (t_a1[k] == '0) &&
                (t_x1[k] == 1'b0);
      end
      ctrl.check(z_ok, "zeroize did not clear all share registers");
    end

    if (dump_fd != 0) $fclose(dump_fd);
    ctrl.finish_test(n_exp_cmp);
  end

  final begin
    if (ctrl != null) ctrl.report_early_end();
  end

  initial begin
    #50ms;
    $display("[tb] ERROR: global timeout");
    $fatal(1, "timeout");
  end

endmodule
