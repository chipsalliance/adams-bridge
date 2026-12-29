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
// tb_abr_mlkem_masked_eq_acc.sv
// --------
// Self-checking testbench for abr_mlkem_masked_eq_acc (LANES = 4).
// Each trial: start_i, N valid beats with random bubbles (junk match data
// during bubbles), finish_i sampled 1..3 cycles after the last beat (1 is
// the spacing abr_mlkem_masked_ct_check uses). Expected
//   eq = (N == exp_count) && AND of all lane matches of all valid beats.
// Trial types: all match, single mismatch, sparse mismatches, random
// matches, count mismatch. N in 1..40, 2..3 and 320 (ML-KEM-1024
// ciphertext: 1280 coefficients / 4 lanes).
// eq_valid_o must stay low until exactly LV+1 edges after the edge that
// sampled finish_i, then hold its value until the next start_i.
//
//======================================================================

`timescale 1ns/1ps

module tb_abr_mlkem_masked_eq_acc;
  import abr_mlkem_mask_tb_pkg::*;

  localparam int LANES  = 4;
  localparam int CW     = 16;
  localparam int NT     = 2 * LANES - 1;
  localparam int LV     = $clog2(2 * LANES);
  localparam int NTRIAL = 300;

  logic clk = 1'b0;
  logic rst_b = 1'b0;
  logic zeroize = 1'b0;
  always #5 clk = ~clk;

  logic             start, valid, finish;
  logic [CW-1:0]    exp_count;
  logic [LANES-1:0] match_s0, match_s1;
  logic [LANES-1:0] z_acc;
  logic [NT-1:0]    z_tree;
  logic             eq_valid, eq_s0, eq_s1;

  abr_mlkem_masked_eq_acc #(
    .LANES (LANES), .CW (CW)
  ) dut (
    .clk_i       (clk),
    .rst_b       (rst_b),
    .zeroize_i   (zeroize),
    .start_i     (start),
    .valid_i     (valid),
    .finish_i    (finish),
    .exp_count_i (exp_count),
    .match_s0_i  (match_s0),
    .match_s1_i  (match_s1),
    .z_acc_i     (z_acc),
    .z_tree_i    (z_tree),
    .eq_valid_o  (eq_valid),
    .eq_s0_o     (eq_s0),
    .eq_s1_o     (eq_s1)
  );

  tb_ctrl ctrl;
  logic [1:0] mut_snap;   // static: force sources may not be automatic

  // Fresh randomness every cycle.
  always @(negedge clk) begin
    z_acc  <= LANES'($urandom());
    z_tree <= NT'($urandom());
  end

  // ---------------- per-cycle trace for the model cross-check ----------------
  int dump_fd = 0;
  int dump_cycles = 40000;
  int cyc = 0;
  logic [1:0] t_acc_s0 [LANES];
  logic [1:0] t_acc_s1 [LANES];
  logic [3:0] t_dom    [LANES];   // {t_a0b0_q, t_a1b1_q, t0_q, t1_q}
  logic [LANES-1:0] t_tr_a0b0 [LV];
  logic [LANES-1:0] t_tr_a1b1 [LV];
  logic [LANES-1:0] t_tr_t0   [LV];
  logic [LANES-1:0] t_tr_t1   [LV];

  for (genvar l = 0; l < LANES; l++) begin : g_tap_lane
    assign t_acc_s0[l] = dut.g_lane[l].acc_s0_q;
    assign t_acc_s1[l] = dut.g_lane[l].acc_s1_q;
    assign t_dom[l] = {dut.g_lane[l].u_acc.gen_inner_domain_regs.t_a0b0_q,
                       dut.g_lane[l].u_acc.gen_inner_domain_regs.t_a1b1_q,
                       dut.g_lane[l].u_acc.t0_q, dut.g_lane[l].u_acc.t1_q};
  end
  for (genvar k = 0; k < LV; k++) begin : g_tap_lvl
    assign t_tr_a0b0[k] = LANES'(dut.g_lvl[k].u_tree.gen_inner_domain_regs.t_a0b0_q);
    assign t_tr_a1b1[k] = LANES'(dut.g_lvl[k].u_tree.gen_inner_domain_regs.t_a1b1_q);
    assign t_tr_t0[k]   = LANES'(dut.g_lvl[k].u_tree.t0_q);
    assign t_tr_t1[k]   = LANES'(dut.g_lvl[k].u_tree.t1_q);
  end

  always @(posedge clk) begin
    if (dump_fd != 0 && rst_b && cyc < dump_cycles) begin
      string s;
      s = $sformatf("D %0d start=%0h valid=%0h finish=%0h exp_count=%0h match_s0=%0h match_s1=%0h z_acc=%0h z_tree=%0h cnt_q=%0h eq_s0_q=%0h eq_s1_q=%0h",
                    cyc, start, valid, finish, exp_count, match_s0, match_s1, z_acc, z_tree,
                    dut.cnt_q, dut.eq_s0_q, dut.eq_s1_q);
      for (int l = 0; l < LANES; l++) begin
        s = {s, $sformatf(" lane%0d=%0h,%0h,%0h", l, t_acc_s0[l], t_acc_s1[l], t_dom[l])};
      end
      for (int k = 0; k < LV; k++) begin
        s = {s, $sformatf(" lvl%0d=%0h,%0h,%0h,%0h", k, t_tr_a0b0[k], t_tr_a1b1[k],
                          t_tr_t0[k], t_tr_t1[k])};
      end
      $fdisplay(dump_fd, "%s", s);
    end
    if (rst_b) cyc++;
  end

  // ---------------- stimulus and checking ----------------
  int n_s0_eq, n_true, n_trials_checked;

  task automatic idle_junk();
    valid  = 1'b0;
    start  = 1'b0;
    finish = 1'b0;
    match_s0 = LANES'($urandom());
    match_s1 = LANES'($urandom());
  endtask

  // Wait one cycle; eq_valid_o must be low before the result is due.
  task automatic step_expect_idle(input string where);
    @(negedge clk);
    if (eq_valid !== 1'b0) ctrl.error($sformatf("eq_valid_o=%b during %s", eq_valid, where));
  endtask

  task automatic run_trial(input int trial, input int ttype, input int n);
    logic [LANES-1:0] m [];
    bit   all_ok;
    int   cnt_exp;
    bit   e;
    int   wait_n;
    bit   seen;

    m = new[n];
    for (int b = 0; b < n; b++) m[b] = '1;
    case (ttype)
      1: m[$urandom_range(0, n - 1)][$urandom_range(0, LANES - 1)] = 1'b0;
      2: for (int b = 0; b < n; b++)
           for (int l = 0; l < LANES; l++)
             if ($urandom_range(0, 99) < 3) m[b][l] = 1'b0;
      4: for (int b = 0; b < n; b++) m[b] = LANES'($urandom());
      default: ;
    endcase
    all_ok = 1'b1;
    for (int b = 0; b < n; b++) all_ok &= &m[b];
    cnt_exp = n;
    if (ttype == 3) cnt_exp = (n == 1 || $urandom_range(0, 1)) ? n + 1 : n - 1;
    e = all_ok && (cnt_exp == n);

    // start
    idle_junk();
    start     = 1'b1;
    exp_count = CW'(cnt_exp);
    @(negedge clk);   // eq_valid of the previous trial may still be high here
    for (int b = 0; b < n; b++) begin
      idle_junk();
      while ($urandom_range(0, 99) < 30) begin
        step_expect_idle("bubble");
        idle_junk();
      end
      valid    = 1'b1;
      match_s1 = LANES'($urandom());
      match_s0 = m[b] ^ match_s1;
      if (ctrl.inject_x && trial == 30 && b == 5) begin
        match_s0[2] = 1'bx;
        $display("[%s] control: driving X on match_s0_i[2] in trial %0d beat %0d", ctrl.name, trial, b);
      end
      if (ctrl.mutate_actual && trial == 20 && b == 3) begin
        fork
          begin
            @(negedge clk);
            mut_snap = ~dut.g_lane[1].acc_s0_q;
            $display("[%s] control: flipping g_lane[1].acc_s0_q for one cycle", ctrl.name);
            force dut.g_lane[1].acc_s0_q = mut_snap;
            @(negedge clk);
            release dut.g_lane[1].acc_s0_q;
          end
        join_none
      end
      step_expect_idle("beats");
    end
    // gap of 0..2 idle cycles, then finish (0 = finish sampled on the cycle
    // after the last beat, as abr_mlkem_masked_ct_check drives it)
    repeat ($urandom_range(0, 2)) begin
      idle_junk();
      step_expect_idle("gap");
    end
    idle_junk();
    finish = 1'b1;
    if (ctrl.drop_output && trial == 40) begin
      $display("[%s] control: suppressing eq_valid of trial %0d", ctrl.name, trial);
      force dut.eq_valid_q = 1'b0;
    end
    // eq_valid_q loads at the (LV+1)-th edge after the edge sampling finish_i,
    // i.e. it is first visible at the (LV+2)-th negedge from here.
    seen = 0;
    wait_n = 0;
    while (!seen && wait_n < LV + 8) begin
      @(negedge clk);
      idle_junk();
      wait_n++;
      if (eq_valid === 1'b1) seen = 1;
      else if (eq_valid !== 1'b0) ctrl.error($sformatf("eq_valid_o=%b in trial %0d", eq_valid, trial));
    end
    if (ctrl.drop_output && trial == 40) release dut.eq_valid_q;
    if (!seen) begin
      ctrl.error($sformatf("trial %0d: eq_valid_o not observed", trial));
    end else begin
      bit ee;
      logic s0, s1;
      ctrl.check(wait_n == LV + 2,
                 $sformatf("trial %0d: eq_valid_o after %0d cycles, expected %0d", trial, wait_n, LV + 2));
      ee = e;
      if (ctrl.take_expected_mutation()) ee = ~ee;
      s0 = eq_s0;
      s1 = eq_s1;
      ctrl.check(!$isunknown({s0, s1}) && ((s0 ^ s1) == ee),
                 $sformatf("trial %0d type %0d n=%0d: eq shares (%b,%b) exp %0d", trial, ttype, n, s0, s1, ee));
      if (s0 == e) n_s0_eq++;
      if (e) n_true++;
      n_trials_checked++;
      // Hold until the next start.
      repeat ($urandom_range(1, 3)) begin
        @(negedge clk);
        ctrl.check(eq_valid === 1'b1 && eq_s0 === s0 && eq_s1 === s1,
                   $sformatf("trial %0d: result not held", trial));
      end
    end
  endtask

  initial begin
    string dump_file;
    int    n_exp;

    ctrl = new("tb_abr_mlkem_masked_eq_acc");
    if (ctrl.want_assert_off()) $assertoff(0, tb_abr_mlkem_masked_eq_acc);
    if ($value$plusargs("DUMP=%s", dump_file)) begin
      dump_fd = $fopen(dump_file, "w");
      if (dump_fd == 0) $fatal(1, "cannot open %s", dump_file);
      void'($value$plusargs("DUMP_CYCLES=%d", dump_cycles));
      $fdisplay(dump_fd, "H tb=eq_acc lanes=%0d lv=%0d", LANES, LV);
    end

    start     = 1'b0;
    valid     = 1'b0;
    finish    = 1'b0;
    exp_count = '0;
    match_s0  = '0;
    match_s1  = '0;

    repeat (5) @(negedge clk);
    rst_b = 1'b1;
    repeat (2) @(negedge clk);

    n_exp = 0;
    for (int t = 0; t < NTRIAL; t++) begin
      int ttype, n, r;
      r = $urandom_range(0, 99);
      ttype = (r < 35) ? 0 : (r < 60) ? 1 : (r < 75) ? 2 : (r < 90) ? 3 : 4;
      r = $urandom_range(0, 99);
      n = (r < 85) ? $urandom_range(1, 40) : (r < 95) ? 320 : $urandom_range(2, 3);
      if (t == 20 || t == 30) begin
        ttype = 0;
        n = 10;
      end
      run_trial(t, ttype, n);
      n_exp++;
    end

    ctrl.check(n_trials_checked == n_exp,
               $sformatf("checked %0d of %0d trials", n_trials_checked, n_exp));
    // Masking present: share 0 of eq agrees with eq about half the time.
    ctrl.check(n_s0_eq * 100 > n_trials_checked * 35 && n_s0_eq * 100 < n_trials_checked * 65,
               $sformatf("share 0 equals eq in %0d of %0d", n_s0_eq, n_trials_checked));
    ctrl.check(n_true * 10 > n_trials_checked && n_true * 10 < n_trials_checked * 9,
               $sformatf("eq=1 in %0d of %0d", n_true, n_trials_checked));
    $display("[%s] trials=%0d eq=1: %0d share0==eq: %0d", ctrl.name, n_trials_checked, n_true, n_s0_eq);

    // Zeroize clears accumulators to the trivial sharing and the DOM registers.
    @(negedge clk);
    zeroize = 1'b1;
    @(negedge clk);
    zeroize = 1'b0;
    begin
      bit z_ok;
      z_ok = (dut.eq_s0_q == 1'b0) && (dut.eq_s1_q == 1'b0) && (dut.eq_valid_q == 1'b0);
      for (int l = 0; l < LANES; l++) begin
        z_ok &= (t_acc_s0[l] == 2'b11) && (t_acc_s1[l] == 2'b00) && (t_dom[l] == '0);
      end
      for (int k = 0; k < LV; k++) begin
        z_ok &= (t_tr_a0b0[k] == '0) && (t_tr_a1b1[k] == '0) && (t_tr_t0[k] == '0) && (t_tr_t1[k] == '0);
      end
      ctrl.check(z_ok, "zeroize did not clear the share registers");
    end

    if (dump_fd != 0) $fclose(dump_fd);
    ctrl.finish_test(n_exp);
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
