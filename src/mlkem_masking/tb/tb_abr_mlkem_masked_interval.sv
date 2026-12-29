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
// tb_abr_mlkem_masked_interval.sv
// --------
// Self-checking testbench for abr_mlkem_interval_bounds and
// abr_mlkem_masked_interval_lane.
//   Part A: for every d in 1..11, every x in Z_q lies in the interval of
//           its own code Compress_d(x), and the interval lengths sum to q
//           (so the intervals partition Z_q: x in I_c <=> Compress_d(x) = c).
//   Part B: masked lane, expected match = [Compress_d(a) == c] from the
//           FIPS 203 formula in abr_mlkem_mask_tb_pkg (not from the bounds
//           module). Random d/codes first, then exhaustive a in Z_q for
//           d in {1, 4, 5, 10, 11} with c = Compress_d(a), +1, -1.
//           neg1 and the sharing of a are random for every transaction.
//
//======================================================================

`timescale 1ns/1ps

module tb_abr_mlkem_masked_interval;
  import abr_mlkem_mask_tb_pkg::*;

  localparam int QW   = 12;
  localparam int DMAX = 11;
  localparam int DW   = $clog2(DMAX + 1);
  localparam int RW   = 5 * QW - 1;
  localparam int LAT  = QW + 4;
  localparam int NRND = 6000;

  logic clk = 1'b0;
  logic rst_b = 1'b0;
  logic zeroize = 1'b0;
  always #5 clk = ~clk;

  // ---------------- bounds module under exhaustive check ----------------
  logic [DMAX-1:0] bc_code;
  logic [DW-1:0]   bc_d;
  logic [QW-1:0]   bc_lo, bc_len;

  abr_mlkem_interval_bounds #(
    .Q (Q), .QW (QW), .DMAX (DMAX)
  ) u_bounds_chk (
    .code_i (bc_code),
    .d_i    (bc_d),
    .lo_o   (bc_lo),
    .len_o  (bc_len)
  );

  // ---------------- lane with its bounds helper ----------------
  logic            valid, neg1;
  logic [DMAX-1:0] code;
  logic [DW-1:0]   d;
  logic [QW-1:0]   lo, len;
  logic [QW-1:0]   a_s0, a_s1;
  logic [RW-1:0]   rnd;
  logic            valid_o, match_s0, match_s1;

  abr_mlkem_interval_bounds #(
    .Q (Q), .QW (QW), .DMAX (DMAX)
  ) u_bounds (
    .code_i (code),
    .d_i    (d),
    .lo_o   (lo),
    .len_o  (len)
  );

  abr_mlkem_masked_interval_lane #(
    .Q (Q), .QW (QW)
  ) dut (
    .clk_i      (clk),
    .rst_b      (rst_b),
    .zeroize_i  (zeroize),
    .valid_i    (valid),
    .a_s0_i     (a_s0),
    .a_s1_i     (a_s1),
    .neg1_i     (neg1),
    .lo_i       (lo),
    .len_i      (len),
    .rnd_i      (rnd),
    .valid_o    (valid_o),
    .match_s0_o (match_s0),
    .match_s1_o (match_s1)
  );

  tb_ctrl ctrl;

  // ---------------- scoreboard ----------------
  bit exp_q[$];
  int n_out, n_s0_eq, n_true;
  bit dropped;

  always @(negedge clk) begin
    if (rst_b && ctrl != null) begin
      if ($isunknown(valid_o)) ctrl.error("valid_o is X");
      if (valid_o === 1'b1) begin
        n_out++;
        if (ctrl.drop_output && !dropped && n_out == 1000) begin
          dropped = 1;
          $display("[%s] control: dropping output %0d", ctrl.name, n_out);
        end else if (exp_q.size() == 0) begin
          ctrl.error("unexpected output");
        end else begin
          bit e;
          e = exp_q.pop_front();
          if (ctrl.take_expected_mutation()) e = ~e;
          ctrl.check(!$isunknown({match_s0, match_s1}) && ((match_s0 ^ match_s1) == e),
                     $sformatf("output %0d: shares (%b,%b) exp %0d", n_out, match_s0, match_s1, e));
          if (match_s0 == e) n_s0_eq++;
          if (e) n_true++;
        end
      end
    end
  end

  // ---------------- per-cycle trace for the model cross-check ----------------
  int dump_fd = 0;
  int dump_cycles = 2500;
  int cyc = 0;
  logic [3:0] t_fa_res [QW];
  logic [1:0] t_fa_bx  [QW];
  logic [1:0] t_fa_bs  [QW];
  logic [3:0] t_c1_res [QW];
  logic [3:0] t_c2_res [QW];

  for (genvar i = 0; i < QW; i++) begin : g_tap_fa
    assign t_fa_res[i] = dut.g_fa[i].u_fa.u_abr_masked_AND.resharing;
    assign t_fa_bx[i]  = dut.g_fa[i].u_fa.buffered_x;
    assign t_fa_bs[i]  = dut.g_fa[i].u_fa.buffered_sum;
  end
  assign t_c1_res[0] = '0;
  assign t_c2_res[0] = '0;
  for (genvar i = 1; i < QW; i++) begin : g_tap_cmp
    assign t_c1_res[i] = dut.g_cmp[i].u_and1.resharing;
    assign t_c2_res[i] = dut.g_cmp[i].u_and2.resharing;
  end

  function automatic string arr12(input logic [QW-1:0] v [QW]);
    string s;
    s = $sformatf("%0h", v[0]);
    for (int j = 1; j < QW; j++) s = {s, $sformatf(",%0h", v[j])};
    return s;
  endfunction

  function automatic string arr4(input logic [3:0] v [QW]);
    string s;
    s = $sformatf("%0h", v[0]);
    for (int j = 1; j < QW; j++) s = {s, $sformatf(",%0h", v[j])};
    return s;
  endfunction

  function automatic string arr2(input logic [1:0] v [QW]);
    string s;
    s = $sformatf("%0h", v[0]);
    for (int j = 1; j < QW; j++) s = {s, $sformatf(",%0h", v[j])};
    return s;
  endfunction

  always @(posedge clk) begin
    if (dump_fd != 0 && rst_b && cyc < dump_cycles) begin
      string s;
      s = $sformatf("D %0d valid=%0h a_s0=%0h a_s1=%0h neg1=%0h lo=%0h len=%0h rnd=%0h",
                    cyc, valid, a_s0, a_s1, neg1, lo, len, rnd);
      s = {s, " x_s0_q=", arr12(dut.x_s0_q), " x_s1_q=", arr12(dut.x_s1_q),
           " y_s0_q=", arr12(dut.y_s0_q), " y_s1_q=", arr12(dut.y_s1_q)};
      s = {s, " fa_res=", arr4(t_fa_res), " fa_bx=", arr2(t_fa_bx), " fa_bs=", arr2(t_fa_bs),
           " cmp1_res=", arr4(t_c1_res), " cmp2_res=", arr4(t_c2_res)};
      s = {s, $sformatf(" ge1_q=%0h ge2_q=%0h c_q=%0h g1_q=%0h mux_res=%0h match_s0_q=%0h match_s1_q=%0h",
                        dut.ge1_q, dut.ge2_q, dut.c_q, dut.g1_q, dut.u_mux_and.resharing,
                        dut.match_s0_q, dut.match_s1_q)};
      $fdisplay(dump_fd, "%s", s);
    end
    if (rst_b) cyc++;
  end

  // ---------------- control: internal share corruption ----------------
  task automatic mutate_actual();
    repeat (3000) @(negedge clk);
    $display("[%s] control: forcing c_q = 2'b00 for 64 cycles", ctrl.name);
    force dut.c_q = 2'b00;
    repeat (64) @(negedge clk);
    release dut.c_q;
  endtask

  // ---------------- stimulus ----------------
  int n_txn;
  bit x_done;

  task automatic drive_txn(input int a, input int dd, input int c);
    int s1;
    bit e;
    // Random bubbles carrying junk.
    while ($urandom_range(0, 99) < 10) begin
      valid = 1'b0;
      a_s0  = QW'($urandom_range(0, Q - 1));
      a_s1  = QW'($urandom_range(0, Q - 1));
      neg1  = $urandom_range(0, 1);
      d     = DW'($urandom_range(1, DMAX));
      code  = '0;
      rnd   = {$urandom(), $urandom()};
      @(negedge clk);
    end
    s1    = $urandom_range(0, Q - 1);
    neg1  = $urandom_range(0, 1);
    a_s1  = QW'(s1);
    // a = a_s0 + (neg1 ? -a_s1 : a_s1)
    a_s0  = QW'(neg1 ? modq(a + s1) : modq(a - s1));
    d     = DW'(dd);
    code  = DMAX'(c);
    rnd   = {$urandom(), $urandom()};
    valid = 1'b1;
    e     = (compress(a, dd) == c);
    exp_q.push_back(e);
    n_txn++;
    if (ctrl.inject_x && !x_done && n_txn == 500) begin
      x_done = 1;
      a_s0   = 'x;
      $display("[%s] control: driving X on a_s0_i for transaction %0d", ctrl.name, n_txn);
    end
    @(negedge clk);
  endtask

  initial begin
    string dump_file;
    int    lo_tab  [2048];
    int    len_tab [2048];
    int    n_exp;

    ctrl = new("tb_abr_mlkem_masked_interval");
    if (ctrl.want_assert_off()) $assertoff(0, tb_abr_mlkem_masked_interval);
    if ($value$plusargs("DUMP=%s", dump_file)) begin
      dump_fd = $fopen(dump_file, "w");
      if (dump_fd == 0) $fatal(1, "cannot open %s", dump_file);
      void'($value$plusargs("DUMP_CYCLES=%d", dump_cycles));
      $fdisplay(dump_fd, "H tb=interval q=%0d qw=%0d", Q, QW);
    end

    valid = 1'b0;
    neg1  = 1'b0;
    a_s0  = '0;
    a_s1  = '0;
    d     = DW'(1);
    code  = '0;
    rnd   = '0;
    n_txn = 0;
    x_done = 0;

    // ---------------- Part A: bounds ----------------
    for (int dd = 1; dd <= DMAX; dd++) begin
      int sum, ncode;
      ncode = 1 << dd;
      sum = 0;
      for (int c = 0; c < ncode; c++) begin
        bc_code = DMAX'(c);
        bc_d    = DW'(dd);
        #1;
        lo_tab[c]  = int'(bc_lo);
        len_tab[c] = int'(bc_len);
        ctrl.check(!$isunknown({bc_lo, bc_len}) && lo_tab[c] < Q && len_tab[c] >= 1 &&
                   len_tab[c] < Q,
                   $sformatf("bounds d=%0d c=%0d: lo=%0d len=%0d out of range", dd, c, bc_lo, bc_len));
        sum += len_tab[c];
      end
      ctrl.check(sum == Q, $sformatf("bounds d=%0d: lengths sum to %0d", dd, sum));
      for (int x = 0; x < Q; x++) begin
        int c;
        c = compress(x, dd);
        ctrl.check(modq(x - lo_tab[c]) < len_tab[c],
                   $sformatf("bounds d=%0d: x=%0d not in interval of code %0d (lo=%0d len=%0d)",
                             dd, x, c, lo_tab[c], len_tab[c]));
      end
    end
    $display("[%s] part A done, checks=%0d", ctrl.name, ctrl.checks);

    // ---------------- Part B: masked lane ----------------
    repeat (5) @(negedge clk);
    rst_b = 1'b1;
    if (ctrl.mutate_actual) begin
      fork
        mutate_actual();
      join_none
    end

    for (int t = 0; t < NRND; t++) begin
      int a, dd, c, sel;
      a  = $urandom_range(0, Q - 1);
      dd = $urandom_range(1, DMAX);
      sel = $urandom_range(0, 3);
      c  = compress(a, dd);
      if (sel == 2) c = $urandom_range(0, (1 << dd) - 1);
      if (sel == 3) c = (c + ($urandom_range(0, 1) ? 1 : (1 << dd) - 1)) % (1 << dd);
      drive_txn(a, dd, c);
    end
    begin
      int dlist [5] = '{1, 4, 5, 10, 11};
      foreach (dlist[i]) begin
        int dd, m;
        dd = dlist[i];
        m  = 1 << dd;
        for (int a = 0; a < Q; a++) begin
          int c;
          c = compress(a, dd);
          drive_txn(a, dd, c);
          drive_txn(a, dd, (c + 1) % m);
          drive_txn(a, dd, (c + m - 1) % m);
        end
      end
    end
    n_exp = n_txn;

    valid = 1'b0;
    repeat (LAT + 5) @(negedge clk);

    ctrl.check(exp_q.size() == 0, $sformatf("missing outputs: %0d", exp_q.size()));
    ctrl.check(n_out == n_exp, $sformatf("output count %0d, expected %0d", n_out, n_exp));
    // Masking present: share 0 agrees with the result about half the time.
    ctrl.check(n_s0_eq * 100 > n_out * 45 && n_s0_eq * 100 < n_out * 55,
               $sformatf("share 0 equals result in %0d of %0d", n_s0_eq, n_out));
    // Both result values occur often.
    ctrl.check(n_true * 10 > n_out && n_true * 10 < n_out * 9,
               $sformatf("match=1 in %0d of %0d", n_true, n_out));
    $display("[%s] transactions=%0d match=1: %0d share0==result: %0d",
             ctrl.name, n_out, n_true, n_s0_eq);

    // Zeroize clears the share pipeline.
    @(negedge clk);
    zeroize = 1'b1;
    @(negedge clk);
    zeroize = 1'b0;
    begin
      bit z_ok;
      z_ok = (dut.c_q == '0) && (dut.g1_q == '0) && (dut.ge1_q == '0) && (dut.ge2_q == '0) &&
             (dut.match_s0_q == 1'b0) && (dut.match_s1_q == 1'b0) && (dut.v_q == '0);
      for (int j = 0; j < QW; j++) begin
        z_ok &= (dut.x_s0_q[j] == '0) && (dut.x_s1_q[j] == '0) &&
                (dut.y_s0_q[j] == '0) && (dut.y_s1_q[j] == '0) &&
                (t_fa_res[j] == '0) && (t_fa_bx[j] == '0) && (t_fa_bs[j] == '0) &&
                (t_c1_res[j] == '0) && (t_c2_res[j] == '0);
      end
      ctrl.check(z_ok, "zeroize did not clear all share registers");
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
