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
// tb_abr_mlkem_masked_key_select.sv
// --------
// Self-checking testbench for abr_mlkem_masked_key_select (DW = 64).
// Each 256-bit key is 4 beats with one fixed sel sharing; bubbles inside
// and between keys carry junk key data. Expected per beat:
//   K = sel ? K' : Krej    (FIPS 203 Alg. 18 lines 9-11)
// Output must appear exactly 2 cycles after the beat.
//
//======================================================================

`timescale 1ns/1ps

module tb_abr_mlkem_masked_key_select;
  import abr_mlkem_mask_tb_pkg::*;

  localparam int DW    = 64;
  localparam int BEATS = 4;
  localparam int NKEY  = 1500;

  logic clk = 1'b0;
  logic rst_b = 1'b0;
  logic zeroize = 1'b0;
  always #5 clk = ~clk;

  logic          valid, sel_s0, sel_s1;
  logic [DW-1:0] kp_s0, kp_s1, kr_s0, kr_s1, z;
  logic          valid_o;
  logic [DW-1:0] k_s0, k_s1;

  abr_mlkem_masked_key_select #(
    .DW (DW)
  ) dut (
    .clk_i     (clk),
    .rst_b     (rst_b),
    .zeroize_i (zeroize),
    .valid_i   (valid),
    .sel_s0_i  (sel_s0),
    .sel_s1_i  (sel_s1),
    .kp_s0_i   (kp_s0),
    .kp_s1_i   (kp_s1),
    .kr_s0_i   (kr_s0),
    .kr_s1_i   (kr_s1),
    .z_i       (z),
    .valid_o   (valid_o),
    .k_s0_o    (k_s0),
    .k_s1_o    (k_s1)
  );

  tb_ctrl ctrl;
  logic [DW-1:0] mut_snap;   // static: force sources may not be automatic

  // ---------------- scoreboard ----------------
  typedef struct {
    logic [DW-1:0] k;
    int            cyc;
  } exp_t;

  exp_t exp_q[$];
  int   n_out, n_bits_s0_eq;
  bit   dropped;
  int   cyc = 0;

  always @(negedge clk) begin
    if (rst_b && ctrl != null) begin
      if ($isunknown(valid_o)) ctrl.error("valid_o is X");
      if (valid_o === 1'b1) begin
        n_out++;
        if (ctrl.drop_output && !dropped && n_out == 100) begin
          dropped = 1;
          $display("[%s] control: dropping output %0d", ctrl.name, n_out);
        end else if (exp_q.size() == 0) begin
          ctrl.error("unexpected output");
        end else begin
          exp_t e;
          logic [DW-1:0] ek;
          e  = exp_q.pop_front();
          ek = e.k;
          if (ctrl.take_expected_mutation()) ek[17] = ~ek[17];
          ctrl.check(!$isunknown({k_s0, k_s1}) && ((k_s0 ^ k_s1) == ek) && (cyc - e.cyc == 2),
                     $sformatf("output %0d: k=%h exp %h latency %0d", n_out, k_s0 ^ k_s1, ek, cyc - e.cyc));
          n_bits_s0_eq += $countones(~(k_s0 ^ e.k));
        end
      end
    end
  end

  // ---------------- per-cycle trace for the model cross-check ----------------
  int dump_fd = 0;
  int dump_cycles = 3000;

  always @(posedge clk) begin
    if (dump_fd != 0 && rst_b && cyc < dump_cycles) begin
      $fdisplay(dump_fd,
                "D %0d valid=%0h sel_s0=%0h sel_s1=%0h kp_s0=%0h kp_s1=%0h kr_s0=%0h kr_s1=%0h z=%0h t_a0b0_q=%0h t_a1b1_q=%0h t0_q=%0h t1_q=%0h kr_s0_q=%0h kr_s1_q=%0h k_s0_q=%0h k_s1_q=%0h",
                cyc, valid, sel_s0, sel_s1, kp_s0, kp_s1, kr_s0, kr_s1, z,
                dut.u_dom.gen_inner_domain_regs.t_a0b0_q, dut.u_dom.gen_inner_domain_regs.t_a1b1_q,
                dut.u_dom.t0_q, dut.u_dom.t1_q, dut.kr_s0_q, dut.kr_s1_q, dut.k_s0_q, dut.k_s1_q);
    end
    if (rst_b) cyc++;
  end

  function automatic logic [DW-1:0] rnd64();
    return {$urandom(), $urandom()};
  endfunction

  task automatic junk_keys();
    kp_s0 = rnd64();
    kp_s1 = rnd64();
    kr_s0 = rnd64();
    kr_s1 = rnd64();
  endtask

  always @(negedge clk) z <= rnd64();

  // ---------------- stimulus ----------------
  initial begin
    string dump_file;
    int    n_beat;
    bit    x_done, m_done;

    ctrl = new("tb_abr_mlkem_masked_key_select");
    if (ctrl.want_assert_off()) $assertoff(0, tb_abr_mlkem_masked_key_select);
    if ($value$plusargs("DUMP=%s", dump_file)) begin
      dump_fd = $fopen(dump_file, "w");
      if (dump_fd == 0) $fatal(1, "cannot open %s", dump_file);
      void'($value$plusargs("DUMP_CYCLES=%d", dump_cycles));
      $fdisplay(dump_fd, "H tb=key_select dw=%0d", DW);
    end

    valid  = 1'b0;
    sel_s0 = 1'b0;
    sel_s1 = 1'b0;
    junk_keys();
    n_beat = 0;
    x_done = 0;
    m_done = 0;

    repeat (5) @(negedge clk);
    rst_b = 1'b1;

    for (int key = 0; key < NKEY; key++) begin
      bit sel;
      sel    = $urandom_range(0, 1);
      sel_s1 = $urandom_range(0, 1);
      sel_s0 = sel ^ sel_s1;
      for (int b = 0; b < BEATS; b++) begin
        logic [DW-1:0] kp, kr;
        exp_t e;
        while ($urandom_range(0, 99) < 20) begin
          valid = 1'b0;
          junk_keys();
          @(negedge clk);
        end
        kp    = rnd64();
        kr    = rnd64();
        kp_s1 = rnd64();
        kp_s0 = kp ^ kp_s1;
        kr_s1 = rnd64();
        kr_s0 = kr ^ kr_s1;
        valid = 1'b1;
        e.k   = sel ? kp : kr;
        e.cyc = cyc;
        exp_q.push_back(e);
        n_beat++;
        if (ctrl.inject_x && !x_done && n_beat == 300) begin
          x_done = 1;
          kr_s0[9] = 1'bx;
          $display("[%s] control: driving X on kr_s0_i[9] for beat %0d", ctrl.name, n_beat);
        end
        if (ctrl.mutate_actual && !m_done && n_beat == 200) begin
          m_done = 1;
          fork
            begin
              @(negedge clk);
              mut_snap = dut.kr_s0_q ^ (DW'(1) << 5);
              $display("[%s] control: flipping kr_s0_q[5] for one cycle at beat 200", ctrl.name);
              force dut.kr_s0_q = mut_snap;
              @(negedge clk);
              release dut.kr_s0_q;
            end
          join_none
        end
        @(negedge clk);
      end
      valid = 1'b0;
      junk_keys();
      repeat ($urandom_range(0, 3)) begin
        @(negedge clk);
        junk_keys();
      end
    end

    valid = 1'b0;
    repeat (6) @(negedge clk);
    ctrl.check(exp_q.size() == 0, $sformatf("missing outputs: %0d", exp_q.size()));
    ctrl.check(n_out == n_beat, $sformatf("output count %0d, expected %0d", n_out, n_beat));
    // Masking present: each bit of share 0 agrees with K about half the time.
    ctrl.check(n_bits_s0_eq * 100 > n_out * DW * 49 && n_bits_s0_eq * 100 < n_out * DW * 51,
               $sformatf("share 0 bit equals K bit in %0d of %0d", n_bits_s0_eq, n_out * DW));
    $display("[%s] beats=%0d share0 bit==K bit: %0d of %0d", ctrl.name, n_out, n_bits_s0_eq, n_out * DW);

    @(negedge clk);
    zeroize = 1'b1;
    @(negedge clk);
    zeroize = 1'b0;
    ctrl.check(dut.kr_s0_q == '0 && dut.kr_s1_q == '0 && dut.k_s0_q == '0 && dut.k_s1_q == '0 &&
               dut.u_dom.t0_q == '0 && dut.u_dom.t1_q == '0 &&
               dut.u_dom.gen_inner_domain_regs.t_a0b0_q == '0 &&
               dut.u_dom.gen_inner_domain_regs.t_a1b1_q == '0 && valid_o == 1'b0,
               "zeroize did not clear the share registers");

    if (dump_fd != 0) $fclose(dump_fd);
    ctrl.finish_test(n_beat);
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
