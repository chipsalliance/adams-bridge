//----------------------------------------------------------------------
// Created with uvmf_gen version 2022.3
//----------------------------------------------------------------------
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

//----------------------------------------------------------------------
// Created with uvmf_gen version 2022.3
//----------------------------------------------------------------------
// pragma uvmf custom header begin
// pragma uvmf custom header end
//----------------------------------------------------------------------
//----------------------------------------------------------------------                     
//               
// Description: This top level module instantiates all synthesizable
//    static content.  This and tb_top.sv are the two top level modules
//    of the simulation.  
//
//    This module instantiates the following:
//        DUT: The Design Under Test
//        Interfaces:  Signal bundles that contain signals connected to DUT
//        Driver BFM's: BFM's that actively drive interface signals
//        Monitor BFM's: BFM's that passively monitor interface signals
//
//----------------------------------------------------------------------

//----------------------------------------------------------------------
//

module hdl_top;

import mldsa_parameters_pkg::*;
import qvip_ahb_lite_slave_params_pkg::*;
import uvmf_base_pkg_hdl::*;
import uvm_pkg::*;
`ifdef CALIPTRA
import kv_defines_pkg::*; 
`endif

  // pragma attribute hdl_top partition_module_xrtl                                            
  hdl_qvip_ahb_lite_slave 
      #(
        .AHB_LITE_SLAVE_0_ACTIVE(1),
        .UNIQUE_ID("uvm_test_top.environment.qvip_ahb_lite_slave_subenv."),
        .EXT_CLK_RESET(1)
       ) uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl();

// pragma uvmf custom clock_generator begin
  bit clk;
  // Instantiate a clk driver 
  // tbx clkgen
  initial begin
    clk = 0;
    #0ns;
    forever begin
      clk = ~clk;
      #5ns;
    end
  end
// pragma uvmf custom clock_generator end

// pragma uvmf custom reset_generator begin
  bit rst;
  uvm_event ev;
  initial begin
    ev = uvm_event_pool::get_global("ev_rst");
    rst = 0; 
    #200ns;
    rst =  1;
    while(1) begin // On the fly reset
      `uvm_info("HDL_TOP_TB",$sformatf(" waiting for the reset event trigger"),UVM_LOW)
      // waiting for event trigger
      ev.wait_trigger;
      `uvm_info("HDL_TOP",$sformatf(" the reset event got triggered"),UVM_LOW)
      rst = 0; 
      #200ns;
      rst =  1;
    end
  end

`ifdef CALIPTRA
  var kv_rd_resp_t kv_rd_resp;
  initial begin
      kv_rd_resp    = '{default:0};
  end
`endif

  // pragma uvmf custom dut_instantiation begin
  // AHB Clock/reset
  assign uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.default_clk_gen_CLK     = clk;
  assign uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.default_reset_gen_RESET = rst;

  abr_mem_if abr_memory_export();

`ifdef ABR_MASKING_DISABLED
  localparam MASKING_EN = 0;
`else
  localparam MASKING_EN = 1;
`endif

  // SRAM Latency
`ifdef ABR_SRAM_2CLK_LATENCY
  localparam SRAM_LATENCY = 2;
`else
  localparam SRAM_LATENCY = 1;
`endif  

  // SRAM module
  abr_mem_top #(
    .SRAM_LATENCY(SRAM_LATENCY),
    .MASKING_EN(MASKING_EN)
  )
  abr_mem_top_inst
  (
    .clk_i(clk),
    .abr_memory_export
  );

  // Zero unless ML_KEM_cbd_zeroize_sequence or ML_DSA_44_sig_zeroize_sequence
  // arms one of the abort drivers below.
  logic cbd_abort_sw = 1'b0;
  logic sig_abort_sw = 1'b0;

  // DUT
  abr_top #(
    .MASKING_EN(MASKING_EN),
    .SRAM_LATENCY(SRAM_LATENCY),
    .AHB_ADDR_WIDTH(18),
    .AHB_DATA_WIDTH(ahb_lite_slave_0_params::AHB_WDATA_WIDTH),
    .CLIENT_DATA_WIDTH(32)
    )
    dut
    (
      .clk               (clk),
      .rst_b             (rst),

      .haddr_i    (uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HADDR[17:0]),
      .hwdata_i   (uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HWDATA     ),
      .hsel_i     (uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HSEL       ),
      .hwrite_i   (uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HWRITE     ),
      .hready_i   (uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HREADYOUT  ),
      .htrans_i   (uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HTRANS     ),
      .hsize_i    (uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HSIZE      ),
      .hresp_o    (uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HRESP      ),
      .hreadyout_o(uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HREADY     ),
      .hrdata_o   (uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HRDATA     ),
      .abr_memory_export,
`ifdef CALIPTRA
      .kv_read(),
      .kv_rd_resp(kv_rd_resp),
`endif
      .debugUnlock_or_scan_mode_switch(cbd_abort_sw | sig_abort_sw),
      .busy_o(),
      .error_intr(),
      .notif_intr()
    );

    assign uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HBURST    = 3'b0;
    assign uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HPROT     = 7'b0;
    assign uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HMASTLOCK = 1'b0;
    assign uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HNONSEC   = 1'b0;
    assign uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HAUSER    = 64'b0;
    assign uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HWUSER    = 64'b0;
    assign uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HRUSER    = 64'b0;
    assign uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_mult_HSEL = 16'b0;
    assign uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HEXCL     = 1'b0;
    assign uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HMASTER   = 16'b0;
    assign uvm_test_top_environment_qvip_ahb_lite_slave_subenv_qvip_hdl.ahb_lite_slave_0_HEXOKAY   = 1'b0;



    abr_top_cov_bind i_abr_top_cov_bind();

  // pragma uvmf custom perf_monitor begin
  // Observation only. One line per operation, from the rising to the falling
  // edge of dut.busy_o:  PERF,<op>,cycles=<N>
  // The label is captured while busy_o is low and a command is pending.
  longint unsigned perf_cycle_cnt = 0;
  longint unsigned perf_op_start  = 0;
  logic            perf_busy_prev = 1'b0;
  string           perf_op_label  = "UNKNOWN";

  always @(posedge clk) begin : abr_perf_monitor
    automatic logic cur_busy = dut.busy_o;
    if (~cur_busy) begin
      if (|dut.abr_ctrl_inst.mlkem_cmd_reg) begin
        case (dut.abr_ctrl_inst.mlkem_cmd_reg)
          abr_params_pkg::MLKEM_KEYGEN:     perf_op_label = "MLKEM_KEYGEN";
          abr_params_pkg::MLKEM_ENCAPS:     perf_op_label = "MLKEM_ENCAPS";
          abr_params_pkg::MLKEM_DECAPS:     perf_op_label = "MLKEM_DECAPS";
          abr_params_pkg::MLKEM_KEYGEN_DEC: perf_op_label = "MLKEM_KEYGEN_DEC";
          default:                          perf_op_label = "UNKNOWN_KEM";
        endcase
      end else if (|dut.abr_ctrl_inst.mldsa_cmd_reg) begin
        perf_op_label = $sformatf("MLDSA_%0d", dut.abr_ctrl_inst.mldsa_cmd_reg);
      end
    end
    if (~perf_busy_prev & cur_busy) perf_op_start = perf_cycle_cnt;
    if (perf_busy_prev & ~cur_busy)
      $display("PERF,%s,cycles=%0d", perf_op_label, perf_cycle_cnt - perf_op_start);
    perf_busy_prev = cur_busy;
    // Counted in this process so start and end read it consistently.
    perf_cycle_cnt++;
  end
  // pragma uvmf custom perf_monitor end

  // pragma uvmf custom cbd_abort_monitor begin
  // For ML_KEM_cbd_zeroize_sequence. A CBD sampling op is live from its first
  // valid Keccak state until it completes; the Keccak state stays loaded
  // between squeezes, while the state-valid flag is low. ev_cbd_live fires
  // once per op when it becomes live, and ev_cbd_live_abort fires when a
  // zeroize arrives while it is live.
  // While ev_cbd_abort_arm is on, the driver zeroizes the DUT through
  // debugUnlock_or_scan_mode_switch in the next cycle in which a CBD op has a
  // valid Keccak state (for a masked op, sha3_state_dv && cbd_masked_q). A
  // register write cannot be timed to hit that cycle.
  // The sampler mode is compared as an integer because hdl_top is compiled
  // with its own copy of abr_sampler_pkg, whose enum type differs from the DUT's.
  uvm_event ev_cbd_live;
  uvm_event ev_cbd_live_abort;
  uvm_event ev_cbd_abort_arm;
  logic     cbd_live_q = 1'b0;  // current CBD op has had a valid Keccak state
  logic     cbd_end_q  = 1'b0;  // current CBD op has completed or been zeroized

  initial begin
    ev_cbd_live       = uvm_event_pool::get_global("ev_cbd_live");
    ev_cbd_live_abort = uvm_event_pool::get_global("ev_cbd_live_abort");
    ev_cbd_abort_arm  = uvm_event_pool::get_global("ev_cbd_abort_arm");
  end

  always @(posedge clk) begin : abr_cbd_abort_monitor
    automatic logic cbd_op = rst &&
        (int'(dut.sampler_top_inst.sampler_mode_i) == int'(abr_sampler_pkg::ABR_CBD_SAMPLER)) &&
        !dut.sampler_top_inst.sampler_start_i;
    automatic logic cbd_live = cbd_op && !cbd_end_q &&
        (cbd_live_q || dut.sampler_top_inst.sha3_state_dv);
    if (cbd_live && !cbd_live_q) ev_cbd_live.trigger();
    if (cbd_live && dut.sampler_top_inst.zeroize) ev_cbd_live_abort.trigger();
    cbd_live_q = cbd_live && !dut.sampler_top_inst.zeroize;
    cbd_end_q  = cbd_op && (cbd_end_q || dut.sampler_top_inst.sampler_done ||
                            dut.sampler_top_inst.zeroize);
  end

  // The same for a shared digest (masked ML-KEM G -> K', r, and the decaps J),
  // whose share 1 leaves the sampler separately: it is live while
  // state_shared_i is set and the Keccak state is valid. ev_kr_live fires when
  // one becomes live, ev_kr_live_abort when a zeroize arrives while one is live,
  // and while ev_kr_abort_arm is on the driver below zeroizes the DUT in the
  // next such cycle.
  uvm_event ev_kr_live;
  uvm_event ev_kr_live_abort;
  uvm_event ev_kr_abort_arm;
  logic     kr_live_q = 1'b0;

  initial begin
    ev_kr_live       = uvm_event_pool::get_global("ev_kr_live");
    ev_kr_live_abort = uvm_event_pool::get_global("ev_kr_live_abort");
    ev_kr_abort_arm  = uvm_event_pool::get_global("ev_kr_abort_arm");
  end

  always @(posedge clk) begin : abr_kr_abort_monitor
    automatic logic kr_live = rst && dut.sampler_top_inst.state_shared_i &&
                              dut.sampler_top_inst.sha3_state_dv;
    if (kr_live && !kr_live_q) ev_kr_live.trigger();
    if (kr_live && dut.sampler_top_inst.zeroize) ev_kr_live_abort.trigger();
    kr_live_q = kr_live && !dut.sampler_top_inst.zeroize;
  end

  // Driven on the falling edge, so the zeroize is sampled on the next rising
  // edge together with the valid Keccak state; one cycle per arm.
  always @(negedge clk) begin : abr_cbd_abort_driver
    cbd_abort_sw = 1'b0;
    if (ev_cbd_abort_arm != null && ev_cbd_abort_arm.is_on() && rst &&
        (int'(dut.sampler_top_inst.sampler_mode_i) == int'(abr_sampler_pkg::ABR_CBD_SAMPLER)) &&
        !dut.sampler_top_inst.sampler_start_i && dut.sampler_top_inst.sha3_state_dv) begin
      cbd_abort_sw = 1'b1;
      ev_cbd_abort_arm.reset();
    end else if (ev_kr_abort_arm != null && ev_kr_abort_arm.is_on() && rst &&
                 dut.sampler_top_inst.state_shared_i && dut.sampler_top_inst.sha3_state_dv) begin
      cbd_abort_sw = 1'b1;
      ev_kr_abort_arm.reset();
    end
  end

  // Shared digests exist only with MASKING_EN = 1 and SHA3_MASKING_EN = 1;
  // ML_KEM_cbd_zeroize_sequence skips its shared-digest phase otherwise.
  initial uvm_pkg::uvm_config_db#(bit)::set(null, "*", "mlkem_kr_shared_en",
                                            bit'(dut.MASKING_EN && dut.SHA3_MASKING_EN));
  // pragma uvmf custom cbd_abort_monitor end

  // pragma uvmf custom sig_abort_driver begin
  // For ML_DSA_44_sig_zeroize_sequence. While ev_sig_abort_arm is on, the next
  // MLDSA_SIGNATURE z-region request starts a countdown of "delay" cycles
  // (uvm_config_db scope abr_sig_abort), after which the driver zeroizes the
  // DUT through debugUnlock_or_scan_mode_switch for one cycle and triggers
  // ev_sig_abort_done. A delay of d lands the zeroize d cycles after the
  // request, so the sequence can place it in every cycle of the access.
  // "z18" records whether the request took the ML-DSA-44 z repack path, so a
  // run on the wrong parameter set cannot pass vacuously. Driven on the falling
  // edge like the CBD driver, so the zeroize is sampled on the next rising edge.
  uvm_event ev_sig_abort_arm;
  uvm_event ev_sig_abort_done;
  int       sig_abort_cnt = -1;

  initial begin
    ev_sig_abort_arm  = uvm_event_pool::get_global("ev_sig_abort_arm");
    ev_sig_abort_done = uvm_event_pool::get_global("ev_sig_abort_done");
    uvm_pkg::uvm_config_db#(int)::set(null, "*", "abr_sram_latency", SRAM_LATENCY);
  end

  always @(negedge clk) begin : abr_sig_abort_driver
    sig_abort_sw = 1'b0;
    if (!rst) begin
      sig_abort_cnt = -1;
    end else if (sig_abort_cnt < 0 && ev_sig_abort_arm != null && ev_sig_abort_arm.is_on() &&
                 dut.abr_ctrl_inst.api_sig_z_dec) begin
      if (!uvm_pkg::uvm_config_db#(int)::get(null, "abr_sig_abort", "delay", sig_abort_cnt))
        `uvm_fatal("SIG_ABORT", "uvm_config_db#(int)::get cannot find abr_sig_abort.delay")
      uvm_pkg::uvm_config_db#(bit)::set(null, "abr_sig_abort", "z18", dut.abr_ctrl_inst.z18_mode);
      ev_sig_abort_arm.reset();
    end
    if (sig_abort_cnt == 0) begin
      sig_abort_sw = 1'b1;
      ev_sig_abort_done.trigger();
    end
    if (sig_abort_cnt >= 0) sig_abort_cnt--;
  end
  // pragma uvmf custom sig_abort_driver end

  initial begin
    import uvm_pkg::uvm_config_db;
  end

endmodule

