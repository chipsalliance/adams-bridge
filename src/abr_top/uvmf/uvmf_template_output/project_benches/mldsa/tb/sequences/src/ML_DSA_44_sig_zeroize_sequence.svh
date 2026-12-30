//----------------------------------------------------------------------
// Created with uvmf_gen version 2022.3
//----------------------------------------------------------------------
// pragma uvmf custom header begin
// pragma uvmf custom header end
//----------------------------------------------------------------------
//
// DESCRIPTION: Directed zeroize during an ML-DSA-44 signature z access.
// ML-DSA-44 packs z with 18 bit coefficients, so each MLDSA_SIGNATURE z-region
// dword is a two phase SRAM access that acks SRAM_LATENCY + 1 cycles after the
// request for a read and one cycle after it for a write. The register block
// holds every other register access until that ack, so a lost ack would hang
// the core until reset.
//
// For every delay d in 0 .. SRAM_LATENCY + 2 and for a dword in the even SRAM
// row, one straddling both rows and one in the odd row, hdl_top zeroizes the
// DUT through debugUnlock_or_scan_mode_switch d cycles after the request, and
// the sequence checks that
//  - the access completes (a timeout is fatal),
//  - a read that the zeroize overlapped (d <= SRAM_LATENCY) returns zero and a
//    read that completed first returns the value written before it,
//  - once the zeroize has finished the dword reads zero, whether the write was
//    dropped or completed before the zeroize swept the memory.
// The aperture takes writes only while READY and returns reads only while
// VALID, and after a command READY stays low until the next zeroize. So each
// iteration writes a reference dword in another window, with no zeroize,
// before the keygen that sets VALID. That dword must read back intact, which
// keeps the zero checks from passing on an all zero memory, and the read with
// a zeroize then targets it.
//
//----------------------------------------------------------------------

class ML_DSA_44_sig_zeroize_sequence extends mldsa_bench_sequence_base;

  `uvm_object_utils(ML_DSA_44_sig_zeroize_sequence);

  localparam bit [31:0] MLDSA_CTRL_KEYGEN = 32'h0000_0001;
  localparam bit [31:0] PS_44             = 32'h0000_0080;  // MLDSA_CTRL.PARAM_SET = 2'b01
  localparam int        CTILDE_DWORDS     = 8;              // z follows c~ in the aperture
  localparam int        Z_DWORDS          = 576;            // 4 * 256 * 18 / 32
  localparam time       ACCESS_TIMEOUT    = 10us;

  uvm_event ev_sig_abort_arm;
  uvm_event ev_sig_abort_done;
  int       sram_latency;
  int       n_reads;
  int       n_writes;

  function new(string name = "");
    super.new(name);
  endfunction

  virtual task wait_status(int bit_idx, string what);
    bit done = 0;
    while (!done) begin
      reg_model.MLDSA_STATUS.read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) `uvm_error("REG_READ", "Failed to read MLDSA_STATUS");
      if (data[3]) `uvm_fatal("MLDSA_ERROR", $sformatf("MLDSA_STATUS.ERROR asserted during %s", what))
      done = data[bit_idx];
    end
  endtask

  virtual task write_ctrl(bit [31:0] v, string what);
    reg_model.MLDSA_CTRL.write(status, v, UVM_FRONTDOOR, reg_model.default_map, this);
    if (status != UVM_IS_OK) `uvm_error("REG_WRITE", $sformatf("Failed to write MLDSA_CTRL (%s)", what));
  endtask

  // ML-DSA-44 keygen, which sets VALID so the signature aperture is readable.
  virtual task keygen_44();
    wait_status(0, "keygen setup");
    write_ctrl(MLDSA_CTRL_KEYGEN | PS_44, "keygen");
    wait_status(1, "keygen");
  endtask

  // One MLDSA_SIGNATURE access that must complete within ACCESS_TIMEOUT.
  virtual task sig_access(bit is_wr, int idx, inout bit [31:0] v, input string what);
    bit done = 0;
    fork begin
      fork
        begin
          if (is_wr) reg_model.MLDSA_SIGNATURE.m_mem.write(status, idx, v, UVM_FRONTDOOR, reg_model.default_map, this);
          else       reg_model.MLDSA_SIGNATURE.m_mem.read(status, idx, v, UVM_FRONTDOOR, reg_model.default_map, this);
          done = 1;
        end
        #(ACCESS_TIMEOUT);
      join_any
      disable fork;
    end join
    if (!done) `uvm_fatal("SIG_ACK_HANG", $sformatf(
      "MLDSA_SIGNATURE[%0d] %s did not complete within %0t", idx, what, ACCESS_TIMEOUT))
    if (status != UVM_IS_OK) `uvm_error("SIG_ACCESS", $sformatf("MLDSA_SIGNATURE[%0d] %s failed", idx, what));
  endtask

  virtual task arm(int d);
    uvm_config_db#(int)::set(null, "abr_sig_abort", "delay", d);
    ev_sig_abort_done.reset();
    ev_sig_abort_arm.trigger();
  endtask

  // Waits for the armed zeroize, then for its memory sweep to finish.
  virtual task wait_abort(string what);
    bit z18;
    fork begin
      fork
        ev_sig_abort_done.wait_on();
        #(ACCESS_TIMEOUT);
      join_any
      disable fork;
    end join
    if (!ev_sig_abort_done.is_on()) `uvm_fatal("SIG_ABORT", $sformatf("no zeroize was driven for the %s", what))
    if (!uvm_config_db#(bit)::get(null, "abr_sig_abort", "z18", z18) || !z18)
      `uvm_fatal("SIG_ABORT", $sformatf("the %s did not take the ML-DSA-44 z path", what))
    // READY drops the cycle after the zeroize and stays low for the sweep.
    #20ns;
    wait_status(0, "zeroize");
  endtask

  virtual task body();
    int        e_list[3] = '{2, 4, 7};  // even row, both rows, odd row
    int        q, q_ref, idx, idx_ref;
    bit [31:0] pat, pat_ref, v, exp;

    reg_model.reset();
    #400;

    if (reg_model.default_map == null) begin
      `uvm_fatal("MAP_ERROR", "mldsa_uvm_rm.default_map is not initialized");
    end
    if (!uvm_config_db#(int)::get(null, get_full_name(), "abr_sram_latency", sram_latency)) begin
      `uvm_fatal("CFG", "uvm_config_db#(int)::get cannot find abr_sram_latency (set by hdl_top)");
    end
    ev_sig_abort_arm  = uvm_event_pool::get_global("ev_sig_abort_arm");
    ev_sig_abort_done = uvm_event_pool::get_global("ev_sig_abort_done");

    for (int d = 0; d <= sram_latency + 2; d++) begin
      foreach (e_list[n]) begin
        // Two windows, so the reference dword shares no SRAM row with idx.
        q     = $urandom_range(Z_DWORDS / 9 - 1);
        q_ref = (q + 1 + $urandom_range(Z_DWORDS / 9 - 2)) % (Z_DWORDS / 9);
        idx     = CTILDE_DWORDS + 9 * q     + e_list[n];
        idx_ref = CTILDE_DWORDS + 9 * q_ref + e_list[n];
        pat     = $urandom | 32'h1;
        pat_ref = ~pat;

        // Write with a zeroize d cycles after the request. The aperture is
        // selected by a PARAM_SET-only write, since zeroize returns it to 87.
        wait_status(0, "write setup");
        write_ctrl(PS_44, "select ML-DSA-44");
        arm(d);
        v = pat;
        sig_access(1, idx, v, $sformatf("write, zeroize at +%0d", d));
        wait_abort($sformatf("write at +%0d", d));

        // Reference write with no zeroize, while READY.
        write_ctrl(PS_44, "select ML-DSA-44");
        v = pat_ref;
        sig_access(1, idx_ref, v, "reference write");
        keygen_44();
        sig_access(0, idx_ref, v, "reference read back");
        if (v !== pat_ref) `uvm_error("SIG_ROUNDTRIP", $sformatf(
          "MLDSA_SIGNATURE[%0d] reads 0x%08h, wrote 0x%08h", idx_ref, v, pat_ref))
        sig_access(0, idx, v, "read after the zeroized write");
        if (v !== 32'h0) `uvm_error("SIG_ZEROIZE_RESIDUE", $sformatf(
          "MLDSA_SIGNATURE[%0d] reads 0x%08h after a write zeroized at +%0d", idx, v, d))
        n_writes++;

        // Read with a zeroize d cycles after the request.
        arm(d);
        sig_access(0, idx_ref, v, $sformatf("read, zeroize at +%0d", d));
        wait_abort($sformatf("read at +%0d", d));
        exp = (d <= sram_latency) ? 32'h0 : pat_ref;
        if (v !== exp) `uvm_error("SIG_ZEROIZE_DATA", $sformatf(
          "MLDSA_SIGNATURE[%0d] read with a zeroize at +%0d returned 0x%08h, expected 0x%08h",
          idx_ref, d, v, exp))
        n_reads++;
      end
    end

    if (n_reads != (sram_latency + 3) * 3 || n_writes != n_reads) begin
      `uvm_error("SIG_ZEROIZE_COUNT", $sformatf("ran %0d reads and %0d writes, expected %0d each",
        n_reads, n_writes, (sram_latency + 3) * 3))
    end
    `uvm_info("SIG_ZEROIZE", $sformatf("SRAM_LATENCY %0d: %0d zeroized reads and %0d zeroized writes checked",
      sram_latency, n_reads, n_writes), UVM_LOW)
  endtask

endclass

// pragma uvmf custom external begin
// pragma uvmf custom external end
