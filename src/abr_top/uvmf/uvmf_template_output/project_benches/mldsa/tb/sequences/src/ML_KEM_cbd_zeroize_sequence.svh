//----------------------------------------------------------------------
// DESCRIPTION: Directed zeroize-during-CBD sequence. Each ML-KEM operation
// is zeroized while one of its CBD sampling ops is live, then run again to
// completion. The aborted operation must return all-zero outputs, and the
// repeated operation must match the Python reference model, so no state from
// the aborted operation carries over. The zeroizes alternate between
//  - a register write, a random number of cycles after a random CBD op among
//    the first eight becomes live, and
//  - the debugUnlock_or_scan_mode_switch input, in a cycle in which a CBD op
//    (a random one among the first eight) has a valid Keccak state. For a
//    masked op, this is a zeroize while share 1 of the Keccak state is at the
//    recombination gate.
// hdl_top triggers ev_cbd_live when a CBD op becomes live and
// ev_cbd_live_abort when a zeroize arrives while it is live, and drives the
// input while ev_cbd_abort_arm is on.
// When ML-KEM digests are shared (MASKING_EN = 1 and SHA3_MASKING_EN = 1,
// published by hdl_top as mlkem_kr_shared_en), encaps, decaps and
// keygen-decaps are then each zeroized through the input while a shared digest
// (G -> K', r, or the decaps J) is valid, so share 1 of the digest is in the
// Keccak state. This uses ev_kr_live, ev_kr_live_abort and ev_kr_abort_arm in
// the same way.
//----------------------------------------------------------------------

class ML_KEM_cbd_zeroize_sequence extends ML_KEM_randomized_all_sequence;

  rand int unsigned cbd_skip;
  rand int unsigned zeroize_delay;
  constraint cbd_skip_c { cbd_skip < 8; }  // every ML-KEM operation has >= 8 CBD ops
  // Clock cycles after the op becomes live. A CBD op writes 64 coefficient
  // words after its first valid Keccak state, so the zeroize still lands
  // inside the op.
  constraint zeroize_delay_c { zeroize_delay <= 40; }

  uvm_event    ev_cbd_live;
  uvm_event    ev_cbd_live_abort;
  uvm_event    ev_cbd_abort_arm;
  int unsigned n_otf;
  int unsigned n_aborts;
  int unsigned n_input_aborts;

  uvm_event    ev_kr_live;
  uvm_event    ev_kr_live_abort;
  uvm_event    ev_kr_abort_arm;
  bit          kr_shared;   // mlkem_kr_shared_en from hdl_top
  int unsigned kr_windows;  // shared digests in the current op; 0 targets a CBD op
  int unsigned kr_skip;
  int unsigned n_kr_otf;
  int unsigned n_kr_aborts;

  `uvm_object_utils(ML_KEM_cbd_zeroize_sequence);

  function new(string name = "");
    super.new(name);
    ev_cbd_live       = uvm_event_pool::get_global("ev_cbd_live");
    ev_cbd_live_abort = uvm_event_pool::get_global("ev_cbd_live_abort");
    ev_cbd_abort_arm  = uvm_event_pool::get_global("ev_cbd_abort_arm");
    ev_kr_live        = uvm_event_pool::get_global("ev_kr_live");
    ev_kr_live_abort  = uvm_event_pool::get_global("ev_kr_live_abort");
    ev_kr_abort_arm   = uvm_event_pool::get_global("ev_kr_abort_arm");
  endfunction

  // Zeroize through the input while shared digest kr_skip - 1 or kr_skip
  // (0-based) of the op is valid.
  virtual task kr_reset_mid_op();
    n_kr_otf++;
    if (!this.randomize(kr_skip) with { kr_skip < kr_windows; }) begin
      `uvm_error("RANDOMIZE_FAIL", "Failed to randomize kr_skip");
    end
    ev_kr_live_abort.reset();
    // The timeout also covers the wait for the earlier digests, so missing
    // digests end in KR_ABORT_MISSED instead of a hang.
    fork begin
      fork
        begin
          repeat (kr_skip) ev_kr_live.wait_trigger();
          `uvm_info("ZEROIZE", $sformatf("Arming a zeroize through debugUnlock_or_scan_mode_switch after %0d shared digests",
                                         kr_skip), UVM_LOW);
          ev_kr_abort_arm.trigger();
          ev_kr_live_abort.wait_on();
        end
        #5ms;
      join_any
      disable fork;
    end join
    ev_kr_abort_arm.reset();
    if (!ev_kr_live_abort.is_on()) begin
      `uvm_error("KR_ABORT_MISSED", "Input zeroize did not arrive while a shared digest was valid");
      // The op then runs to completion, and READY stays low until a zeroize.
      zeroize();
    end else begin
      n_kr_aborts++;
    end
    wait_for_done(0, "ready");
  endtask

  // Zeroize inside a CBD op instead of after a random delay.
  virtual task maybe_reset_mid_op(bit on_the_fly_zeroize);
    bit by_input;
    if (!on_the_fly_zeroize) return;
    if (kr_windows != 0) begin
      kr_reset_mid_op();
      return;
    end
    n_otf++;
    by_input = (n_otf % 2 == 0);
    if (!this.randomize(cbd_skip, zeroize_delay)) begin
      `uvm_error("RANDOMIZE_FAIL", "Failed to randomize cbd_skip and zeroize_delay");
    end
    ev_cbd_live_abort.reset();
    if (by_input) begin
      // Armed once cbd_skip ops have become live, so the zeroize lands on a
      // valid Keccak state of op cbd_skip - 1 or op cbd_skip (0-based).
      repeat (cbd_skip) ev_cbd_live.wait_trigger();
      `uvm_info("ZEROIZE", $sformatf("Arming a zeroize through debugUnlock_or_scan_mode_switch after %0d live CBD ops",
                                     cbd_skip), UVM_LOW);
      ev_cbd_abort_arm.trigger();
      fork begin
        fork
          ev_cbd_live_abort.wait_on();
          #1ms;
        join_any
        disable fork;
      end join
      ev_cbd_abort_arm.reset();
    end else begin
      repeat (cbd_skip + 1) ev_cbd_live.wait_trigger();
      #(zeroize_delay * 10ns);  // hdl_top clock period is 10 ns
      `uvm_info("ZEROIZE", $sformatf("Triggering zeroize in CBD op %0d, %0d cycles after it became live",
                                     cbd_skip, zeroize_delay), UVM_LOW);
      zeroize();
    end
    wait_for_done(0, "ready");
    if (!ev_cbd_live_abort.is_on()) begin
      `uvm_error("CBD_ABORT_MISSED", $sformatf("%s zeroize did not arrive while a CBD op was live",
                                               by_input ? "Input" : "Register"));
    end else begin
      n_aborts++;
      if (by_input) n_input_aborts++;
    end
  endtask

  virtual task body();
    reg_model.reset();
    #400;

    if (reg_model.default_map == null) begin
      `uvm_fatal("MAP_ERROR", "mldsa_uvm_rm.default_map map is not initialized");
    end
    if (!uvm_config_db#(bit)::get(null, get_full_name(), "mlkem_kr_shared_en", kr_shared)) begin
      `uvm_fatal("CFG", "uvm_config_db#(bit)::get cannot find mlkem_kr_shared_en (set by hdl_top)");
    end

    for (int i = 0; i < 2; i++) begin
      `uvm_info("CBD_ZEROIZE_OP", $sformatf("iteration %0d: keygen", i), UVM_LOW);
      keygen(1'b1);
      keygen(1'b0);
      `uvm_info("CBD_ZEROIZE_OP", $sformatf("iteration %0d: encap", i), UVM_LOW);
      encap(1'b1);
      encap(1'b0);
      `uvm_info("CBD_ZEROIZE_OP", $sformatf("iteration %0d: decap", i), UVM_LOW);
      decap(1'b0, 1'b1);
      decap(1'b0, 1'b0);
      `uvm_info("CBD_ZEROIZE_OP", $sformatf("iteration %0d: keygen_decap", i), UVM_LOW);
      keygen_decap(1'b0, 1'b1);
      keygen_decap(1'b0, 1'b0);
    end

    if (n_otf == 0 || n_aborts != n_otf || n_input_aborts == 0) begin
      `uvm_error("CBD_ABORT_COUNT", $sformatf("%0d of %0d zeroizes (%0d through the input) arrived during a live CBD op",
                                              n_aborts, n_otf, n_input_aborts));
    end
    `uvm_info("CBD zeroize", $sformatf("ML-KEM zeroize-during-CBD validation completed (%0d aborts, %0d through the input)",
                                       n_aborts, n_input_aborts), UVM_LOW);

    if (!kr_shared) begin
      `uvm_info("KR zeroize", "Skipped: ML-KEM digests are not shared (MASKING_EN = 0 or SHA3_MASKING_EN = 0)",
                UVM_LOW);
      return;
    end
    // Encaps has one shared digest (G), decaps two (G, then J).
    `uvm_info("KR_ZEROIZE_OP", "encap", UVM_LOW);
    kr_windows = 1;
    encap(1'b1);
    encap(1'b0);
    `uvm_info("KR_ZEROIZE_OP", "decap", UVM_LOW);
    kr_windows = 2;
    decap(1'b0, 1'b1);
    decap(1'b0, 1'b0);
    `uvm_info("KR_ZEROIZE_OP", "keygen_decap", UVM_LOW);
    keygen_decap(1'b0, 1'b1);
    keygen_decap(1'b0, 1'b0);
    kr_windows = 0;

    if (n_kr_otf != 3 || n_kr_aborts != n_kr_otf) begin
      `uvm_error("KR_ABORT_COUNT", $sformatf("%0d of %0d zeroizes arrived while a shared digest was valid",
                                             n_kr_aborts, n_kr_otf));
    end
    `uvm_info("KR zeroize", $sformatf("ML-KEM zeroize-during-shared-digest validation completed (%0d aborts)",
                                      n_kr_aborts), UVM_LOW);
  endtask

endclass
