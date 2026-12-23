//----------------------------------------------------------------------
// DESCRIPTION: Directed zeroize-during-CBD sequence. Each ML-KEM operation
// is zeroized while one of its CBD sampling ops is live (a random CBD op
// among the first eight, a random number of cycles after its first valid
// Keccak state), then run again to completion. The aborted operation must
// return all-zero outputs, and the repeated operation must match the Python
// reference model, so no state from the aborted operation carries over.
// hdl_top triggers ev_cbd_live when a CBD op becomes live, and
// ev_cbd_live_abort when a zeroize arrives while it is live.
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
  int unsigned n_otf;
  int unsigned n_aborts;

  `uvm_object_utils(ML_KEM_cbd_zeroize_sequence);

  function new(string name = "");
    super.new(name);
    ev_cbd_live       = uvm_event_pool::get_global("ev_cbd_live");
    ev_cbd_live_abort = uvm_event_pool::get_global("ev_cbd_live_abort");
  endfunction

  // Zeroize inside a CBD op instead of after a random delay.
  virtual task maybe_reset_mid_op(bit on_the_fly_zeroize);
    if (!on_the_fly_zeroize) return;
    n_otf++;
    if (!this.randomize(cbd_skip, zeroize_delay)) begin
      `uvm_error("RANDOMIZE_FAIL", "Failed to randomize cbd_skip and zeroize_delay");
    end
    ev_cbd_live_abort.reset();
    repeat (cbd_skip + 1) ev_cbd_live.wait_trigger();
    #(zeroize_delay * 10ns);  // hdl_top clock period is 10 ns
    `uvm_info("ZEROIZE", $sformatf("Triggering zeroize in CBD op %0d, %0d cycles after it became live",
                                   cbd_skip, zeroize_delay), UVM_LOW);
    zeroize();
    wait_for_done(0, "ready");
    if (!ev_cbd_live_abort.is_on()) begin
      `uvm_error("CBD_ABORT_MISSED", $sformatf("zeroize did not arrive while CBD op %0d was live", cbd_skip));
    end else begin
      n_aborts++;
    end
  endtask

  virtual task body();
    reg_model.reset();
    #400;

    if (reg_model.default_map == null) begin
      `uvm_fatal("MAP_ERROR", "mldsa_uvm_rm.default_map map is not initialized");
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

    if (n_otf == 0 || n_aborts != n_otf) begin
      `uvm_error("CBD_ABORT_COUNT", $sformatf("%0d of %0d zeroizes arrived during a live CBD op", n_aborts, n_otf));
    end
    `uvm_info("CBD zeroize", $sformatf("ML-KEM zeroize-during-CBD validation completed (%0d aborts)", n_aborts), UVM_LOW);
  endtask

endclass
