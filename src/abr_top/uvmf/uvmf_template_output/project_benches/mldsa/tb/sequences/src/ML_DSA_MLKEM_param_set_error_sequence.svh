//----------------------------------------------------------------------
// Created with uvmf_gen version 2022.3
//----------------------------------------------------------------------
// pragma uvmf custom header begin
// pragma uvmf custom header end
//----------------------------------------------------------------------
//
// DESCRIPTION: Reserved PARAM_SET encoding.
//
// MLDSA_CTRL.PARAM_SET and MLKEM_CTRL.PARAM_SET reserve the encoding 2'b11.
// The register description defines two behaviours for it, and this sequence
// checks both on each algorithm:
//
//   Reserved command - a command written together with the reserved encoding
//   sets STATUS.ERROR and does not run: VALID must never assert, and only a
//   zeroize clears the error. Every command of both algorithms is issued once.
//   ERROR has to appear within a few polls of the command. The rejection is
//   decoded from the CTRL write, while a command that was accepted would only
//   fail later in its own input checks (DECAPS, for example, hashes ek before
//   it compares the result with the hash stored in dk), so a late ERROR does
//   not count. While ERROR is held, every poll must show ERROR set with READY
//   and VALID clear, including after a plain PARAM_SET write and a command at
//   a supported set, both of which READY = 0 must block.
//   A reserved KEYGEN also follows a zeroize that stopped a running KEYGEN, on
//   each algorithm, so the rejection starts from a sequencer that last fetched
//   a row of the stopped command.
//
//   Reserved select - a reserved write with CTRL = 0 is ignored, so the set
//   selected before it keeps laying out the apertures. Each check selects a
//   non default set, writes the reserved encoding, then writes an aperture back
//   and runs the operation:
//
//     ML-DSA-44 VERIFY          the signature written after the reserved write
//     ML-KEM-512 ENCAPS         the ek written after the reserved write
//     ML-KEM-512 KEYGEN_DECAPS  the ct written after the reserved write
//
//   A category 2 set is used on purpose: if the reserved write were latched,
//   the layout would fall back to the category 5 dimensions, which the
//   writeback would only match for a category 5 set.
//
// The reserved select checks run after the reserved commands, so they also
// show that the core recovers from the error with a zeroize alone. The
// references come from the same core without the reserved write.
//
//----------------------------------------------------------------------

class ML_DSA_MLKEM_param_set_error_sequence extends ML_DSA_MLKEM_param_set_reselect_sequence;

  `uvm_object_utils(ML_DSA_MLKEM_param_set_error_sequence);

  localparam bit [31:0] DSA_SIGN       = 32'h0000_0002;
  localparam bit [31:0] DSA_PS_RSVD    = 32'h0000_0180;
  localparam bit [31:0] KEM_DECAPS     = 32'h0000_0003;
  localparam bit [31:0] KEM_PS_RSVD    = 32'h0000_0030;
  localparam bit [31:0] DSA_PS_44      = 32'h0000_0080;
  localparam bit [31:0] KEM_PS_512     = 32'h0000_0010;

  // STATUS polls within which a reserved command must report ERROR. The
  // rejection is decoded from the CTRL write and registered on the next clock,
  // so the first poll already sees it; the margin still excludes an ERROR that
  // an accepted command would raise later in its own input checks.
  int err_polls = 4;

  // STATUS polls in the window that checks ERROR holds until a zeroize.
  int hold_polls = 20;

  // STATUS polls allowed for READY to return. A zeroize walks the memories,
  // which takes far fewer polls than this.
  int max_polls = 20000;

  // When set, dsa_select/kem_select follow the selection with a reserved
  // write that has no command.
  bit rsvd_after_select;

  function new(string name = "");
    super.new(name);
  endfunction

  //--------------------------------------------------------------------
  // Helpers
  //--------------------------------------------------------------------

  // STATUS.ERROR is bit 3 of MLDSA_STATUS and bit 2 of MLKEM_STATUS.
  function automatic bit st_error(bit dsa, bit [31:0] st);
    return dsa ? st[3] : st[2];
  endfunction

  // Polls STATUS (MLDSA when dsa = 1, MLKEM otherwise) and returns it.
  virtual task read_status(bit dsa, output bit [31:0] st);
    if (dsa) reg_model.MLDSA_STATUS.read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    else     reg_model.MLKEM_STATUS.read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    if (status != UVM_IS_OK) `uvm_error("REG_READ", $sformatf("Failed to read %s_STATUS", dsa ? "MLDSA" : "MLKEM"));
    st = data;
  endtask

  virtual task write_ctrl(bit dsa, bit [31:0] val, string what);
    data = val;
    if (dsa) reg_model.MLDSA_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    else     reg_model.MLKEM_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    if (status != UVM_IS_OK) `uvm_error("REG_WRITE", $sformatf("Failed to write CTRL (%s)", what));
  endtask

  // The inherited ready helpers poll without a bound. After a reserved command
  // only the zeroize returns the core to READY, so a zeroize that failed to
  // clear ERROR would hang the test instead of failing it.
  virtual task wait_ready_bounded(bit dsa);
    bit [31:0] st;
    ready = 0;
    for (int i = 0; i < max_polls; i++) begin
      read_status(dsa, st);
      if (st[0]) begin
        ready = 1;
        return;
      end
    end
    `uvm_fatal("READY_TIMEOUT", $sformatf(
      "%s_STATUS.READY not set after %0d polls (status=%0h)", dsa ? "MLDSA" : "MLKEM", max_polls, st))
  endtask

  virtual task dsa_wait_ready();
    wait_ready_bounded(1);
  endtask

  virtual task kem_wait_ready();
    wait_ready_bounded(0);
  endtask

  // Issues cmd with the reserved encoding. ERROR must assert and VALID must
  // not; the zeroize must then clear ERROR and return the core to READY.
  virtual task rsvd_cmd(bit dsa, bit [31:0] cmd, string what);
    bit [31:0] st;
    bit        aborted;

    if (dsa) dsa_wait_ready();
    else     kem_wait_ready();

    `uvm_info("PS_ERR", $sformatf("%s with the reserved parameter set", what), UVM_LOW);

    write_ctrl(dsa, cmd | (dsa ? DSA_PS_RSVD : KEM_PS_RSVD), what);

    aborted = 0;
    for (int i = 0; i < err_polls; i++) begin
      read_status(dsa, st);
      if (st[1]) begin
        `uvm_error("RSVD_RAN", $sformatf(
          "%s: VALID asserted, the command ran with the reserved parameter set (status=%0h)", what, st))
        break;
      end
      if (st_error(dsa, st)) begin
        if (st[0]) begin
          `uvm_error("RSVD_ERROR_NOT_HELD", $sformatf(
            "%s: READY set on the poll that first shows ERROR, onset poll %0d (status=%0h)", what, i, st))
        end
        aborted = 1;
        break;
      end
    end
    if (!aborted && !st[1]) begin
      `uvm_error("RSVD_NO_ERROR", $sformatf(
        "%s: ERROR not set within %0d polls of the command (status=%0h)", what, err_polls, st))
    end

    // The error holds the core until a zeroize, whatever else is written.
    if (aborted) begin
      for (int i = 0; i < hold_polls; i++) begin
        if (i == hold_polls/3)
          write_ctrl(dsa, dsa ? DSA_PS_44 : KEM_PS_512, {what, ", PARAM_SET write while ERROR is held"});
        if (i == 2*hold_polls/3)
          write_ctrl(dsa, dsa ? (DSA_KEYGEN | DSA_PS_44) : (KEM_KEYGEN | KEM_PS_512),
                     {what, ", command write while ERROR is held"});
        read_status(dsa, st);
        if (!st_error(dsa, st) || st[0] || st[1]) begin
          `uvm_error("RSVD_ERROR_NOT_HELD", $sformatf(
            "%s: ERROR not held with READY and VALID clear at hold poll %0d (status=%0h)", what, i, st))
        end
      end
    end

    if (dsa) dsa_zeroize();
    else     kem_zeroize();

    if (dsa) dsa_wait_ready();
    else     kem_wait_ready();
    read_status(dsa, st);
    if (st_error(dsa, st)) begin
      `uvm_error("RSVD_ERROR_STUCK", $sformatf("%s: ERROR still set after zeroize (status=%0h)", what, st))
    end
  endtask

  // Starts cmd at the default set, stops it with a zeroize while it runs, then
  // issues cmd with the reserved encoding.
  virtual task rsvd_after_cancel(bit dsa, bit [31:0] cmd, string what);
    bit [31:0] st;

    if (dsa) dsa_wait_ready();
    else     kem_wait_ready();

    write_ctrl(dsa, cmd, {what, " to be stopped by a zeroize"});
    for (int i = 0; i < 4; i++) read_status(dsa, st);
    if (st[0] || st[1] || st_error(dsa, st)) begin
      `uvm_error("CANCEL_NOT_RUNNING", $sformatf(
        "%s: not running when the zeroize is written (status=%0h)", what, st))
    end

    if (dsa) dsa_zeroize();
    else     kem_zeroize();

    rsvd_cmd(dsa, cmd, {what, " after a zeroize that stopped one"});
  endtask

  // Reserved write with CTRL = 0. It must not start anything or raise ERROR.
  virtual task rsvd_select(bit dsa);
    bit [31:0] st;

    write_ctrl(dsa, dsa ? DSA_PS_RSVD : KEM_PS_RSVD, "reserved select");

    for (int i = 0; i < 4; i++) begin
      read_status(dsa, st);
      if (st_error(dsa, st) || st[1] || !st[0]) begin
        `uvm_error("RSVD_SELECT_STATUS", $sformatf(
          "%s: a reserved write without a command changed STATUS at poll %0d (status=%0h)",
          dsa ? "ML-DSA" : "ML-KEM", i, st))
        break;
      end
    end
  endtask

  virtual task dsa_select(int s);
    super.dsa_select(s);
    if (rsvd_after_select) rsvd_select(1);
  endtask

  virtual task kem_select(int y);
    super.kem_select(y);
    if (rsvd_after_select) rsvd_select(0);
  endtask

  //--------------------------------------------------------------------
  // Checks
  //--------------------------------------------------------------------

  virtual task rsvd_commands();
    rsvd_cmd(1, DSA_KEYGEN,        "ML-DSA KEYGEN");
    rsvd_cmd(1, DSA_SIGN,          "ML-DSA SIGN");
    rsvd_cmd(1, DSA_VERIFY,        "ML-DSA VERIFY");
    rsvd_cmd(1, DSA_KEYGEN_SIGN,   "ML-DSA KEYGEN_SIGN");
    rsvd_cmd(0, KEM_KEYGEN,        "ML-KEM KEYGEN");
    rsvd_cmd(0, KEM_ENCAPS,        "ML-KEM ENCAPS");
    rsvd_cmd(0, KEM_DECAPS,        "ML-KEM DECAPS");
    rsvd_cmd(0, KEM_KEYGEN_DECAPS, "ML-KEM KEYGEN_DECAPS");
    rsvd_after_cancel(1, DSA_KEYGEN, "ML-DSA KEYGEN");
    rsvd_after_cancel(0, KEM_KEYGEN, "ML-KEM KEYGEN");
  endtask

  virtual task dsa_rsvd_select();
    bit [31:0] seed [];
    bit [31:0] msg  [];
    bit [31:0] pk   [];
    bit [31:0] sig  [];

    seed = new[8];
    msg  = new[16];
    rand_words(seed);
    rand_words(msg);

    dsa_keygen_sign(1, seed, msg, pk, sig);

    `uvm_info("PS_ERR", "ML-DSA-44 verify, reserved write after selecting ML-DSA-44", UVM_LOW);
    rsvd_after_select = 1;
    dsa_verify_reselect(-1, 1, msg, pk, sig);
    rsvd_after_select = 0;
  endtask

  virtual task kem_rsvd_select();
    bit [31:0] seed_d [];
    bit [31:0] seed_z [];
    bit [31:0] msg    [];
    bit [31:0] ek     [];
    bit [31:0] ct_ref [];
    bit [31:0] ss_ref [];
    bit [31:0] ct     [];
    bit [31:0] ss     [];

    seed_d = new[8];
    seed_z = new[8];
    msg    = new[8];
    rand_words(seed_d);
    rand_words(seed_z);
    rand_words(msg);

    kem_keygen(1, seed_d, seed_z, ek);
    kem_encaps_reselect(-1, 1, ek, msg, ct_ref, ss_ref);

    rsvd_after_select = 1;
    `uvm_info("PS_ERR", "ML-KEM-512 encaps, reserved write after selecting ML-KEM-512", UVM_LOW);
    kem_encaps_reselect(-1, 1, ek, msg, ct, ss);
    cmp_words("ML-KEM-512 ct after a reserved write", ct, ct_ref);
    cmp_words("ML-KEM-512 encaps shared key after a reserved write", ss, ss_ref);

    `uvm_info("PS_ERR", "ML-KEM-512 keygen/decaps, reserved write after selecting ML-KEM-512", UVM_LOW);
    kem_keygen_decaps_reselect(-1, 1, seed_d, seed_z, ct_ref, ss);
    cmp_words("ML-KEM-512 decaps shared key after a reserved write", ss, ss_ref);
    rsvd_after_select = 0;
  endtask

  //--------------------------------------------------------------------
  // Body
  //--------------------------------------------------------------------

  virtual task body();
    reg_model.reset();
    data  = 0;
    ready = 0;
    valid = 0;
    rsvd_after_select = 0;
    #400;

    if (reg_model.default_map == null) begin
      `uvm_fatal("MAP_ERROR", "mldsa_uvm_rm.default_map is not initialized");
    end

    rsvd_commands();
    dsa_rsvd_select();
    kem_rsvd_select();

    `uvm_info("PS_ERR", "reserved parameter set checks completed", UVM_LOW);
  endtask

endclass

// pragma uvmf custom external begin
// pragma uvmf custom external end
