//----------------------------------------------------------------------
// Created with uvmf_gen version 2022.3
//----------------------------------------------------------------------
// pragma uvmf custom header begin
// pragma uvmf custom header end
//----------------------------------------------------------------------
//
// DESCRIPTION: Parameter set reselection and state carried across zeroize.
//
// Every operation in this sequence follows the programming model: the core is
// zeroized after each operation, and PARAM_SET is only written while
// MLDSA_STATUS.READY / MLKEM_STATUS.READY is set. Each check compares a result
// with the same operation run without the preceding switch.
//
//   Reselection - after a zeroize, software writes PARAM_SET with CTRL = 0 to
//   one set and then to another before it writes any aperture. The aperture
//   layout has to follow the last write, including a write of 2'b00 back to
//   category 5. The MLDSA_PUBKEY, MLDSA_SIGNATURE, MLKEM_ENCAPS_KEY and
//   MLKEM_CIPHERTEXT apertures are all laid out by the selected set, so a
//   stale selection drops or misplaces words of the writeback.
//
//     ML-DSA-87 VERIFY        selected 44 -> 87 and 65 -> 87
//     ML-KEM-1024 ENCAPS      selected 512 -> 1024
//     ML-KEM-1024 KEYGEN_DECAPS selected 768 -> 1024
//     ML-KEM-512 ENCAPS       selected 768 -> 512
//
//   Carried state - an ML-DSA KEYGEN at one set, zeroize, then a KEYGEN at
//   another set must give the same pk and sk as the reference. ML-DSA-65 is
//   the only set with eta = 4, so the eta = 2 references are taken before any
//   ML-DSA-65 operation, and the transitions into and out of it are the ones
//   checked: 44 -> 65, 65 -> 87, 87 -> 65 and 65 -> 44. ML-DSA-65 has no
//   reference taken before an eta = 2 operation, so its KEYGEN uses a FIPS 204
//   known-answer seed and is compared with the expected pk and sk.
//
// The other references come from the same core, so those checks show only
// that the order of operations does not change a result. The per set KAT
// tests establish that the results themselves are correct.
//
//----------------------------------------------------------------------

class ML_DSA_MLKEM_param_set_reselect_sequence extends ML_DSA_MLKEM_param_set_mix_sequence;

  `uvm_object_utils(ML_DSA_MLKEM_param_set_reselect_sequence);

  localparam bit [31:0] DSA_KEYGEN = 32'h0000_0001;

  int dsa_sk [3];

  function new(string name = "");
    super.new(name);
    dsa_sk = '{1224, 640, 1008};
  endfunction

  //--------------------------------------------------------------------
  // Helpers
  //--------------------------------------------------------------------

  virtual task cmp_words(string what, ref bit [31:0] act [], ref bit [31:0] exp []);
    int nerr;
    bit any_nz;
    nerr   = 0;
    any_nz = 0;
    if (act.size() != exp.size()) begin
      `uvm_error("VALIDATION_FAIL", $sformatf("%s: length %0d, expected %0d", what, act.size(), exp.size()))
      return;
    end
    foreach (exp[j]) begin
      if (exp[j] !== 32'h0) any_nz = 1;
      if (act[j] !== exp[j]) begin
        if (nerr < 8) begin
          `uvm_error("VALIDATION_FAIL", $sformatf(
            "%s: word %0d actual=0x%08h expected=0x%08h", what, j, act[j], exp[j]))
        end
        nerr++;
      end
    end
    if (nerr != 0) `uvm_error("VALIDATION_FAIL", $sformatf("%s: %0d of %0d words differ", what, nerr, exp.size()));
    if (!any_nz)   `uvm_error("REF_ALL_ZERO", $sformatf("%s: reference is entirely zero", what));
    `uvm_info("PS_RESEL", $sformatf("%s: %0d words compared", what, exp.size()), UVM_LOW);
  endtask

  // PARAM_SET write with CTRL = 0: selects the aperture layout, starts nothing.
  virtual task dsa_select(int s);
    data = dsa_ps[s];
    reg_model.MLDSA_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    if (status != UVM_IS_OK) `uvm_error("REG_WRITE", "Failed to write MLDSA_CTRL (param set)");
  endtask

  virtual task kem_select(int y);
    data = kem_ps[y];
    reg_model.MLKEM_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    if (status != UVM_IS_OK) `uvm_error("REG_WRITE", "Failed to write MLKEM_CTRL (param set)");
  endtask

  // Selects set via first and then set s, as a driver that changes its
  // selection before it writes an aperture. via < 0 skips the first write.
  virtual task dsa_reselect(int via, int s);
    if (via >= 0) dsa_select(via);
    dsa_select(s);
  endtask

  virtual task kem_reselect(int via, int y);
    if (via >= 0) kem_select(via);
    kem_select(y);
  endtask

  // KEYGEN at set s. Returns pk and sk at that set's FIPS 204 lengths and
  // leaves the core zeroized.
  virtual task dsa_keygen(int s, ref bit [31:0] seed [], ref bit [31:0] pk [], ref bit [31:0] sk []);
    dsa_wait_ready();

    foreach (reg_model.MLDSA_SEED[i]) begin
      reg_model.MLDSA_SEED[i].write(status, seed[i], UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) `uvm_error("REG_WRITE", $sformatf("Failed to write MLDSA_SEED[%0d]", i));
    end

    data = DSA_KEYGEN | dsa_ps[s];
    reg_model.MLDSA_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    if (status != UVM_IS_OK) `uvm_error("REG_WRITE", "Failed to write MLDSA_CTRL (keygen)");

    dsa_wait_valid($sformatf("%s keygen", dsa_name[s]));

    pk = new[dsa_pk[s]];
    foreach (pk[j]) begin
      reg_model.MLDSA_PUBKEY.m_mem.read(status, j, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) `uvm_error("REG_READ", $sformatf("Failed to read MLDSA_PUBKEY[%0d]", j));
      pk[j] = data;
    end

    sk = new[dsa_sk[s]];
    foreach (sk[j]) begin
      reg_model.MLDSA_PRIVKEY_OUT.m_mem.read(status, j, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) `uvm_error("REG_READ", $sformatf("Failed to read MLDSA_PRIVKEY_OUT[%0d]", j));
      sk[j] = data;
    end

    dsa_zeroize();
  endtask

  // VERIFY at set s, selecting via -> s before any aperture is written.
  // MLDSA_VERIFY_RES must reproduce c~. Leaves the core zeroized.
  virtual task dsa_verify_reselect(int via, int s,
                                   ref bit [31:0] msg [],
                                   ref bit [31:0] pk  [],
                                   ref bit [31:0] sig []);
    bit [31:0] exp_vres [];

    dsa_wait_ready();
    dsa_reselect(via, s);

    for (int j = 0; j < dsa_pk[s]; j++) begin
      reg_model.MLDSA_PUBKEY.m_mem.write(status, j, pk[j], UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) `uvm_error("REG_WRITE", $sformatf("Failed to write MLDSA_PUBKEY[%0d]", j));
    end
    for (int j = 0; j < dsa_sig[s]; j++) begin
      reg_model.MLDSA_SIGNATURE.m_mem.write(status, j, sig[j], UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) `uvm_error("REG_WRITE", $sformatf("Failed to write MLDSA_SIGNATURE[%0d]", j));
    end
    foreach (reg_model.MLDSA_MSG[j]) begin
      reg_model.MLDSA_MSG[j].write(status, msg[j], UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) `uvm_error("REG_WRITE", $sformatf("Failed to write MLDSA_MSG[%0d]", j));
    end

    data = DSA_VERIFY | dsa_ps[s];
    reg_model.MLDSA_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    if (status != UVM_IS_OK) `uvm_error("REG_WRITE", "Failed to write MLDSA_CTRL (verify)");

    dsa_wait_valid($sformatf("%s verify after selecting %s", dsa_name[s], (via >= 0) ? dsa_name[via] : "none"));

    // MLDSA_VERIFY_RES presents c~ zero extended to the category 5 width.
    exp_vres = new[$size(reg_model.MLDSA_VERIFY_RES)];
    foreach (exp_vres[j]) exp_vres[j] = (j < dsa_ct[s]) ? sig[j] : 32'h0;
    check_verify_pass_ref(1, exp_vres);

    dsa_zeroize();
  endtask

  virtual task kem_keygen(int y, ref bit [31:0] seed_d [], ref bit [31:0] seed_z [], ref bit [31:0] ek []);
    kem_wait_ready();

    foreach (reg_model.MLKEM_SEED_D[j]) begin
      reg_model.MLKEM_SEED_D[j].write(status, seed_d[j], UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) `uvm_error("REG_WRITE", $sformatf("Failed to write MLKEM_SEED_D[%0d]", j));
    end
    foreach (reg_model.MLKEM_SEED_Z[j]) begin
      reg_model.MLKEM_SEED_Z[j].write(status, seed_z[j], UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) `uvm_error("REG_WRITE", $sformatf("Failed to write MLKEM_SEED_Z[%0d]", j));
    end

    data = KEM_KEYGEN | kem_ps[y];
    reg_model.MLKEM_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    if (status != UVM_IS_OK) `uvm_error("REG_WRITE", "Failed to write MLKEM_CTRL (keygen)");

    kem_wait_valid($sformatf("%s keygen", kem_name[y]));

    ek = new[kem_ek[y]];
    foreach (ek[j]) begin
      reg_model.MLKEM_ENCAPS_KEY.m_mem.read(status, j, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) `uvm_error("REG_READ", $sformatf("Failed to read MLKEM_ENCAPS_KEY[%0d]", j));
      ek[j] = data;
    end

    kem_zeroize();
  endtask

  // ENCAPS at set y, selecting via -> y before the ek writeback.
  virtual task kem_encaps_reselect(int via, int y, ref bit [31:0] ek [], ref bit [31:0] msg [],
                                   ref bit [31:0] ct [], ref bit [31:0] ss []);
    kem_wait_ready();
    kem_reselect(via, y);

    foreach (ek[j]) begin
      reg_model.MLKEM_ENCAPS_KEY.m_mem.write(status, j, ek[j], UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) `uvm_error("REG_WRITE", $sformatf("Failed to write MLKEM_ENCAPS_KEY[%0d]", j));
    end
    foreach (msg[j]) begin
      reg_model.MLKEM_MSG.m_mem.write(status, j, msg[j], UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) `uvm_error("REG_WRITE", $sformatf("Failed to write MLKEM_MSG[%0d]", j));
    end

    data = KEM_ENCAPS | kem_ps[y];
    reg_model.MLKEM_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    if (status != UVM_IS_OK) `uvm_error("REG_WRITE", "Failed to write MLKEM_CTRL (encaps)");

    kem_wait_valid($sformatf("%s encaps", kem_name[y]));

    ss = new[$size(reg_model.MLKEM_SHARED_KEY)];
    foreach (reg_model.MLKEM_SHARED_KEY[j]) begin
      reg_model.MLKEM_SHARED_KEY[j].read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) `uvm_error("REG_READ", $sformatf("Failed to read MLKEM_SHARED_KEY[%0d]", j));
      ss[j] = data;
    end

    ct = new[kem_ctxt[y]];
    foreach (ct[j]) begin
      reg_model.MLKEM_CIPHERTEXT.m_mem.read(status, j, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) `uvm_error("REG_READ", $sformatf("Failed to read MLKEM_CIPHERTEXT[%0d]", j));
      ct[j] = data;
    end

    kem_zeroize();
  endtask

  // KEYGEN_DECAPS at set y, selecting via -> y before the ct writeback.
  virtual task kem_keygen_decaps_reselect(int via, int y, ref bit [31:0] seed_d [], ref bit [31:0] seed_z [],
                                          ref bit [31:0] ct [], ref bit [31:0] ss []);
    kem_wait_ready();
    kem_reselect(via, y);

    foreach (reg_model.MLKEM_SEED_D[j]) begin
      reg_model.MLKEM_SEED_D[j].write(status, seed_d[j], UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) `uvm_error("REG_WRITE", $sformatf("Failed to write MLKEM_SEED_D[%0d]", j));
    end
    foreach (reg_model.MLKEM_SEED_Z[j]) begin
      reg_model.MLKEM_SEED_Z[j].write(status, seed_z[j], UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) `uvm_error("REG_WRITE", $sformatf("Failed to write MLKEM_SEED_Z[%0d]", j));
    end
    foreach (ct[j]) begin
      reg_model.MLKEM_CIPHERTEXT.m_mem.write(status, j, ct[j], UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) `uvm_error("REG_WRITE", $sformatf("Failed to write MLKEM_CIPHERTEXT[%0d]", j));
    end

    data = KEM_KEYGEN_DECAPS | kem_ps[y];
    reg_model.MLKEM_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    if (status != UVM_IS_OK) `uvm_error("REG_WRITE", "Failed to write MLKEM_CTRL (keygen/decaps)");

    kem_wait_valid($sformatf("%s keygen/decaps", kem_name[y]));

    ss = new[$size(reg_model.MLKEM_SHARED_KEY)];
    foreach (reg_model.MLKEM_SHARED_KEY[j]) begin
      reg_model.MLKEM_SHARED_KEY[j].read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) `uvm_error("REG_READ", $sformatf("Failed to read MLKEM_SHARED_KEY[%0d]", j));
      ss[j] = data;
    end

    kem_zeroize();
  endtask

  //--------------------------------------------------------------------
  // Checks
  //--------------------------------------------------------------------

  virtual task dsa_verify_after_reselect();
    bit [31:0] seed [];
    bit [31:0] msg  [];
    bit [31:0] pk   [];
    bit [31:0] sig  [];

    seed = new[8];
    msg  = new[16];
    rand_words(seed);
    rand_words(msg);

    dsa_keygen_sign(0, seed, msg, pk, sig);

    `uvm_info("PS_RESEL", "ML-DSA-87 verify, selected ML-DSA-44 then ML-DSA-87", UVM_LOW);
    dsa_verify_reselect(1, 0, msg, pk, sig);
    `uvm_info("PS_RESEL", "ML-DSA-87 verify, selected ML-DSA-65 then ML-DSA-87", UVM_LOW);
    dsa_verify_reselect(2, 0, msg, pk, sig);
  endtask

  virtual task kem_after_reselect();
    bit [31:0] seed_d [];
    bit [31:0] seed_z [];
    bit [31:0] msg    [];
    bit [31:0] ek     [3][];
    bit [31:0] ct_ref [3][];
    bit [31:0] ss_ref [3][];
    bit [31:0] ct     [];
    bit [31:0] ss     [];

    seed_d = new[8];
    seed_z = new[8];
    msg    = new[8];
    rand_words(seed_d);
    rand_words(seed_z);
    rand_words(msg);

    // References: only the target set is selected.
    foreach (ek[y]) begin
      if (y == 2) continue;
      kem_keygen(y, seed_d, seed_z, ek[y]);
      kem_encaps_reselect(-1, y, ek[y], msg, ct_ref[y], ss_ref[y]);
    end

    `uvm_info("PS_RESEL", "ML-KEM-1024 encaps, selected ML-KEM-512 then ML-KEM-1024", UVM_LOW);
    kem_encaps_reselect(1, 0, ek[0], msg, ct, ss);
    cmp_words("ML-KEM-1024 ct after reselect", ct, ct_ref[0]);
    cmp_words("ML-KEM-1024 encaps shared key after reselect", ss, ss_ref[0]);

    `uvm_info("PS_RESEL", "ML-KEM-1024 keygen/decaps, selected ML-KEM-768 then ML-KEM-1024", UVM_LOW);
    kem_keygen_decaps_reselect(2, 0, seed_d, seed_z, ct_ref[0], ss);
    cmp_words("ML-KEM-1024 decaps shared key after reselect", ss, ss_ref[0]);

    `uvm_info("PS_RESEL", "ML-KEM-512 encaps, selected ML-KEM-768 then ML-KEM-512", UVM_LOW);
    kem_encaps_reselect(2, 1, ek[1], msg, ct, ss);
    cmp_words("ML-KEM-512 ct after reselect", ct, ct_ref[1]);
    cmp_words("ML-KEM-512 encaps shared key after reselect", ss, ss_ref[1]);
  endtask

  virtual task dsa_keygen_after_eta4();
    ML_DSA_65_keygen_KATs_sequence kat65;
    bit [31:0] seed   [2][];
    bit [31:0] pk_ref [2][];
    bit [31:0] sk_ref [2][];
    bit [31:0] seed65 [];
    bit [31:0] pk65   [];
    bit [31:0] sk65   [];
    bit [31:0] pk [];
    bit [31:0] sk [];

    kat65 = ML_DSA_65_keygen_KATs_sequence::type_id::create("kat65");
    kat65.load_kats();
    parse_hex_to_array(kat65.keygen_kats[0].SEED,        seed65);
    parse_hex_to_array(kat65.keygen_kats[0].expected_PK, pk65);
    parse_hex_to_array(kat65.keygen_kats[0].expected_SK, sk65);

    foreach (seed[s]) begin
      seed[s] = new[8];
      rand_words(seed[s]);
    end

    // eta = 2 references before any eta = 4 operation has run since reset.
    dsa_keygen(0, seed[0], pk_ref[0], sk_ref[0]);
    dsa_keygen(1, seed[1], pk_ref[1], sk_ref[1]);

    `uvm_info("PS_RESEL", "ML-DSA-65 keygen after ML-DSA-44", UVM_LOW);
    dsa_keygen(2, seed65, pk, sk);
    cmp_words("ML-DSA-65 pk after ML-DSA-44", pk, pk65);
    cmp_words("ML-DSA-65 sk after ML-DSA-44", sk, sk65);

    `uvm_info("PS_RESEL", "ML-DSA-87 keygen after ML-DSA-65", UVM_LOW);
    dsa_keygen(0, seed[0], pk, sk);
    cmp_words("ML-DSA-87 pk after ML-DSA-65", pk, pk_ref[0]);
    cmp_words("ML-DSA-87 sk after ML-DSA-65", sk, sk_ref[0]);

    `uvm_info("PS_RESEL", "ML-DSA-65 keygen after ML-DSA-87", UVM_LOW);
    dsa_keygen(2, seed65, pk, sk);
    cmp_words("ML-DSA-65 pk after ML-DSA-87", pk, pk65);
    cmp_words("ML-DSA-65 sk after ML-DSA-87", sk, sk65);

    `uvm_info("PS_RESEL", "ML-DSA-44 keygen after ML-DSA-65", UVM_LOW);
    dsa_keygen(1, seed[1], pk, sk);
    cmp_words("ML-DSA-44 pk after ML-DSA-65", pk, pk_ref[1]);
    cmp_words("ML-DSA-44 sk after ML-DSA-65", sk, sk_ref[1]);
  endtask

  //--------------------------------------------------------------------
  // Body
  //--------------------------------------------------------------------

  virtual task body();
    reg_model.reset();
    data  = 0;
    ready = 0;
    valid = 0;
    #400;

    if (reg_model.default_map == null) begin
      `uvm_fatal("MAP_ERROR", "mldsa_uvm_rm.default_map is not initialized");
    end

    dsa_keygen_after_eta4();
    dsa_verify_after_reselect();
    kem_after_reselect();

    `uvm_info("PS_RESEL", "parameter set reselection completed", UVM_LOW);
  endtask

endclass

// pragma uvmf custom external begin
// pragma uvmf custom external end
