//----------------------------------------------------------------------
// DESCRIPTION: Directed implicit-rejection sequence. Every decapsulation is
// run on a ciphertext encapsulated to a different (wrong) encapsulation key,
// so the re-encryption check fails and the shared key must be the implicit
// rejection key J(z || c). The expected key comes from the Python reference
// model. Accepting decapsulations are interleaved to check that no state from
// a rejected operation carries over. Finally, valid ciphertexts with the
// least-significant bit of one code flipped (first and last u' code, first and
// last v' code) check that a single mismatching coefficient at either end of
// each segment is rejected; such a flip leaves the decrypted message unchanged.
//----------------------------------------------------------------------

class ML_KEM_decaps_reject_sequence extends ML_KEM_randomized_all_sequence;

  `uvm_object_utils(ML_KEM_decaps_reject_sequence);

  function new(string name = "");
    super.new(name);
  endfunction

  virtual task body();
    // Codes are packed LSB first into 32-bit words: u' (11-bit codes) fills
    // words 0..351 and v' (5-bit codes) words 352..391.
    int        flip_word [4] = '{0, 351, 352, 391};
    bit [31:0] flip_mask [4] = '{32'h0000_0001, 32'h0020_0000, 32'h0000_0001, 32'h0800_0000};

    reg_model.reset();
    #400;

    if (reg_model.default_map == null) begin
      `uvm_fatal("MAP_ERROR", "mldsa_uvm_rm.default_map map is not initialized");
    end

    for (int i = 0; i < 3; i++) begin
      `uvm_info("DECAPS_REJ_OP", $sformatf("iteration %0d: decap, decaps_rej: 1", i), UVM_LOW);
      decap(1'b1);
      `uvm_info("DECAPS_REJ_OP", $sformatf("iteration %0d: keygen_decap, decaps_rej: 1", i), UVM_LOW);
      keygen_decap(1'b1);
      `uvm_info("DECAPS_REJ_OP", $sformatf("iteration %0d: decap, decaps_rej: 0", i), UVM_LOW);
      decap(1'b0);
    end

    foreach (flip_word[i]) begin
      ct_flip_word = flip_word[i];
      ct_flip_mask = flip_mask[i];
      `uvm_info("DECAPS_REJ_OP", $sformatf("decap, single code flip in ciphertext word %0d", flip_word[i]), UVM_LOW);
      decap(1'b0);
    end
    ct_flip_word = -1;
    decap(1'b0);

    `uvm_info("Decaps reject", "ML-KEM implicit rejection validation completed", UVM_LOW);
  endtask

endclass
