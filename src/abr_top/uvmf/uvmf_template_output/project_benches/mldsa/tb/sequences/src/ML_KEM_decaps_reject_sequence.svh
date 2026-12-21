//----------------------------------------------------------------------
// DESCRIPTION: Directed implicit-rejection sequence. Every decapsulation is
// run on a ciphertext encapsulated to a different (wrong) encapsulation key,
// so the re-encryption check fails and the shared key must be the implicit
// rejection key J(z || c). The expected key comes from the Python reference
// model. Accepting decapsulations are interleaved to check that no state from
// a rejected operation carries over.
//----------------------------------------------------------------------

class ML_KEM_decaps_reject_sequence extends ML_KEM_randomized_all_sequence;

  `uvm_object_utils(ML_KEM_decaps_reject_sequence);

  function new(string name = "");
    super.new(name);
  endfunction

  virtual task body();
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

    `uvm_info("Decaps reject", "ML-KEM implicit rejection validation completed", UVM_LOW);
  endtask

endclass
