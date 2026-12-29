//----------------------------------------------------------------------
// Created with uvmf_gen version 2022.3
//----------------------------------------------------------------------
// pragma uvmf custom header begin
// pragma uvmf custom header end
//----------------------------------------------------------------------
//
//----------------------------------------------------------------------
//                                          
// DESCRIPTION: ML-KEM-768 keygen -> encaps -> keygen/decaps round trip.
// Exercises MLKEM_CTRL.PARAM_SET = 2'b10 across all three commands and
// checks that decapsulation recovers the shared secret that encapsulation
// produced. Also checks that the unused tail of each aperture reads zero.
//
//----------------------------------------------------------------------
//----------------------------------------------------------------------
//

class ML_KEM_768_kg_encaps_decaps_sequence extends mldsa_bench_sequence_base;

  `uvm_object_utils(ML_KEM_768_kg_encaps_decaps_sequence);

    
  // Variable arrays
  bit [31:0] seed_d [];
  bit [31:0] seed_z [];
  bit [31:0] ek [];
  bit [31:0] dk [];
  bit [31:0] msg [];
  bit [31:0] ciphertext [];
  bit [31:0] shared_key [];
  bit ready;
  bit valid;
  // FIPS 203 sizes for ML-KEM-768: ek = 96k+8, dk = 192k+24, ct = 8(du*k+dv) dwords.
  localparam int EK_DWORDS = 296;
  localparam int DK_DWORDS = 600;
  localparam int CT_DWORDS = 272;
  int value;
  
  function new(string name = "");
    super.new(name);
    seed_d = new[8];
    seed_z = new[8];
    ek = new[296];
    dk = new[600];
    msg = new[8];
    ciphertext = new[272];
    shared_key = new[8];
  endfunction

  virtual task body();
    reg_model.reset();
    #400;

    if (reg_model.default_map == null) begin
      `uvm_fatal("MAP_ERROR", "mldsa_uvm_rm.default_map map is not initialized");
    end else begin
      `uvm_info("MAP_INIT", "mldsa_uvm_rm.default_map is initialized", UVM_LOW);
    end

    // Generate a random SEED array
    foreach (seed_d[i]) begin
      if (!this.randomize(data)) begin
        `uvm_error("RANDOMIZE_FAIL", "Failed to randomize SEED_D data");
      end
      seed_d[i] = data;
    end
    // Generate a random SEED array
    foreach (seed_z[i]) begin
      if (!this.randomize(data)) begin
        `uvm_error("RANDOMIZE_FAIL", "Failed to randomize SEED_Z data");
      end
      seed_z[i] = data;
    end
    // Generate a random MSG array
    foreach (msg[i]) begin
      if (!this.randomize(data)) begin
        `uvm_error("RANDOMIZE_FAIL", "Failed to randomize MSG data");
      end
      msg[i] = data;
    end

    // Running KEYGEN

    // Wait for ready flag in MLKEM_STATUS
    ready = 0;
    while (!ready) begin
      reg_model.MLKEM_STATUS.read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_READ_FAIL", "Failed to read MLKEM_STATUS");
      end else begin
        `uvm_info("REG_READ_PASS", $sformatf("MLKEM_STATUS: %h", data), UVM_HIGH);
      end
      if (status == UVM_IS_OK) ready = data[0];
    end

    // Write SEED to ML_KEM_SEED_D registers
    foreach (reg_model.MLKEM_SEED_D[j]) begin
      reg_model.MLKEM_SEED_D[j].write(status, seed_d[j], UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_WRITE_FAIL", $sformatf("Failed to write MLKEM_SEED_D[%0d] ", j));
      end else begin
        `uvm_info("REG_WRITE_PASS", $sformatf("Successfully wrote MLKEM_SEED_D[%0d]: %h", j, seed_d[j]), UVM_LOW);
      end
    end

    // Write SEED to ML_KEM_SEED_Z registers
    foreach (reg_model.MLKEM_SEED_Z[j]) begin
      reg_model.MLKEM_SEED_Z[j].write(status, seed_z[j], UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_WRITE_FAIL", $sformatf("Failed to write MLKEM_SEED_Z[%0d] ", j));
      end else begin
        `uvm_info("REG_WRITE_PASS", $sformatf("Successfully wrote MLKEM_SEED_Z[%0d]: %h", j, seed_z[j]), UVM_LOW);
      end
    end

    // Trigger KeyGen operation
    data = 'h00000021; // KeyGen command, ML-KEM-768
    reg_model.MLKEM_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    if (status != UVM_IS_OK) begin
      `uvm_error("REG_WRITE_FAIL", "Failed to write MLKEM_CTRL to trigger KeyGen");
    end else begin
      `uvm_info("REG_WRITE_PASS", "Successfully wrote MLKEM_CTRL to trigger KeyGen", UVM_LOW);
    end

    // Wait for ready flag in MLKEM_STATUS
    valid = 0;
    while(!valid) begin
      reg_model.MLKEM_STATUS.read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_READ", $sformatf("Failed to read MLKEM_STATUS"));
      end else begin
        `uvm_info("REG_READ", $sformatf("MLKEM_STATUS: %0h", data), UVM_HIGH);
      end
      if (status == UVM_IS_OK) begin
        if (data[2])
          `uvm_fatal("MLKEM_ERROR", $sformatf("MLKEM_STATUS.ERROR asserted while waiting for VALID (status=%0h)", data))
        valid = data[1];
      end
    end
    
    // Reading MLKEM_ENCAPS_KEY register
    for(int i = 0; i < reg_model.MLKEM_ENCAPS_KEY.m_mem.get_size(); i++) begin
      reg_model.MLKEM_ENCAPS_KEY.m_mem.read(status, i, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_READ", $sformatf("Failed to read MLKEM_ENCAPS_KEY[%0d]", i));
      end else if (i < EK_DWORDS) begin
        `uvm_info("REG_READ", $sformatf("MLKEM_ENCAPS_KEY[%0d]: %0h", i, data), UVM_LOW);
        ek[i] = data;
      end else if (data !== 32'h0) begin
        `uvm_error("TAIL_NOT_ZERO", $sformatf("MLKEM_ENCAPS_KEY[%0d] past the active key length reads %0h", i, data));
      end
    end

    // Reading MLKEM_DECAPS_KEY register
    for(int i = 0; i < reg_model.MLKEM_DECAPS_KEY.m_mem.get_size(); i++) begin
      reg_model.MLKEM_DECAPS_KEY.m_mem.read(status, i, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_READ", $sformatf("Failed to read MLKEM_DECAPS_KEY[%0d]", i));
      end else if (i < DK_DWORDS) begin
        `uvm_info("REG_READ", $sformatf("MLKEM_DECAPS_KEY[%0d]: %0h", i, data), UVM_LOW);
        dk[i] = data;
      end else if (data !== 32'h0) begin
        `uvm_error("TAIL_NOT_ZERO", $sformatf("MLKEM_DECAPS_KEY[%0d] past the active key length reads %0h", i, data));
      end
    end

    data = 'h0000_0008; // Perform zeorization operation
    reg_model.MLKEM_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    if (status != UVM_IS_OK) begin
      `uvm_error("REG_WRITE", $sformatf("Failed to write MLKEM_CTRL"));
    end else begin
      `uvm_info("REG_WRITE", $sformatf("MLKEM_CTRL written with %0h and zeroized", data), UVM_LOW);
    end

    //Run ENCAPS

    // Wait for ready flag in MLKEM_STATUS
    ready = 0;
    while (!ready) begin
      reg_model.MLKEM_STATUS.read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_READ_FAIL", "Failed to read MLKEM_STATUS");
      end else begin
        `uvm_info("REG_READ_PASS", $sformatf("MLKEM_STATUS: %h", data), UVM_HIGH);
      end
      if (status == UVM_IS_OK) ready = data[0];
    end

    // The zeroize above returned the parameter set latch to ML-KEM-1024. The
    // encapsulation key aperture splits ByteEncode12(t_hat) (96*k dwords, memory)
    // from the rho tail (8 dwords, flops) using the active set, so writing ek
    // while the latch still says 1024 would push rho into memory and leave the
    // rho flops at zero. H(ek) would then hash t_hat || 0^32. PARAM_SET with
    // CTRL = 0 selects the aperture without starting an operation.
    data = 32'h0000_0020; // PARAM_SET = ML-KEM-768, CTRL = 0
    reg_model.MLKEM_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    if (status != UVM_IS_OK) begin
      `uvm_error("REG_WRITE_FAIL", "Failed to write MLKEM_CTRL to select the parameter set");
    end

    // Write MLKEM_ENCAPS_KEY
    for(int j = 0; j < EK_DWORDS; j++) begin
      reg_model.MLKEM_ENCAPS_KEY.m_mem.write(status, j, ek[j], UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_WRITE_FAIL", $sformatf("Failed to write MLKEM_ENCAPS_KEY[%0d]", j));
      end else begin
        `uvm_info("REG_WRITE_PASS", $sformatf("Successfully wrote MLKEM_ENCAPS_KEY[%0d]: %0h", j, ek[j]), UVM_LOW);
      end
    end

    // Write MLKEM_MSG
    for(int j = 0; j < reg_model.MLKEM_MSG.m_mem.get_size(); j++) begin
      reg_model.MLKEM_MSG.m_mem.write(status, j, msg[j], UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_WRITE_FAIL", $sformatf("Failed to write MLKEM_MSG[%0d]", j));
      end else begin
        `uvm_info("REG_WRITE_PASS", $sformatf("Successfully wrote MLKEM_MSG[%0d]: %0h", j, msg[j]), UVM_LOW);
      end
    end

    // Trigger Encaps operation
    data = 'h00000022; // Encaps command, ML-KEM-768
    reg_model.MLKEM_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    if (status != UVM_IS_OK) begin
      `uvm_error("REG_WRITE_FAIL", "Failed to write MLKEM_CTRL to trigger Encaps");
    end else begin
      `uvm_info("REG_WRITE_PASS", "Successfully wrote MLKEM_CTRL to trigger Encaps", UVM_LOW);
    end

    // Wait for ready flag in MLKEM_STATUS
    valid =0;
    while(!valid) begin
      reg_model.MLKEM_STATUS.read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_READ", $sformatf("Failed to read MLKEM_STATUS"));
      end else begin
        `uvm_info("REG_READ", $sformatf("MLKEM_STATUS: %0h", data), UVM_HIGH);
      end
      if (status == UVM_IS_OK) begin
        if (data[2])
          `uvm_fatal("MLKEM_ERROR", $sformatf("MLKEM_STATUS.ERROR asserted while waiting for VALID (status=%0h)", data))
        valid = data[1];
      end
    end
    
    // Reading MLKEM_SHARED_KEY register
    foreach (reg_model.MLKEM_SHARED_KEY[j]) begin
      reg_model.MLKEM_SHARED_KEY[j].read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_READ", $sformatf("Failed to read MLKEM_SHARED_KEY[%0d]", j));
      end else begin
        `uvm_info("REG_READ", $sformatf("MLKEM_SHARED_KEY[%0d]: %0h", j, data), UVM_LOW);
        shared_key[j] = data;
      end
    end

    // Reading MLKEM_CIPHERTEXT register
    for(int j = 0; j < reg_model.MLKEM_CIPHERTEXT.m_mem.get_size(); j++) begin
      reg_model.MLKEM_CIPHERTEXT.m_mem.read(status, j, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_READ", $sformatf("Failed to read MLKEM_CIPHERTEXT[%0d]", j));
      end else if (j < CT_DWORDS) begin
        `uvm_info("REG_READ", $sformatf("MLKEM_CIPHERTEXT[%0d]: %0h", j, data), UVM_LOW);
        ciphertext[j] = data;
      end else if (data !== 32'h0) begin
        `uvm_error("TAIL_NOT_ZERO", $sformatf("MLKEM_CIPHERTEXT[%0d] past the active ciphertext length reads %0h", j, data));
      end
    end

    data = 'h0000_0008; // Perform zeorization operation
    reg_model.MLKEM_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    if (status != UVM_IS_OK) begin
      `uvm_error("REG_WRITE", $sformatf("Failed to write MLKEM_CTRL"));
    end else begin
      `uvm_info("REG_WRITE", $sformatf("MLKEM_CTRL written with %0h and zeroized", data), UVM_LOW);
    end

    // Run KEYGEN/DECAPS combined flow

    // Wait for ready flag in MLKEM_STATUS
    ready = 0;
    while (!ready) begin
      reg_model.MLKEM_STATUS.read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_READ_FAIL", "Failed to read MLKEM_STATUS");
      end else begin
        `uvm_info("REG_READ_PASS", $sformatf("MLKEM_STATUS: %h", data), UVM_HIGH);
      end
      if (status == UVM_IS_OK) ready = data[0];
    end

    // Write SEED to MLKEM_SEED_D registers
    foreach (reg_model.MLKEM_SEED_D[j]) begin
      reg_model.MLKEM_SEED_D[j].write(status, seed_d[j], UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_WRITE_FAIL", $sformatf("Failed to write MLKEM_SEED_D[%0d] ", j));
      end else begin
        `uvm_info("REG_WRITE_PASS", $sformatf("Successfully wrote MLKEM_SEED_D[%0d]: %h", j, seed_d[j]), UVM_LOW);
      end
    end

    // Write SEED to MLKEM_SEED_Z registers
    foreach (reg_model.MLKEM_SEED_Z[j]) begin
      reg_model.MLKEM_SEED_Z[j].write(status, seed_z[j], UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_WRITE_FAIL", $sformatf("Failed to write MLKEM_SEED_Z[%0d] ", j));
      end else begin
        `uvm_info("REG_WRITE_PASS", $sformatf("Successfully wrote MLKEM_SEED_Z[%0d]: %h", j, seed_z[j]), UVM_LOW);
      end
    end

    // The zeroize above returned the parameter set latch to ML-KEM-1024, and the
    // ciphertext aperture skips the padding between c1 and c2 using the active
    // set, so the set has to be reprogrammed before the writeback. PARAM_SET with
    // CTRL = 0 selects the aperture without starting an operation.
    data = 32'h0000_0020; // PARAM_SET = ML-KEM-768, CTRL = 0
    reg_model.MLKEM_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    if (status != UVM_IS_OK) begin
      `uvm_error("REG_WRITE_FAIL", "Failed to write MLKEM_CTRL to select the parameter set");
    end

    // Write MLKEM_CIPHERTEXT
    for(int j = 0; j < CT_DWORDS; j++) begin
      reg_model.MLKEM_CIPHERTEXT.m_mem.write(status, j, ciphertext[j], UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_WRITE_FAIL", $sformatf("Failed to write MLKEM_CIPHERTEXT[%0d]", j));
      end else begin
        `uvm_info("REG_WRITE_PASS", $sformatf("Successfully wrote MLKEM_CIPHERTEXT[%0d]: %0h", j, ciphertext[j]), UVM_LOW);
      end
    end

    // Trigger Decaps operation
    data = 'h00000024; // Keygen/Decaps command, ML-KEM-768
    reg_model.MLKEM_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    if (status != UVM_IS_OK) begin
      `uvm_error("REG_WRITE_FAIL", "Failed to write MLKEM_CTRL to trigger Keygen/Decaps");
    end else begin
      `uvm_info("REG_WRITE_PASS", "Successfully wrote MLKEM_CTRL to trigger Keygen/Decaps", UVM_LOW);
    end

    // Wait for ready flag in MLKEM_STATUS
    valid =0;
    while(!valid) begin
      reg_model.MLKEM_STATUS.read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_READ", $sformatf("Failed to read MLKEM_STATUS"));
      end else begin
        `uvm_info("REG_READ", $sformatf("MLKEM_STATUS: %0h", data), UVM_HIGH);
      end
      if (status == UVM_IS_OK) begin
        if (data[2])
          `uvm_fatal("MLKEM_ERROR", $sformatf("MLKEM_STATUS.ERROR asserted while waiting for VALID (status=%0h)", data))
        valid = data[1];
      end
    end
    
    // Reading MLKEM_SHARED_KEY register
    foreach (reg_model.MLKEM_SHARED_KEY[j]) begin
      reg_model.MLKEM_SHARED_KEY[j].read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_READ", $sformatf("Failed to read MLKEM_SHARED_KEY[%0d]", j));
      end else begin
        `uvm_info("REG_READ", $sformatf("MLKEM_SHARED_KEY[%0d]: %0h", j, data), UVM_LOW);
      end

      if (data !== shared_key[j]) begin
        `uvm_error("VALIDATION_FAIL", $sformatf("SHARED KEY mismatch at index %0d: Expected %h, Got %h", j, shared_key[j], data));
      end else begin
        `uvm_info("VALIDATION_PASS", $sformatf("SHARED KEY match at index %0d: %h", j, data), UVM_LOW);
      end
    end
    
    data = 'h0000_0008; // Perform zeorization operation
    reg_model.MLKEM_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    if (status != UVM_IS_OK) begin
      `uvm_error("REG_WRITE", $sformatf("Failed to write MLKEM_CTRL"));
    end else begin
      `uvm_info("REG_WRITE", $sformatf("MLKEM_CTRL written with %0h and zeroized", data), UVM_LOW);
    end

endtask

endclass

// pragma uvmf custom external begin
// pragma uvmf custom external end