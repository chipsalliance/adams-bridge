//----------------------------------------------------------------------
// Created with uvmf_gen version 2022.3
//----------------------------------------------------------------------
// pragma uvmf custom header begin
// pragma uvmf custom header end
//----------------------------------------------------------------------
//
//----------------------------------------------------------------------
//                                          
// DESCRIPTION: This file contains the top level sequence used in  example_derived_test.
// It is an example of a sequence that is extended from %(benchName)_bench_sequence_base
// and can override %(benchName)_bench_sequence_base.
//
//----------------------------------------------------------------------
//----------------------------------------------------------------------
//

class ML_DSA_randomized_all_sequence extends mldsa_bench_sequence_base;

  `uvm_object_utils(ML_DSA_randomized_all_sequence);

    
    bit ready;
    bit valid;
    string output_file;
    string input_file;
    int fd;
    string line;
    int value;
    // Create a queue to hold the tasks in a randomized order
    int order_array[3] = '{0, 1, 2}; // 0: keygen_sequence, 1: keygen_and_signing_sequence, 2: verification_sequence

    // Parameter set under test. The defaults select ML-DSA-87, the
    // MLDSA_CTRL.PARAM_SET reset value; ML_DSA_44/65_randomized_all_sequence
    // override them. Key and signature lengths follow FIPS 204 Table 2.
    string     ps_name       = "ML-DSA-87";
    bit [31:0] ps_ctrl       = 32'h0000_0000; // MLDSA_CTRL.PARAM_SET shifted into place
    string     ref_cmd       = "test_dilithium5";
    int        pk_dwords     = 648;
    int        sk_dwords     = 1224;
    int        sig_bytes     = 4627;
    int        ctilde_dwords = 16;

  function new(string name = "");
    super.new(name);
  endfunction

  function int sig_dwords();
    return (sig_bytes + 3) / 4;
  endfunction

  // Reads the signature line of a reference signing output; the last dword is
  // partial when the signature length is not a multiple of four bytes.
  function void read_signature(int fd);
    int rem_bytes = sig_bytes % 4;
    read_line(fd, sig_dwords(), SIG);
    if (rem_bytes != 0) SIG[sig_dwords()-1] = SIG[sig_dwords()-1] >> (8 * (4 - rem_bytes));
  endfunction

  // Runs the C reference built for the selected set. Its output file is
  // deleted first, so a launch that fails cannot leave the result of an
  // earlier operation to be read back as this one's.
  function void run_ref(string args, string out_file);
    int rc;
    void'($system({"rm -f ", out_file}));
    rc = $system($sformatf("./%s %s", ref_cmd, args));
    if (rc != 0) begin
      `uvm_error("REF_MODEL", $sformatf("./%s %s exited with status %0d", ref_cmd, args, rc))
    end
  endfunction

  // Selects the parameter set before the verify inputs are written: the
  // MLDSA_SIGNATURE layout depends on it. ML-DSA-87 is the reset value.
  task write_param_set();
    if (ps_ctrl == 0) return;
    data = ps_ctrl;
    reg_model.MLDSA_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
    if (status != UVM_IS_OK) begin
      `uvm_error("REG_WRITE", $sformatf("Failed to write MLDSA_CTRL"));
    end else begin
      `uvm_info("REG_WRITE", $sformatf("MLDSA_CTRL written with %0h to select %s", data, ps_name), UVM_LOW);
    end
  endtask

  virtual task body();
    `uvm_info("ALL_SEQ", $sformatf("Parameter set is %s", ps_name), UVM_LOW);
    reg_model.reset();

    #400;


    if (reg_model.default_map == null) begin
      `uvm_fatal("MAP_ERROR", "mldsa_uvm_rm.default_map map is not initialized");
    end else begin
      `uvm_info("MAP_INIT", "mldsa_uvm_rm.default_map is initialized", UVM_LOW);
    end

    
    // Shuffle the array to randomize the order
    order_array.shuffle();
    `uvm_info("ALL_SEQ", $sformatf("shuffled order is = %p", order_array), UVM_LOW);


    // Execute tasks in the randomized order
    foreach (order_array[i]) begin
      case (order_array[i])
        0: keygen_sequence();
        1: keygen_and_signing_sequence();
        2: verification_sequence();
      endcase
    end

  endtask

    task verification_sequence();
      bit [31:0] exp_vres [];
      output_file = "./keygen_input_for_test.hex";
      input_file = "./keygen_output_for_test.hex";
      data =0;
      ready =0;
      valid = 0;


      // ---------------------------------------------------------
      //                    VERIFICATION TEST
      // ---------------------------------------------------------

      while(!ready) begin
        reg_model.MLDSA_STATUS.read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
        if (status != UVM_IS_OK) begin
          `uvm_error("REG_READ", $sformatf("Failed to read MLDSA_STATUS"));
        end else begin
          `uvm_info("REG_READ", $sformatf("MLDSA_STATUS: %0h", data), UVM_HIGH);
        end
        ready = data[0];
      end

      //=========================================================

      // Open the file for writing
      fd = $fopen(output_file, "w");
      if (fd == 0) begin
          `uvm_error("FILE_OPEN", $sformatf("Failed to open file: %s", output_file))
          return;
      end
      // Generate a random SEED array
      foreach (SEED[i]) begin
        if (!this.randomize(data)) begin
          `uvm_error("RANDOMIZE_FAIL", "Failed to randomize SEED data");
        end
        SEED[i] = data;
      end
      // Write the KeyGen command and the SEED array to the file
      $fwrite(fd, "%02X\n", 0); // KeyGen command
      write_file(fd, 32/4, SEED); // Write 32-byte SEED to the file
      $fclose(fd);
      // Execute the key generation process
      run_ref("keygen_input_for_test.hex keygen_output_for_test.hex", input_file);

      // Open the generated file for reading
      fd = $fopen(input_file, "r");
      if (fd == 0) begin
          `uvm_error("PRED", $sformatf("Failed to open input_file: %s", input_file));
          return;
      end
      // Skip the two lines (KeyGen command and PK in output)
      void'($fgets(line, fd));
      void'($sscanf(line, "%02x\n", value));
      read_line(fd, pk_dwords, PK); // Read the Public Key from the file
      // Read the secret key (SK) from the file into the SK array
      read_line(fd, sk_dwords, SK);
      $fclose(fd);

      write_param_set();

      // Writing the PK into the MLDSA_PUBKEY register array
      for (int i = 0; i < pk_dwords; i++) begin
          reg_model.MLDSA_PUBKEY.m_mem.write(status, i, PK[i], UVM_FRONTDOOR, reg_model.default_map, this);
          if (status != UVM_IS_OK) begin
              `uvm_error("REG_WRITE", $sformatf("Failed to write MLDSA_PUBKEY[%0d]", i));
          end else begin
              `uvm_info("REG_WRITE", $sformatf("MLDSA_PUBKEY[%0d] written with %0h", i, PK[i]), UVM_LOW);
          end
      end

      //=========================================================
      output_file = "./signing_input_for_test.hex";
      input_file  = "./signing_ouput_for_test.hex";
      // Open the file for writing
      fd = $fopen(output_file, "w");
      if (fd == 0) begin
        `uvm_error("FILE_OPEN", $sformatf("Failed to open file: %s", output_file))
        return;
      end
      $fwrite(fd, "%02X\n", 1); // Signature generation cmd
      // Generate a random SEED array
      foreach (MSG[i]) begin
        if (!this.randomize(data)) begin
          `uvm_error("RANDOMIZE_FAIL", "Failed to randomize MSG data");
        end
        MSG[i] = data;
      end
      write_file(fd, 16, MSG); // Write 64-byte Message to the file
      write_file(fd, sk_dwords, SK); // Write the Secret Key to the file
      $fclose(fd);
      run_ref("signing_input_for_test.hex signing_ouput_for_test.hex", input_file);
      // Open the file for reading
      fd = $fopen(input_file, "r");
      if (fd == 0) begin
        `uvm_error("PRED", $sformatf("Failed to open input_file: %s", input_file));
        return;
      end
      else begin
        // Skip the first line
        void'($fgets(line, fd)); // Read a line from the file
        void'($sscanf(line, "%02x\n", value));
      end
      // Skip the second line
      void'($fgets(line, fd)); // Read a line from the file
      void'($sscanf(line, "%08x\n", value));
      read_signature(fd);
      $fclose(fd);

      // Writing MLDSA_MSG register
      foreach (reg_model.MLDSA_MSG[i]) begin
        reg_model.MLDSA_MSG[i].write(status, MSG[i], UVM_FRONTDOOR, reg_model.default_map, this);
        if (status != UVM_IS_OK) begin
          `uvm_error("REG_WRITE", $sformatf("Failed to write MLDSA_MSG[%0d]", i));
        end else begin
          `uvm_info("REG_WRITE", $sformatf("MLDSA_MSG[%0d] written with %0h", i, MSG[i]), UVM_LOW);
        end
      end

      // Writing the SIGNATURE into the MLDSA_SIGNATURE register array
      for (int i = 0; i < sig_dwords(); i++) begin
        reg_model.MLDSA_SIGNATURE.m_mem.write(status, i, SIG[i], UVM_FRONTDOOR, reg_model.default_map, this);
        if (status != UVM_IS_OK) begin
            `uvm_error("REG_WRITE", $sformatf("Failed to write MLDSA_SIGNATURE[%0d]", i));
        end else begin
            `uvm_info("REG_WRITE", $sformatf("MLDSA_SIGNATURE[%0d] written with %0h", i, SIG[i]), UVM_LOW);
        end
      end

      //=========================================================



      data = 'h0000_0003 | ps_ctrl; // verify singature
      reg_model.MLDSA_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_WRITE", $sformatf("Failed to write MLDSA_CTRL"));
      end else begin
        `uvm_info("REG_WRITE", $sformatf("MLDSA_CTRL written with %0h", data), UVM_LOW);
      end

      while(!valid) begin
        reg_model.MLDSA_STATUS.read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
        if (status != UVM_IS_OK) begin
          `uvm_error("REG_READ", $sformatf("Failed to read MLDSA_STATUS"));
        end else begin
          `uvm_info("REG_READ", $sformatf("MLDSA_STATUS: %0h", data), UVM_HIGH);
        end
        valid = data[1];
      end

      // Reading MLDSA_VERIFY_RES register
      foreach (reg_model.MLDSA_VERIFY_RES[i]) begin
        reg_model.MLDSA_VERIFY_RES[i].read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
        if (status != UVM_IS_OK) begin
          `uvm_error("REG_READ", $sformatf("Failed to read MLDSA_VERIFY_RES[%0d]", i));
        end else begin
          `uvm_info("REG_READ", $sformatf("MLDSA_VERIFY_RES[%0d]: %0h", i, data), UVM_LOW);
        end
      end

      // Validate the explicit hardware verification result against c~,
      // zero extended to the 16 dword MLDSA_VERIFY_RES
      exp_vres = new[16];
      foreach (exp_vres[j]) exp_vres[j] = (j < ctilde_dwords) ? SIG[j] : 32'h0;
      check_verify_pass_ref(1, exp_vres);

      data = 'h0000_0008; // Perform zeorization operation
      reg_model.MLDSA_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_WRITE", $sformatf("Failed to write MLDSA_CTRL"));
      end else begin
        `uvm_info("REG_WRITE", $sformatf("MLDSA_CTRL written with %0h and zeroized", data), UVM_LOW);
      end
    endtask

    task keygen_sequence();
      data =0;
      ready =0;
      valid = 0;


      if (reg_model.default_map == null) begin
        `uvm_fatal("MAP_ERROR", "mldsa_uvm_rm.default_map map is not initialized");
      end else begin
        `uvm_info("MAP_INIT", "mldsa_uvm_rm.default_map is initialized", UVM_LOW);
      end

      // ---------------------------------------------------------
      //                    KEYGEN TEST
      // ---------------------------------------------------------


      while(!ready) begin
        reg_model.MLDSA_STATUS.read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
        if (status != UVM_IS_OK) begin
          `uvm_error("REG_READ", $sformatf("Failed to read MLDSA_STATUS"));
        end else begin
          `uvm_info("REG_READ", $sformatf("MLDSA_STATUS: %0h", data), UVM_HIGH);
        end
        ready = data[0];
      end

      // Writing MLDSA_SEED register
      foreach (reg_model.MLDSA_SEED[i]) begin
        // Randomize the data before writing
        if (!this.randomize(data)) begin
            `uvm_error("RANDOMIZE_FAIL", "Failed to randomize MLDSA_SEED data");
        end

        reg_model.MLDSA_SEED[i].write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
        
        if (status != UVM_IS_OK) begin
          `uvm_error("REG_WRITE", $sformatf("Failed to write MLDSA_SEED[%0d]", i));
        end else begin
          `uvm_info("REG_WRITE", $sformatf("MLDSA_SEED[%0d] written with %0h", i, data), UVM_LOW);
        end
      end

      data = 'h0000_0001 | ps_ctrl; // generate keys
      reg_model.MLDSA_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_WRITE", $sformatf("Failed to write MLDSA_CTRL"));
      end else begin
        `uvm_info("REG_WRITE", $sformatf("MLDSA_CTRL written with %0h", data), UVM_LOW);
      end

      while(!valid) begin
        reg_model.MLDSA_STATUS.read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
        if (status != UVM_IS_OK) begin
          `uvm_error("REG_READ", $sformatf("Failed to read MLDSA_STATUS"));
        end else begin
          `uvm_info("REG_READ", $sformatf("MLDSA_STATUS: %0h", data), UVM_HIGH);
        end
        valid = data[1];
      end

      // Reading MLDSA_PUBKEY register
      for(int i = 0; i < reg_model.MLDSA_PUBKEY.m_mem.get_size(); i++) begin
        reg_model.MLDSA_PUBKEY.m_mem.read(status, i, data, UVM_FRONTDOOR, reg_model.default_map, this);
        if (status != UVM_IS_OK) begin
          `uvm_error("REG_READ", $sformatf("Failed to read MLDSA_PUBKEY[%0d]", i));
        end else begin
          `uvm_info("REG_READ", $sformatf("MLDSA_PUBKEY[%0d]: %0h", i, data), UVM_LOW);
        end
      end

      // Reading MLDSA_PRIVKEY_OUT register
      for(int i = 0; i < reg_model.MLDSA_PRIVKEY_OUT.m_mem.get_size(); i++) begin
        reg_model.MLDSA_PRIVKEY_OUT.m_mem.read(status, i, data, UVM_FRONTDOOR, reg_model.default_map, this);
        if (status != UVM_IS_OK) begin
          `uvm_error("REG_READ", $sformatf("Failed to read MLDSA_PRIVKEY_OUT[%0d]", i));
        end else begin
          `uvm_info("REG_READ", $sformatf("MLDSA_PRIVKEY_OUT[%0d]: %0h", i, data), UVM_LOW);
        end
      end
      data = 'h0000_0008; // Perform zeorization operation
      reg_model.MLDSA_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_WRITE", $sformatf("Failed to write MLDSA_CTRL"));
      end else begin
        `uvm_info("REG_WRITE", $sformatf("MLDSA_CTRL written with %0h and zeroized", data), UVM_LOW);
      end
      // ---------------------------------------------------------
      //              KEYGEN TEST IS DONE
      // ---------------------------------------------------------
    endtask

    task keygen_and_signing_sequence();
      
      output_file = "./keygen_input_for_test.hex";
      input_file = "./keygen_output_for_test.hex";
      data =0;
      ready =0;
      valid = 0;


      if (reg_model.default_map == null) begin
        `uvm_fatal("MAP_ERROR", "mldsa_uvm_rm.default_map map is not initialized");
      end else begin
        `uvm_info("MAP_INIT", "mldsa_uvm_rm.default_map is initialized", UVM_LOW);
      end

      //PRE test set up

      // Open the file for writing
      fd = $fopen(output_file, "w");
      if (fd == 0) begin
          `uvm_error("FILE_OPEN", $sformatf("Failed to open file: %s", output_file))
          return;
      end
      // Generate a random SEED array
      foreach (SEED[i]) begin
        if (!this.randomize(data)) begin
          `uvm_error("RANDOMIZE_FAIL", "Failed to randomize SEED data");
        end
        SEED[i] = data;
      end
      // Write the KeyGen command and the SEED array to the file
      $fwrite(fd, "%02X\n", 0); // KeyGen command
      write_file(fd, 32/4, SEED); // Write 32-byte SEED to the file
      $fclose(fd);
      // Execute the key generation process
      // $system("pwd");
      run_ref("keygen_input_for_test.hex keygen_output_for_test.hex", input_file);

      // Open the generated file for reading
      fd = $fopen(input_file, "r");
      if (fd == 0) begin
          `uvm_error("PRED", $sformatf("Failed to open input_file: %s", input_file));
          return;
      end
      // Skip the two lines (KeyGen command and PK in output)
      void'($fgets(line, fd));
      void'($sscanf(line, "%02x\n", value));
      read_line(fd, pk_dwords, PK); // Read the Public Key from the file
      // Read the secret key (SK) from the file into the SK array
      read_line(fd, sk_dwords, SK);
      $fclose(fd);

      // ---------------------------------------------------------
      //                    KEYGEN + SIGNING TEST
      // ---------------------------------------------------------
      while(!ready) begin
        reg_model.MLDSA_STATUS.read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
        if (status != UVM_IS_OK) begin
          `uvm_error("REG_READ", $sformatf("Failed to read MLDSA_STATUS"));
        end else begin
          `uvm_info("REG_READ", $sformatf("MLDSA_STATUS: %0h", data), UVM_HIGH);
        end
        ready = data[0];
      end

      // Writing MLDSA_SEED register
      foreach (reg_model.MLDSA_SEED[i]) begin
        reg_model.MLDSA_SEED[i].write(status, SEED[i], UVM_FRONTDOOR, reg_model.default_map, this);
        
        if (status != UVM_IS_OK) begin
          `uvm_error("REG_WRITE", $sformatf("Failed to write MLDSA_SEED[%0d]", i));
        end else begin
          `uvm_info("REG_WRITE", $sformatf("MLDSA_SEED[%0d] written with %0h", i, SEED[i]), UVM_LOW);
        end
      end

      // Writing MLDSA_MSG register
      foreach (reg_model.MLDSA_MSG[i]) begin
        // Randomize the data before writing
        if (!this.randomize(data)) begin
            `uvm_error("RANDOMIZE_FAIL", "Failed to randomize MLDSA_MSG data");
        end
        reg_model.MLDSA_MSG[i].write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
        if (status != UVM_IS_OK) begin
          `uvm_error("REG_WRITE", $sformatf("Failed to write MLDSA_MSG[%0d]", i));
        end else begin
          `uvm_info("REG_WRITE", $sformatf("MLDSA_MSG[%0d] written with %0h", i, data), UVM_LOW);
        end
      end

      // Writing MLDSA_SIGN_RND register
      foreach (reg_model.MLDSA_SIGN_RND[i]) begin
        data = 'h0000_0000; // example data
        reg_model.MLDSA_SIGN_RND[i].write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
        if (status != UVM_IS_OK) begin
          `uvm_error("REG_WRITE", $sformatf("Failed to write MLDSA_SIGN_RND[%0d]", i));
        end else begin
          `uvm_info("REG_WRITE", $sformatf("MLDSA_SIGN_RND[%0d] written with %0h", i, data), UVM_LOW);
        end
      end

      data = 'h0000_0004 | ps_ctrl; // Perform signing operation
      reg_model.MLDSA_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_WRITE", $sformatf("Failed to write MLDSA_CTRL"));
      end else begin
        `uvm_info("REG_WRITE", $sformatf("MLDSA_CTRL written with %0h", data), UVM_LOW);
      end

      while(!valid) begin
        reg_model.MLDSA_STATUS.read(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
        if (status != UVM_IS_OK) begin
          `uvm_error("REG_READ", $sformatf("Failed to read MLDSA_STATUS"));
        end else begin
          `uvm_info("REG_READ", $sformatf("MLDSA_STATUS: %0h", data), UVM_HIGH);
        end
        valid = data[1];
      end

      // Reading MLDSA_PUBKEY register
      for(int i = 0; i < reg_model.MLDSA_PUBKEY.m_mem.get_size(); i++) begin
        reg_model.MLDSA_PUBKEY.m_mem.read(status, i, data, UVM_FRONTDOOR, reg_model.default_map, this);
        if (status != UVM_IS_OK) begin
          `uvm_error("REG_READ", $sformatf("Failed to read MLDSA_PUBKEY[%0d]", i));
        end else begin
          `uvm_info("REG_READ", $sformatf("MLDSA_PUBKEY[%0d]: %0h", i, data), UVM_LOW);
        end
      end

      // Reading MLDSA_SIGNATURE register
      for(int i = 0; i < reg_model.MLDSA_SIGNATURE.m_mem.get_size(); i++) begin
        reg_model.MLDSA_SIGNATURE.m_mem.read(status, i, data, UVM_FRONTDOOR, reg_model.default_map, this);
        if (status != UVM_IS_OK) begin
          `uvm_error("REG_READ", $sformatf("Failed to read MLDSA_SIGNATURE[%0d]", i));
        end else begin
          `uvm_info("REG_READ", $sformatf("MLDSA_SIGNATURE[%0d]: %0h", i, data), UVM_LOW);
        end
      end

      data = 'h0000_0008; // Perform zeorization operation
      reg_model.MLDSA_CTRL.write(status, data, UVM_FRONTDOOR, reg_model.default_map, this);
      if (status != UVM_IS_OK) begin
        `uvm_error("REG_WRITE", $sformatf("Failed to write MLDSA_CTRL"));
      end else begin
        `uvm_info("REG_WRITE", $sformatf("MLDSA_CTRL written with %0h and zeroized", data), UVM_LOW);
      end

      // ---------------------------------------------------------
      //              KEYGEN  and SIGNING TEST IS DONE
      // ---------------------------------------------------------


    endtask



  endclass




// pragma uvmf custom external begin
// pragma uvmf custom external end



