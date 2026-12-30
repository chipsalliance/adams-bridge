//----------------------------------------------------------------------
// Created with uvmf_gen version 2022.3
//----------------------------------------------------------------------
// pragma uvmf custom header begin
// pragma uvmf custom header end
//----------------------------------------------------------------------
//
// DESCRIPTION: ML-DSA-44 variant of ML_DSA_randomized_all_sequence. Runs the
// keygen, keygen+sign and verify flows in random order with
// MLDSA_CTRL.PARAM_SET = 2'b01, using the test_dilithium2 reference model for the
// stimulus and the predictor for the expected results.
//
//----------------------------------------------------------------------

class ML_DSA_44_randomized_all_sequence extends ML_DSA_randomized_all_sequence;

  `uvm_object_utils(ML_DSA_44_randomized_all_sequence);

  function new(string name = "");
    super.new(name);
    ps_name       = "ML-DSA-44";
    ps_ctrl       = 32'h0000_0080;
    ref_cmd       = "test_dilithium2";
    pk_dwords     = 328;
    sk_dwords     = 640;
    sig_bytes     = 2420;
    ctilde_dwords = 8;
  endfunction

endclass

// pragma uvmf custom external begin
// pragma uvmf custom external end
