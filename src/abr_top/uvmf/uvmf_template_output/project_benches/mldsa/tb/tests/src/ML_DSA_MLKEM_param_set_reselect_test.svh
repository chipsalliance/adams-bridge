//----------------------------------------------------------------------
// Created with uvmf_gen version 2022.3
//----------------------------------------------------------------------
//
//----------------------------------------------------------------------
// DESCRIPTION: Parameter set reselection and state carried across zeroize.
//   After a zeroize, PARAM_SET is written to one set and then to another
//   before the ML-DSA-87 VERIFY, ML-KEM-1024 ENCAPS, ML-KEM-1024
//   KEYGEN_DECAPS and ML-KEM-512 ENCAPS aperture writebacks, and ML-DSA
//   KEYGEN runs into and out of ML-DSA-65 (eta = 4). Each result must match
//   the same operation run without the switch.
//----------------------------------------------------------------------

class ML_DSA_MLKEM_param_set_reselect_test extends test_top;

  `uvm_component_utils(ML_DSA_MLKEM_param_set_reselect_test);

  bit disable_scrboard_from_test;
  bit disable_pred_from_test;

  function new(string name = "", uvm_component parent = null);
    super.new(name, parent);
  endfunction

  virtual function void build_phase(uvm_phase phase);
    mldsa_bench_sequence_base::type_id::set_type_override(ML_DSA_MLKEM_param_set_reselect_sequence::get_type());
    super.build_phase(phase);

    disable_scrboard_from_test = 1;
    disable_pred_from_test = 1;

    uvm_config_db#(bit)::set(null, "*", "disable_scrboard_from_test", disable_scrboard_from_test);
    uvm_config_db#(bit)::set(null, "*", "disable_pred_from_test", disable_pred_from_test);

  endfunction

  virtual task main_phase(uvm_phase phase);
    ML_DSA_MLKEM_param_set_reselect_sequence seq;
    seq = ML_DSA_MLKEM_param_set_reselect_sequence::type_id::create("seq");
    seq.start(null);
  endtask

endclass

// pragma uvmf custom external begin
// pragma uvmf custom external end
