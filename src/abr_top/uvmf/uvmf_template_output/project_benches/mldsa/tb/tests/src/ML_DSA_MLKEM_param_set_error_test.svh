//----------------------------------------------------------------------
// Created with uvmf_gen version 2022.3
//----------------------------------------------------------------------
//
//----------------------------------------------------------------------
// DESCRIPTION: Reserved PARAM_SET encoding test.
//   Every ML-DSA and ML-KEM command issued with PARAM_SET = 2'b11 must set
//   STATUS.ERROR without running, and only a zeroize may clear it. A reserved
//   write without a command must be ignored: the set selected before it keeps
//   laying out the apertures for an ML-DSA-44 verify and ML-KEM-512
//   encaps/decaps, whose results must match references taken without it.
//----------------------------------------------------------------------

class ML_DSA_MLKEM_param_set_error_test extends test_top;

  `uvm_component_utils(ML_DSA_MLKEM_param_set_error_test);

  bit disable_scrboard_from_test;
  bit disable_pred_from_test;

  function new(string name = "", uvm_component parent = null);
    super.new(name, parent);
  endfunction

  virtual function void build_phase(uvm_phase phase);
    mldsa_bench_sequence_base::type_id::set_type_override(ML_DSA_MLKEM_param_set_error_sequence::get_type());
    super.build_phase(phase);

    disable_scrboard_from_test = 1;
    disable_pred_from_test = 1;

    uvm_config_db#(bit)::set(null, "*", "disable_scrboard_from_test", disable_scrboard_from_test);
    uvm_config_db#(bit)::set(null, "*", "disable_pred_from_test", disable_pred_from_test);

  endfunction

  virtual task main_phase(uvm_phase phase);
    ML_DSA_MLKEM_param_set_error_sequence seq;
    seq = ML_DSA_MLKEM_param_set_error_sequence::type_id::create("seq");
    seq.start(null);
  endtask

endclass

// pragma uvmf custom external begin
// pragma uvmf custom external end
