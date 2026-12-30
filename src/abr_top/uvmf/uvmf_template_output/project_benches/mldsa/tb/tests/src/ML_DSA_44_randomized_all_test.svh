//----------------------------------------------------------------------
// Created with uvmf_gen version 2022.3
//----------------------------------------------------------------------
// pragma uvmf custom header begin
// pragma uvmf custom header end
//----------------------------------------------------------------------
//
// DESCRIPTION: ML-DSA-44 variant of ML_DSA_randomized_all_test. Runs keygen,
//   keygen+sign and verify over random seeds and messages with
//   MLDSA_CTRL.PARAM_SET = 2'b01, checked by the predictor and scoreboard.
//----------------------------------------------------------------------

class ML_DSA_44_randomized_all_test extends test_top;

  `uvm_component_utils(ML_DSA_44_randomized_all_test);

  function new(string name = "", uvm_component parent = null);
    super.new(name, parent);
  endfunction

  virtual function void build_phase(uvm_phase phase);
    mldsa_bench_sequence_base::type_id::set_type_override(ML_DSA_44_randomized_all_sequence::get_type());
    super.build_phase(phase);
  endfunction

  virtual task main_phase(uvm_phase phase);
    ML_DSA_44_randomized_all_sequence seq;
    seq = ML_DSA_44_randomized_all_sequence::type_id::create("ML_DSA_44_randomized_all_sequence");
    seq.start(null);
  endtask

endclass

// pragma uvmf custom external begin
// pragma uvmf custom external end
