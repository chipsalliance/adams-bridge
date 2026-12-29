//----------------------------------------------------------------------
// DESCRIPTION: Runs ML_KEM_cbd_zeroize_sequence: every ML-KEM operation is
// zeroized during one of its CBD sampling ops, then run again to completion.
// In masked builds, encaps and decaps are also zeroized while a shared digest
// is valid.
//----------------------------------------------------------------------

class ML_KEM_cbd_zeroize_test extends test_top;

  `uvm_component_utils(ML_KEM_cbd_zeroize_test);

  bit disable_scrboard_from_test;
  bit disable_pred_from_test;

  function new(string name = "", uvm_component parent = null);
    super.new(name, parent);
  endfunction

  virtual function void build_phase(uvm_phase phase);
    mldsa_bench_sequence_base::type_id::set_type_override(ML_KEM_cbd_zeroize_sequence::get_type());
    super.build_phase(phase);
    disable_scrboard_from_test = 1;
    disable_pred_from_test = 1;
    uvm_config_db#(bit)::set(null, "*", "disable_scrboard_from_test", disable_scrboard_from_test);
    uvm_config_db#(bit)::set(null, "*", "disable_pred_from_test", disable_pred_from_test);
  endfunction

  virtual task main_phase(uvm_phase phase);
    ML_KEM_cbd_zeroize_sequence seq;
    seq = ML_KEM_cbd_zeroize_sequence::type_id::create("ML_KEM_cbd_zeroize_sequence");
    seq.start(null);
  endtask

endclass
