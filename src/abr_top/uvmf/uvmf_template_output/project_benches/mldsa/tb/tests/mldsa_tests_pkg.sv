//----------------------------------------------------------------------
// Created with uvmf_gen version 2022.3
//----------------------------------------------------------------------
// pragma uvmf custom header begin
// pragma uvmf custom header end
//----------------------------------------------------------------------
//----------------------------------------------------------------------
//
// DESCRIPTION: This package contains all tests currently written for
//     the simulation project.  Once compiled, any test can be selected
//     from the vsim command line using +UVM_TESTNAME=yourTestNameHere
//
// CONTAINS:
//     -<test_top>
//     -<example_derived_test>
//
//----------------------------------------------------------------------
//----------------------------------------------------------------------
//

package mldsa_tests_pkg;

   import uvm_pkg::*;
   import uvmf_base_pkg::*;
   import mldsa_parameters_pkg::*;
   import mldsa_env_pkg::*;
   import mldsa_sequences_pkg::*;
   import qvip_ahb_lite_slave_pkg::*;
   import QUESTA_MVC::*;
   import qvip_utils_pkg::*;
   import mvc_pkg::*;
   import mgc_ahb_v2_0_pkg::*;


   `include "uvm_macros.svh"

  // pragma uvmf custom package_imports_additional begin 
  // pragma uvmf custom package_imports_additional end

   `include "src/test_top.svh"
   `include "src/register_test.svh"
   `include "src/example_derived_test.svh"
   `include "src/ML_DSA_randomized_reset_test.svh"
   `include "src/ML_DSA_randomized_key_gen_test.svh"
   `include "src/ML_DSA_randomized_zeroize_test.svh"
   `include "src/ML_DSA_randomized_early_run_test.svh"
   `include "src/ML_DSA_randomized_key_gen_and_sign_test.svh"
   `include "src/ML_DSA_randomized_sign_gen_test.svh"
   `include "src/ML_DSA_keygen_KATs_test.svh"
   `include "src/ML_DSA_44_keygen_KATs_test.svh"
   `include "src/ML_DSA_65_keygen_KATs_test.svh"
   `include "src/ML_DSA_keygen_signing_KATs_test.svh"
   `include "src/ML_DSA_verif_KATs_test.svh"
   `include "src/ML_DSA_verif_KATs_stream_msg_test.svh"
   `include "src/ML_DSA_randomized_verif_test.svh"
   `include "src/ML_DSA_randomized_verif_fail_test.svh"
   `include "src/ML_DSA_randomized_two_verif_on_fail_test.svh"
   `include "src/ML_DSA_randomized_h_decode_fail_test.svh"
   `include "src/ML_DSA_randomized_all_test.svh"
   `include "src/ML_DSA_44_randomized_all_test.svh"
   `include "src/ML_DSA_65_randomized_all_test.svh"
   `include "src/ML_DSA_randomized_KeySign_stream_msg_test.svh"
   `include "src/ML_DSA_randomized_verif_stream_msg_test.svh"
   `include "src/ML_DSA_randomized_zeroize_stream_msg_test.svh"
   `include "src/ML_DSA_externalmu_KATs_test.svh"
   `include "src/ML_DSA_externalmu_ACVP_KATs_test.svh"
   `include "src/ML_DSA_65_externalmu_ACVP_KATs_test.svh"
   `include "src/ML_DSA_44_externalmu_ACVP_KATs_test.svh"
   `include "src/ML_DSA_ACVP_rejection_KATs_test.svh"
   `include "src/ML_DSA_44_keygen_signing_KATs_test.svh"
   `include "src/ML_DSA_65_keygen_signing_KATs_test.svh"
   `include "src/ML_DSA_44_randomized_kg_sign_verify_test.svh"
   `include "src/ML_DSA_65_randomized_kg_sign_verify_test.svh"
   `include "src/ML_DSA_87_randomized_kg_sign_verify_test.svh"
   `include "src/ML_DSA_44_sig_zeroize_test.svh"
   `include "src/ML_DSA_MLKEM_param_set_mix_test.svh"
   `include "src/ML_DSA_MLKEM_param_set_reselect_test.svh"
   `include "src/ML_DSA_MLKEM_param_set_error_test.svh"
   `include "src/ML_KEM_keygen_KATs_test.svh"
   `include "src/ML_KEM_512_keygen_KATs_test.svh"
   `include "src/ML_KEM_512_kg_encaps_decaps_test.svh"
   `include "src/ML_KEM_1024_kg_encaps_decaps_test.svh"
   `include "src/ML_KEM_768_kg_encaps_decaps_test.svh"
   `include "src/ML_KEM_512_encaps_decaps_KATs_test.svh"
   `include "src/ML_KEM_768_encaps_decaps_KATs_test.svh"
   `include "src/ML_KEM_768_keygen_KATs_test.svh"
   `include "src/ML_KEM_encaps_KATs_test.svh"
   `include "src/ML_KEM_decaps_KATs_test.svh"
   `include "src/ML_KEM_keygen_decaps_self_check_test.svh"
   `include "src/ML_KEM_randomized_keygen_test.svh"
   `include "src/ML_KEM_randomized_encap_test.svh"
   `include "src/ML_KEM_randomized_encap_input_fail_test.svh"
   `include "src/ML_KEM_randomized_decap_test.svh"
   `include "src/ML_KEM_randomized_decap_input_fail_test.svh"
   `include "src/ML_KEM_randomized_keygen_decap_test.svh"
   `include "src/ML_KEM_randomized_all_test.svh"
   `include "src/ML_KEM_decaps_reject_test.svh"
   `include "src/ML_KEM_cbd_zeroize_test.svh"
   `include "src/ML_KEM_overwrite_test.svh"

  // pragma uvmf custom package_item_additional begin
  // UVMF_CHANGE_ME : When adding new tests to the src directory
  //    be sure to add the test file here so that it will be
  //    compiled as part of the test package.  Be sure to place
  //    the new test after any base tests of the new test.
  // pragma uvmf custom package_item_additional end

endpackage

// pragma uvmf custom external begin
// pragma uvmf custom external end

