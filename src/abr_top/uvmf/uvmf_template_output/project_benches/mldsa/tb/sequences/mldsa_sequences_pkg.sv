//----------------------------------------------------------------------
// Created with uvmf_gen version 2022.3
//----------------------------------------------------------------------
// pragma uvmf custom header begin
// pragma uvmf custom header end
//----------------------------------------------------------------------
//----------------------------------------------------------------------
//
// DESCRIPTION: This package includes all high level sequence classes used 
//     in the environment.  These include utility sequences and top
//     level sequences.
//
// CONTAINS:
//     -<mldsa_sequence_base>
//     -<example_derived_test_sequence>
//
//----------------------------------------------------------------------
//
//----------------------------------------------------------------------
//

package mldsa_sequences_pkg;
  import uvm_pkg::*;
  import uvmf_base_pkg::*;
  import mvc_pkg::*;
  import mgc_ahb_v2_0_pkg::*;
  import mldsa_parameters_pkg::*;
  import mldsa_env_pkg::*;
  import qvip_ahb_lite_slave_params_pkg::*;
  import mldsa_reg_model_top_pkg::*;
  `include "uvm_macros.svh"

  // pragma uvmf custom package_imports_additional begin
  // pragma uvmf custom package_imports_additional end

  `include "src/mldsa_bench_sequence_base.svh"
  `include "src/register_test_sequence.svh"
  `include "src/example_derived_test_sequence.svh"
  `include "src/ML_DSA_randomized_reset_sequence.svh"
  `include "src/ML_DSA_randomized_key_gen_sequence.svh"
  `include "src/ML_DSA_randomized_key_gen_and_sign_sequence.svh"
  `include "src/ML_DSA_randomized_early_run_sequence.svh"
  `include "src/ML_DSA_randomized_zeroize_sequence.svh"
  `include "src/ML_DSA_randomized_sign_gen_sequence.svh"
  `include "src/ML_DSA_randomized_verif_sequence.svh"
  `include "src/ML_DSA_randomized_verif_fail_sequence.svh"
  `include "src/ML_DSA_randomized_two_verif_on_fail_sequence.svh"
  `include "src/ML_DSA_randomized_h_decode_fail_sequence.svh"
  `include "src/ML_DSA_randomized_all_sequence.svh"
  `include "src/ML_DSA_44_randomized_all_sequence.svh"
  `include "src/ML_DSA_65_randomized_all_sequence.svh"
  `include "src/ML_DSA_keygen_KATs_sequence.svh"
  `include "src/ML_DSA_44_keygen_KATs_sequence.svh"
  `include "src/ML_DSA_65_keygen_KATs_sequence.svh"
  `include "src/ML_DSA_keygen_signing_KATs_sequence.svh"
  `include "src/ML_DSA_verif_KATs_sequence.svh"
  `include "src/ML_DSA_verif_KATs_stream_msg_sequence.svh"
  `include "src/ML_DSA_randomized_KeySign_stream_msg_sequence.svh"
  `include "src/ML_DSA_randomized_verif_stream_msg_sequence.svh"
  `include "src/ML_DSA_randomized_zeroize_stream_msg_sequence.svh"
  `include "src/ML_DSA_externalmu_KATs_sequence.svh"
  `include "src/ML_DSA_externalmu_ACVP_KATs_sequence.svh"
  `include "src/ML_DSA_65_externalmu_ACVP_KATs_sequence.svh"
  `include "src/ML_DSA_44_externalmu_ACVP_KATs_sequence.svh"
  `include "src/ML_DSA_ACVP_rejection_KATs_sequence.svh"
  `include "src/ML_DSA_44_keygen_signing_KATs_sequence.svh"
  `include "src/ML_DSA_65_keygen_signing_KATs_sequence.svh"
  `include "src/ML_DSA_randomized_kg_sign_verify_base_sequence.svh"
  `include "src/ML_DSA_44_randomized_kg_sign_verify_sequence.svh"
  `include "src/ML_DSA_65_randomized_kg_sign_verify_sequence.svh"
  `include "src/ML_DSA_87_randomized_kg_sign_verify_sequence.svh"
  `include "src/ML_DSA_44_sig_zeroize_sequence.svh"
  `include "src/ML_DSA_MLKEM_param_set_mix_sequence.svh"
  `include "src/ML_DSA_MLKEM_param_set_reselect_sequence.svh"
  `include "src/ML_DSA_MLKEM_param_set_error_sequence.svh"
  `include "src/ML_KEM_keygen_KATs_sequence.svh"
  `include "src/ML_KEM_512_keygen_KATs_sequence.svh"
  `include "src/ML_KEM_512_kg_encaps_decaps_sequence.svh"
  `include "src/ML_KEM_1024_kg_encaps_decaps_sequence.svh"
  `include "src/ML_KEM_768_kg_encaps_decaps_sequence.svh"
  `include "src/ML_KEM_512_encaps_decaps_KATs_sequence.svh"
  `include "src/ML_KEM_768_encaps_decaps_KATs_sequence.svh"
  `include "src/ML_KEM_768_keygen_KATs_sequence.svh"
  `include "src/ML_KEM_encaps_KATs_sequence.svh"
  `include "src/ML_KEM_decaps_KATs_sequence.svh"
  `include "src/ML_KEM_keygen_decaps_self_check_sequence.svh"
  `include "src/ML_KEM_base_sequence.svh"
  `include "src/ML_KEM_randomized_keygen_sequence.svh"
  `include "src/ML_KEM_randomized_encap_sequence.svh"
  `include "src/ML_KEM_randomized_encap_input_fail_sequence.svh"
  `include "src/ML_KEM_randomized_decap_sequence.svh"
  `include "src/ML_KEM_randomized_decap_input_fail_sequence.svh"
  `include "src/ML_KEM_randomized_keygen_decap_sequence.svh"
  `include "src/ML_KEM_randomized_all_sequence.svh"
  `include "src/ML_KEM_decaps_reject_sequence.svh"
  `include "src/ML_KEM_cbd_zeroize_sequence.svh"
  `include "src/ML_KEM_overwrite_sequence.svh"

  // pragma uvmf custom package_item_additional begin
  // UVMF_CHANGE_ME : When adding new sequences to the src directory
  //    be sure to add the sequence file here so that it will be
  //    compiled as part of the sequence package.  Be sure to place
  //    the new sequence after any base sequences of the new sequence.
  // pragma uvmf custom package_item_additional end

endpackage

// pragma uvmf custom external begin
// pragma uvmf custom external end

