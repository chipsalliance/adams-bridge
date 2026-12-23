// SPDX-License-Identifier: Apache-2.0
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
// http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.
//
//======================================================================
//
// abr_mlkem_mask_tb_pkg.sv
// --------
// Shared reference functions and run-control for the ML-KEM masking gadget
// testbenches. The references are written directly from FIPS 203 and do not
// reuse any RTL helper (in particular not abr_mlkem_interval_bounds).
//
// Run controls (plusargs). Each negative control below must turn a passing
// run into a failing one:
//   +MUTATE_EXPECTED  corrupt one expected value in the scoreboard
//   +MUTATE_ACTUAL    corrupt one internal DUT share register for one cycle
//   +DROP_OUTPUT      suppress one output-valid strobe
//   +INJECT_X         drive X on one input share for one valid cycle
//   +INJECT_X +NO_ASSERT
//                     the same with all SVA disabled ($assertoff), so that the
//                     injected X must be caught by the scoreboard alone.
//                     +NO_ASSERT on its own is not a negative control.
//   +SEED=<n>         random seed
//   +DUMP=<file>      per-cycle register trace for the Python model cross-check
//                     (handled by each testbench; +DUMP_CYCLES=<n> bounds it)
//
// Every testbench prints exactly one "TB_RESULT <name> PASS|FAIL" line; a
// final block reports FAIL if the simulation ends before finish_test().
//
//======================================================================

package abr_mlkem_mask_tb_pkg;

  localparam int Q = 3329;

  function automatic int modq(input longint x);
    longint r;
    r = x % Q;
    if (r < 0) r += Q;
    return int'(r);
  endfunction

  // FIPS 203 (4.7): Compress_d(x) = round((2^d / q) * x) mod 2^d
  //               = floor((2^(d+1) * x + q) / (2q)) mod 2^d
  function automatic int compress(input int x, input int d);
    longint n;
    n = (longint'(x) <<< (d + 1)) + Q;
    return int'((n / (2 * Q)) % (longint'(1) <<< d));
  endfunction

  // FIPS 203 (4.8): Decompress_d(y) = round((q / 2^d) * y)
  //               = floor((2 * q * y + 2^d) / 2^(d+1))
  function automatic int decompress(input int y, input int d);
    longint n;
    n = 2 * longint'(Q) * y + (longint'(1) <<< d);
    return int'(n / (longint'(1) <<< (d + 1)));
  endfunction

  // FIPS 203 (Alg. 8) for one coefficient from 2*eta bits b[0..2eta-1].
  function automatic int cbd_ref(input logic [7:0] b, input int eta);
    int x, y;
    x = 0;
    y = 0;
    for (int j = 0; j < eta; j++) begin
      x += b[j];
      y += b[eta + j];
    end
    return modq(x - y);
  endfunction

  class tb_ctrl;
    string name;
    int    errors;
    int    checks;
    int    max_report;
    bit    mutate_expected;
    bit    mutate_actual;
    bit    drop_output;
    bit    inject_x;
    bit    no_assert;
    int    mutate_at;
    int    exp_calls;
    bit    mutated;
    bit    reported;

    function new(string n);
      int seed;
      name            = n;
      errors          = 0;
      checks          = 0;
      max_report      = 20;
      mutate_expected = $test$plusargs("MUTATE_EXPECTED");
      mutate_actual   = $test$plusargs("MUTATE_ACTUAL");
      drop_output     = $test$plusargs("DROP_OUTPUT");
      inject_x        = $test$plusargs("INJECT_X");
      no_assert       = $test$plusargs("NO_ASSERT");
      mutate_at       = 97;
      exp_calls       = 0;
      mutated         = 0;
      reported        = 0;
      if (!$value$plusargs("SEED=%d", seed)) seed = 1;
      process::self().srandom(seed);
      $display("[%s] seed=%0d mutate_expected=%0d mutate_actual=%0d drop_output=%0d inject_x=%0d",
               name, seed, mutate_expected, mutate_actual, drop_output, inject_x);
    endfunction

    // Returns 1 when +NO_ASSERT was given. The caller (the testbench module)
    // must then call $assertoff(0, <tb top>): $assertoff issued from inside
    // this package only applies to the package scope.
    function bit want_assert_off();
      if (no_assert)
        $display("[%s] control: disabling all assertions under the testbench top", name);
      return no_assert;
    endfunction

    // Called once per scoreboard comparison of a DUT result. Returns 1
    // exactly once, at the mutate_at-th call, when +MUTATE_EXPECTED.
    function bit take_expected_mutation();
      exp_calls++;
      if (mutate_expected && !mutated && exp_calls == mutate_at) begin
        mutated = 1;
        $display("[%s] control: corrupting expected value of comparison %0d", name, exp_calls);
        return 1;
      end
      return 0;
    endfunction

    function void check(bit ok, string msg);
      checks++;
      if (!ok) begin
        errors++;
        if (errors <= max_report) $display("[%s] ERROR @%0t: %s", name, $time, msg);
      end
    endfunction

    function void error(string msg);
      errors++;
      if (errors <= max_report) $display("[%s] ERROR @%0t: %s", name, $time, msg);
    endfunction

    function void finish_test(int min_checks);
      reported = 1;
      if (mutate_expected && !mutated) begin
        errors++;
        $display("[%s] ERROR: +MUTATE_EXPECTED requested but never applied", name);
      end
      if (checks < min_checks) begin
        errors++;
        $display("[%s] ERROR: only %0d checks, expected at least %0d", name, checks, min_checks);
      end
      if (errors == 0) begin
        $display("TB_RESULT %s PASS checks=%0d", name, checks);
        $finish;
      end else begin
        $display("TB_RESULT %s FAIL errors=%0d checks=%0d", name, errors, checks);
        $fatal(1, "%s failed", name);
      end
    endfunction

    // Call from a final block.
    function void report_early_end();
      if (!reported) begin
        $display("TB_RESULT %s FAIL terminated before completion errors=%0d checks=%0d",
                 name, errors, checks);
      end
    endfunction
  endclass

endpackage
