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


`timescale 1ns/1ps

module masked_barrett_redux_tb
    import abr_params_pkg::*;
    ();

    // Parameters
    parameter REG_SIZE = 23;
    parameter MLKEM_REG_SIZE = 12;
    parameter MASKED_REG_SIZE = 2 * MLKEM_REG_SIZE;

    // DUT signals
    logic clk;
    logic reset_n;
    logic zeroize;
    logic [54:0] rnd_tb;
    logic [23:0] rnd_24bit_tb;
    logic [1:0][MASKED_REG_SIZE-1:0] x;
    logic [1:0][MASKED_REG_SIZE-1:0] y;

    // Instantiate DUT
    masked_barrett_reduction mbr_inst (
        .clk(clk),
        .rst_n(reset_n),
        .zeroize(zeroize),
        .en(1'b1),
        .x(x),
        .y(y),
        .rnd_12bit(rnd_tb[11:0]),
        .rnd_14bit(rnd_tb[25:12]),
        .rnd_24bit(rnd_24bit_tb),
        .rnd_for_Boolean0(rnd_tb[39:26]),
        .rnd_for_Boolean1(rnd_tb[53:40]),
        .rnd_1bit(rnd_tb[54])
    );

    // Clock generation
    always #5 clk = ~clk;

    // Helper function for modular add/sub
    function automatic [MASKED_REG_SIZE-1:0] barrett_redux_exp(
        input [MASKED_REG_SIZE-1:0] opa
    );
        begin
            barrett_redux_exp = opa % MLKEM_Q;
        end
    endfunction

    task run_full_test();
        int errors = 0;
        int total = 0;
        logic [MLKEM_REG_SIZE-1:0] a, b;
        logic [MASKED_REG_SIZE-1:0] x_in;
        logic [((MLKEM_Q-1)*(MLKEM_Q-1)):0][MASKED_REG_SIZE-1:0] x_in_array;
        logic [54:0] rnd;
        logic [MLKEM_REG_SIZE-1:0] expected;

        $display("Starting masked_barrett_redux test...");
        fork
            begin
                #10;
                for (int a = 0; a < MLKEM_Q; a++) begin
                    for (int b = 0; b < MLKEM_Q; b++) begin
                        @(posedge clk);
                        rnd = 55'({$urandom(), $urandom()}); //$urandom();
                        x_in = a*b; //$urandom();
                        x_in_array[a*b] = x_in;
                        x[0] <= x_in - rnd[MASKED_REG_SIZE-1:0];
                        x[1] <= rnd[MASKED_REG_SIZE-1:0];
                        // $display("Driving inputs for index %0d at time %t",i, $time);
                        rnd_tb = rnd;
                        rnd_24bit_tb = 24'($urandom());
                    end
                end
            end
            begin
                $display("Waiting for results to be ready");
                repeat(8) @(posedge clk);
                $display("Checking results...");
                for (int a = 0; a < MLKEM_Q; a++)  begin
                    for (int b = 0; b < MLKEM_Q; b++) begin
                        expected = barrett_redux_exp(x_in_array[a*b]);
                        
                        // expected = barrett_redux_exp(x[0] + x[1]);
                        if (y[0] + y[1] !== expected) begin
                            $display("========================");
                            $display("x_in_array = %h for index %0d at time %t", x_in_array[a*b], a*b, $time);
                            $display("Error: Expected %0x, got %0x at index=%0d, at time %t", expected, y[0] + y[1], a*b,  $time);
                            $display("========================");
                            errors++;
                        end
                        total++;
                    @(posedge clk);
                    end
                end
            end
        join

        if (errors == 0) begin
            $display("All %0d tests passed successfully.", total);
        end else begin
            $display("Test failed with %0d errors out of %0d total tests.", errors, total);
        end
    endtask

    // Main test sequence
    initial begin
        clk = 0;
        reset_n = 0;
        zeroize = 0;
        rnd_tb = 0;
        rnd_24bit_tb = 0;
        x = 0;

        @(posedge clk);
        reset_n = 1;
        @(posedge clk);

        run_full_test();

        $finish;
    end

endmodule