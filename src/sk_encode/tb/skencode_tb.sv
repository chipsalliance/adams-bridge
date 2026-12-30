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
// skencode_tb.sv
// ---------------
// Self-checking testbench for skencode.
//
// s1/s2 coefficients are drawn at random from [-eta, eta] and stored at the
// category-5 offsets used by abr_top (s1 row r at r*64, s2 row r at
// (MLDSA_L+r)*64). The expected encoding is packed independently in the
// testbench and every key memory write is checked for address, data and
// count. Parameter sets run back to back without reset, so state left by
// one set (for example eta = 4) must not affect the next one.
//
// An error pass then places one invalid coefficient in an otherwise valid
// key, at eta = 2 and at eta = 4, at a random position and at directed
// positions in the last polynomial. skencode must flag the read beat.
// skencode_done marks the end of read issuance, so it must be withheld
// unless the coefficient is in one of the last two read pairs (the last 16
// coefficients of the last polynomial), whose data returns after done has
// been decided at this bench's one-cycle read latency; those runs must
// report done. Writes made before the beat
// must be correct and no write may leave the sk window. An X or Z on
// error_flag or skencode_done is a failure of its own. The abort is
// recovered with zeroize, after which skencode must be idle and the next
// valid set must encode correctly. The samplers never produce such a key
// (SKENCODE_ERROR_FLAG), so writes issued after the invalid beat are counted
// but not checked.
//
// Run controls (plusargs):
//   +SEED=<n>         random seed (default 1)
//   +MUTATE_EXPECTED  corrupt one expected dword (must FAIL)
//   +MUTATE_ACTUAL    corrupt one observed write (must FAIL)
//   +DROP_OUTPUT      ignore one observed write (must FAIL)
//   +NO_INJECT        leave the error-pass keys valid (must FAIL)
//   +OLD_DONE_RULE    expect no done for every invalid position (must FAIL)
//
// Prints exactly one "TB_RESULT skencode_tb PASS|FAIL" line.
//======================================================================

`default_nettype none

module skencode_tb
    import abr_params_pkg::*;
    import skdecode_defines_pkg::*;
#(
    parameter REG_SIZE       = 24,
    parameter MEM_ADDR_WIDTH = 15,
    parameter MLDSA_Q        = 23'd8380417,
    parameter AHB_DATA_WIDTH = 32,
    parameter MLDSA_L        = 'h7,
    parameter MLDSA_K        = 'h8
)
();
localparam N             = 256;
localparam COEFF_DEPTH   = N/4;
localparam MAX_DWORDS    = (MLDSA_K + MLDSA_L) * N * 4 / 32;
localparam CLK_HALF_PERIOD = 5;
localparam TIMEOUT_CYCLES  = 20000;

//----------------------------------------------------------------
// DUT signals
//----------------------------------------------------------------
logic clk_tb;
logic reset_n_tb;
logic zeroize_tb;
logic skencode_enable_tb;
logic [3:0] mldsa_k_tb, mldsa_l_tb, mldsa_eta_tb;
logic [MEM_ADDR_WIDTH-1:0] src_base_addr_tb;
logic [MEM_ADDR_WIDTH-1:0] dest_base_addr_tb;
logic [3:0][REG_SIZE-1:0] mem_a_rd_data_tb;
logic [3:0][REG_SIZE-1:0] mem_b_rd_data_tb;
logic mem_rd_data_valid_tb;
logic skencode_done_tb;
mem_if_t mem_a_rd_req_tb;
mem_if_t mem_b_rd_req_tb;
mem_if_t keymem_a_wr_req_tb;
logic [AHB_DATA_WIDTH-1:0] keymem_a_wr_data_tb;

skencode #(
    .MEM_ADDR_WIDTH(MEM_ADDR_WIDTH),
    .MLDSA_Q(MLDSA_Q),
    .MLDSA_L(MLDSA_L),
    .MLDSA_K(MLDSA_K),
    .REG_SIZE(REG_SIZE),
    .AHB_DATA_WIDTH(AHB_DATA_WIDTH)
) dut (
    .clk(clk_tb),
    .reset_n(reset_n_tb),
    .zeroize(zeroize_tb),
    .skencode_enable(skencode_enable_tb),
    .mldsa_k_i(mldsa_k_tb),
    .mldsa_l_i(mldsa_l_tb),
    .mldsa_eta_i(mldsa_eta_tb),
    .src_base_addr(src_base_addr_tb),
    .dest_base_addr(dest_base_addr_tb),
    .mem_a_rd_data(mem_a_rd_data_tb),
    .mem_b_rd_data(mem_b_rd_data_tb),
    .mem_rd_data_valid(mem_rd_data_valid_tb),
    .mem_a_rd_req(mem_a_rd_req_tb),
    .mem_b_rd_req(mem_b_rd_req_tb),
    .keymem_a_wr_req(keymem_a_wr_req_tb),
    .keymem_a_wr_data(keymem_a_wr_data_tb),
    .skencode_done(skencode_done_tb)
);

//----------------------------------------------------------------
// Memory models. One address holds four coefficients; the read data
// and its valid strobe follow the request by one cycle.
//----------------------------------------------------------------
logic [3:0][REG_SIZE-1:0] input_mem [logic [MEM_ADDR_WIDTH-1:0]];
logic [AHB_DATA_WIDTH-1:0] key_mem   [logic [MEM_ADDR_WIDTH-1:0]];
logic [AHB_DATA_WIDTH-1:0] expected  [MAX_DWORDS];

function automatic logic [3:0][REG_SIZE-1:0] mem_read(input logic [MEM_ADDR_WIDTH-1:0] addr);
    return input_mem.exists(addr) ? input_mem[addr] : 'x;
endfunction

always_ff @(posedge clk_tb) begin
    mem_rd_data_valid_tb <= (mem_a_rd_req_tb.rd_wr_en == RW_READ);
    mem_a_rd_data_tb     <= (mem_a_rd_req_tb.rd_wr_en == RW_READ) ? mem_read(mem_a_rd_req_tb.addr) : '0;
    mem_b_rd_data_tb     <= (mem_b_rd_req_tb.rd_wr_en == RW_READ) ? mem_read(mem_b_rd_req_tb.addr) : '0;
end

//----------------------------------------------------------------
// Scoreboard state
//----------------------------------------------------------------
int  errors, checks, writes;
bit  mutate_expected, mutate_actual, drop_output, no_inject, old_done_rule;
bit  mutation_applied;
int  seed;
int  max_run_cycles;
//Set per encode: an encoding error was flagged, skencode_done was seen, and
//the writes issued on edges after the first flagged beat.
bit  err_seen, done_seen;
int  post_err_writes;
//error_flag or skencode_done was X or Z out of reset (any encode).
int  x_flag_cycles, x_done_cycles;
logic [AHB_DATA_WIDTH-1:0] post_err_mem [logic [MEM_ADDR_WIDTH-1:0]];

always @(posedge clk_tb) begin
    if (reset_n_tb && (keymem_a_wr_req_tb.rd_wr_en == RW_WRITE)) begin
        logic [AHB_DATA_WIDTH-1:0] data;
        data = keymem_a_wr_data_tb;
        if (mutate_actual && !mutation_applied && (writes == 5)) begin
            data = data ^ 32'h1;
            mutation_applied = 1;
        end
        if (err_seen) begin
            post_err_mem[keymem_a_wr_req_tb.addr] = data;
            post_err_writes++;
        end
        else if (drop_output && !mutation_applied && (writes == 5)) begin
            mutation_applied = 1;
        end
        else begin
            key_mem[keymem_a_wr_req_tb.addr] = data;
        end
        writes++;
    end
    if (reset_n_tb && (dut.error_flag === 1'b1)) err_seen = 1;
    if (reset_n_tb && (skencode_done_tb === 1'b1)) done_seen = 1;
    if (reset_n_tb && $isunknown(dut.error_flag)) x_flag_cycles++;
    if (reset_n_tb && $isunknown(skencode_done_tb)) x_done_cycles++;
end

always begin : clk_gen
    #CLK_HALF_PERIOD;
    clk_tb = !clk_tb;
end

//----------------------------------------------------------------
// Tasks
//----------------------------------------------------------------
task automatic init_sim;
    clk_tb             = 0;
    reset_n_tb         = 0;
    zeroize_tb         = 0;
    skencode_enable_tb = 0;
    src_base_addr_tb   = '0;
    dest_base_addr_tb  = '0;
    mldsa_k_tb         = 4'(MLDSA_K);
    mldsa_l_tb         = 4'(MLDSA_L);
    mldsa_eta_tb       = 4'd2;
endtask

task automatic reset_dut;
    reset_n_tb = 0;
    repeat (3) @(posedge clk_tb);
    reset_n_tb = 1;
    @(posedge clk_tb);
endtask

//Fills s1/s2 with random coefficients in [-eta, eta] and packs the expected
//encoding (eta - c, bitlen(2*eta) bits per coefficient, LSB first).
task automatic build_vectors(input int k, input int l, input int eta,
                             input logic [MEM_ADDR_WIDTH-1:0] src, output int n_dwords);
    int bits, n_poly, bitpos;
    logic [REG_SIZE-1:0] coeff;
    int c, enc, row_base;

    bits     = (eta == 4) ? 4 : 3;
    n_poly   = k + l;
    n_dwords = n_poly * N * bits / 32;
    input_mem.delete();
    for (int i = 0; i < MAX_DWORDS; i++) expected[i] = '0;

    bitpos = 0;
    for (int p = 0; p < n_poly; p++) begin
        row_base = (p < l) ? p * COEFF_DEPTH : (MLDSA_L + (p - l)) * COEFF_DEPTH;
        for (int j = 0; j < N; j++) begin
            c     = $urandom_range(2*eta) - eta;
            coeff = (c < 0) ? REG_SIZE'(MLDSA_Q + c) : REG_SIZE'(c);
            input_mem[MEM_ADDR_WIDTH'(src + row_base + j/4)][j%4] = coeff;
            enc = eta - c;
            for (int b = 0; b < bits; b++) begin
                expected[bitpos/32][bitpos%32] = enc[b];
                bitpos++;
            end
        end
    end
    if (mutate_expected && !mutation_applied) begin
        expected[n_dwords/2] ^= 32'h8000_0000;
        mutation_applied = 1;
    end
endtask

task automatic start_encode(input int k, input int l, input int eta,
                            input logic [MEM_ADDR_WIDTH-1:0] src, input logic [MEM_ADDR_WIDTH-1:0] dest);
    mldsa_k_tb      = 4'(k);
    mldsa_l_tb      = 4'(l);
    mldsa_eta_tb    = 4'(eta);
    err_seen        = 0;
    done_seen       = 0;
    post_err_writes = 0;
    post_err_mem.delete();

    @(posedge clk_tb);
    skencode_enable_tb <= 1;
    src_base_addr_tb   <= src;
    dest_base_addr_tb  <= dest;
    @(posedge clk_tb);
    skencode_enable_tb <= 0;
    src_base_addr_tb   <= '0;
    dest_base_addr_tb  <= '0;
endtask

task automatic run_set(input string name, input int k, input int l, input int eta,
                       input logic [MEM_ADDR_WIDTH-1:0] src, input logic [MEM_ADDR_WIDTH-1:0] dest);
    int n_dwords, start_writes, cyc, local_errors;

    build_vectors(k, l, eta, src, n_dwords);
    key_mem.delete();
    start_writes = writes;
    start_encode(k, l, eta, src, dest);

    cyc = 0;
    while ((skencode_done_tb !== 1'b1) && (cyc < TIMEOUT_CYCLES)) begin
        @(posedge clk_tb);
        cyc++;
    end
    if (skencode_done_tb !== 1'b1) begin
        $display("[%s] ERROR: timeout waiting for skencode_done", name);
        errors++;
    end
    if (cyc > max_run_cycles) max_run_cycles = cyc;
    //Allow the write path to drain before checking.
    repeat (20) @(posedge clk_tb);

    local_errors = 0;
    checks++;
    if (err_seen) begin
        $display("[%s] ERROR: encoding error flagged for a valid key", name);
        local_errors++;
    end
    if ((writes - start_writes) != n_dwords) begin
        $display("[%s] ERROR: %0d writes, expected %0d", name, writes - start_writes, n_dwords);
        local_errors++;
    end
    foreach (key_mem[a]) begin
        if ((a < dest) || (a >= dest + n_dwords)) begin
            $display("[%s] ERROR: write outside the sk window at 0x%0h", name, a);
            local_errors++;
        end
    end
    for (int i = 0; i < n_dwords; i++) begin
        logic [MEM_ADDR_WIDTH-1:0] a;
        a = MEM_ADDR_WIDTH'(dest + i);
        checks++;
        if (!key_mem.exists(a)) begin
            if (local_errors < 10) $display("[%s] ERROR: dword %0d never written", name, i);
            local_errors++;
        end
        else if (key_mem[a] !== expected[i]) begin
            if (local_errors < 10) $display("[%s] ERROR: dword %0d expected %h got %h", name, i, expected[i], key_mem[a]);
            local_errors++;
        end
    end
    errors += local_errors;
    $display("[%s] k=%0d l=%0d eta=%0d dwords=%0d errors=%0d", name, k, l, eta, n_dwords, local_errors);
endtask

//Replaces one coefficient of a valid key with bad_value: coefficient j of
//polynomial p (s1 rows first), or a random one when force_j is negative.
//Writes made before the invalid beat was read do not contain it and must
//match the encoding of the original key.
task automatic run_error_set(input string name, input int k, input int l, input int eta,
                             input logic [REG_SIZE-1:0] bad_value,
                             input logic [MEM_ADDR_WIDTH-1:0] src, input logic [MEM_ADDR_WIDTH-1:0] dest,
                             input int force_p = -1, input int force_j = -1);
    int n_dwords, start_writes, local_errors, p, j, row_base;
    bit done_expected;
    logic [MEM_ADDR_WIDTH-1:0] bad_addr;

    build_vectors(k, l, eta, src, n_dwords);
    key_mem.delete();
    p        = (force_j < 0) ? $urandom_range(k + l - 1) : force_p;
    j        = (force_j < 0) ? $urandom_range(N - 1)     : force_j;
    //Each read pair covers 8 coefficients. DONE is entered on the edge that
    //issues the last pair, and the error aborts the encode only when its data
    //returns, so a coefficient in either of the last two pairs reports done.
    done_expected = !old_done_rule && (p == k + l - 1) && (j >= N - 16);
    row_base = (p < l) ? p * COEFF_DEPTH : (MLDSA_L + (p - l)) * COEFF_DEPTH;
    bad_addr = MEM_ADDR_WIDTH'(src + row_base + j/4);
    if (!no_inject) input_mem[bad_addr][j%4] = bad_value;
    start_writes = writes;

    //SKENCODE_ERROR_FLAG states that the samplers never produce such a key;
    //it is silenced until the abort has been cleared by zeroize.
`ifdef ABR_ASSERT_ON
    $assertoff(0, dut.SKENCODE_ERROR_FLAG);
`endif
    start_encode(k, l, eta, src, dest);
    //Wait longer than any valid encode took, so a missing abort shows up as
    //skencode_done.
    repeat (max_run_cycles + 100) @(posedge clk_tb);

    local_errors = 0;
    checks++;
    if (!err_seen) begin
        $display("[%s] ERROR: invalid coefficient %h not flagged", name, bad_value);
        local_errors++;
    end
    if (done_seen != done_expected) begin
        $display("[%s] ERROR: skencode_done %s for an invalid coefficient in polynomial %0d at %0d",
                 name, done_seen ? "asserted" : "not asserted", p, j);
        local_errors++;
    end
    foreach (key_mem[a]) begin
        checks++;
        if ((a < dest) || (a >= dest + n_dwords)) begin
            $display("[%s] ERROR: write outside the sk window at 0x%0h", name, a);
            local_errors++;
        end
        else if (key_mem[a] !== expected[a - dest]) begin
            $display("[%s] ERROR: dword %0d expected %h got %h", name, a - dest, expected[a - dest], key_mem[a]);
            local_errors++;
        end
    end
    foreach (post_err_mem[a]) begin
        checks++;
        if ((a < dest) || (a >= dest + n_dwords)) begin
            $display("[%s] ERROR: write after the invalid beat outside the sk window at 0x%0h", name, a);
            local_errors++;
        end
    end

    @(posedge clk_tb);
    zeroize_tb <= 1;
    @(posedge clk_tb);
    zeroize_tb <= 0;
    @(posedge clk_tb);
`ifdef ABR_ASSERT_ON
    $asserton(0, dut.SKENCODE_ERROR_FLAG);
`endif
    checks++;
    if ((dut.main_state !== '0) || (dut.write_state !== '0)) begin
        $display("[%s] ERROR: not idle after zeroize (main %0d, write %0d)",
                 name, dut.main_state, dut.write_state);
        local_errors++;
    end
    errors += local_errors;
    $display("[%s] k=%0d l=%0d eta=%0d bad=%h poly=%0d coeff=%0d done=%0d writes=%0d post_error_writes=%0d errors=%0d",
             name, k, l, eta, bad_value, p, j, done_seen, writes - start_writes, post_err_writes, local_errors);
endtask

//----------------------------------------------------------------
// Main
//----------------------------------------------------------------
initial begin
    //Invalid values: just outside [-eta, eta] on both sides, q itself (zero
    //in the wrong representation), values at or above q, and eta = 4 values
    //for an eta = 2 key.
    logic [REG_SIZE-1:0] bad_eta2 [8];
    logic [REG_SIZE-1:0] bad_eta4 [8];
    int last_j [3] = '{255, 240, 239};
    bad_eta2 = '{24'd3, 24'd4, REG_SIZE'(MLDSA_Q-3), REG_SIZE'(MLDSA_Q-4),
                 REG_SIZE'(MLDSA_Q), REG_SIZE'(MLDSA_Q+1), 24'hFF_FFFF, 24'd123456};
    bad_eta4 = '{24'd5, 24'd20, REG_SIZE'(MLDSA_Q-5), REG_SIZE'(MLDSA_Q-20),
                 REG_SIZE'(MLDSA_Q), REG_SIZE'(MLDSA_Q+1), 24'hFF_FFFF, 24'd123456};

    mutate_expected = $test$plusargs("MUTATE_EXPECTED");
    mutate_actual   = $test$plusargs("MUTATE_ACTUAL");
    drop_output     = $test$plusargs("DROP_OUTPUT");
    no_inject       = $test$plusargs("NO_INJECT");
    old_done_rule   = $test$plusargs("OLD_DONE_RULE");
    if (!$value$plusargs("SEED=%d", seed)) seed = 1;
    void'($urandom(seed));
    errors = 0; checks = 0; writes = 0; mutation_applied = 0; max_run_cycles = 0;
    x_flag_cycles = 0; x_done_cycles = 0;

    init_sim();
    reset_dut();

    //Sets run back to back with no reset or zeroize in between.
    run_set("mldsa87_a", 8, 7, 2, 'h0,  'h0);
    run_set("mldsa65",   6, 5, 4, 'h20, 'h40);
    run_set("mldsa44",   4, 4, 2, 'h0,  'h0);
    run_set("mldsa65_b", 6, 5, 4, 'h0,  'h0);
    run_set("mldsa87_b", 8, 7, 2, 'h20, 'h40);

    //Error pass. Each invalid key is followed by zeroize, not by a reset.
    foreach (bad_eta2[i])
        run_error_set($sformatf("err_eta2_%0d", i), (i % 2) ? 4 : 8, (i % 2) ? 4 : 7, 2, bad_eta2[i], 'h0, 'h0);
    run_set("mldsa87_after_error", 8, 7, 2, 'h20, 'h40);
    run_set("mldsa65_after_error", 6, 5, 4, 'h0,  'h0);
    foreach (bad_eta4[i])
        run_error_set($sformatf("err_eta4_%0d", i), 6, 5, 4, bad_eta4[i], 'h20, 'h40);
    run_set("mldsa65_after_error_b", 6, 5, 4, 'h20, 'h40);
    run_set("mldsa44_after_error",   4, 4, 2, 'h0,  'h0);

    //Directed positions in the last polynomial: the last pair and the
    //second-to-last pair report done, the third-from-last pair does not.
    foreach (last_j[i]) begin
        run_error_set($sformatf("err_eta2_last_%0d", last_j[i]), 8, 7, 2, bad_eta2[0], 'h0,  'h0,  14, last_j[i]);
        run_error_set($sformatf("err_eta4_last_%0d", last_j[i]), 6, 5, 4, bad_eta4[0], 'h20, 'h40, 10, last_j[i]);
    end
    run_set("mldsa87_after_last", 8, 7, 2, 'h0, 'h0);

    if ((x_flag_cycles != 0) || (x_done_cycles != 0)) begin
        $display("ERROR: X or Z on error_flag in %0d cycles and on skencode_done in %0d cycles",
                 x_flag_cycles, x_done_cycles);
        errors++;
    end

    if ((mutate_expected || mutate_actual || drop_output) && !mutation_applied) begin
        $display("ERROR: negative control requested but never applied");
        errors++;
    end
    if (errors == 0) $display("TB_RESULT skencode_tb PASS checks=%0d", checks);
    else             $display("TB_RESULT skencode_tb FAIL errors=%0d checks=%0d", errors, checks);
    $finish;
end

final begin
    if (checks == 0) $display("TB_RESULT skencode_tb FAIL terminated before completion");
end

endmodule
