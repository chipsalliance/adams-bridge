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

//Computes the centered binomial distribution for ML-KEM

module cbd_sampler
  import abr_params_pkg::*;
  #(
   parameter  CBD_ETA      = MLKEM_ETA1_MAX
  ,localparam CBD_SAMPLE_W = 2*CBD_ETA
  )
  (
  //input data
  input  logic [CBD_SAMPLE_W-1:0] data_i,
  //eta1 = 3 (ML-KEM-512). CBD_ETA above only sizes the lane.
  input  logic                    eta3_i,

  //output data
  output logic [2:0] data_o

  );

  logic [CBD_SAMPLE_W-1:0] a;
  logic [2:0] b;
  logic [2:0] c;

  assign a = data_i;

  //FIPS 203 Alg. 8 (SamplePolyCBD): b = sum of the first eta bits, c = sum of
  //the next eta bits, sample = b - c. eta moves the split point and is a
  //runtime value (eta1 = 3 for ML-KEM-512; 2 for eta2 and the other sets), so
  //both splits use constant indices and eta3_i selects between them.
  always_comb begin
    //Perform x - y
    b = 0;
    c = 0;
    for (int i = 0; i < CBD_ETA; i++) begin
      if (eta3_i) begin
        b += a[i];
        c += a[i+CBD_ETA];
      end
      else if (i < MLKEM_ETA) begin
        b += a[i];
        c += a[i+MLKEM_ETA];
      end
    end
    data_o  = b - c;
  end

endmodule
