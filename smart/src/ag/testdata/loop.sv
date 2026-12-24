// Two relays that pass a number around. Each keeps it below 8 only because the
// other one does, so neither can be proved right first.
module relay (
  input  logic       clk, rst_n,
  input  logic       load, pass,
  input  logic [2:0] seed,
  input  logic [7:0] in,
  output logic [7:0] out
);
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) out <= '0;
    else if (load) out <= {5'd0, seed};
    else if (pass) out <= in;

  stays_small: assert property (@(posedge clk) disable iff (!rst_n) out < 8'd8);
endmodule

module loop_top (
  input logic       clk, rst_n,
  input logic       load, pass_a, pass_b,
  input logic [2:0] seed
);
  logic [7:0] a, b;
  relay u_a (.clk, .rst_n, .load, .pass(pass_a), .seed, .in(b), .out(a));
  relay u_b (.clk, .rst_n, .load(1'b0), .pass(pass_b), .seed, .in(a), .out(b));
endmodule
