// Goals that a careless proof would accept. In each design x can be 1.
module sink (input logic clk, x);
  zero: assert property (@(posedge clk) !x);
endmodule

// Fails after the reset, which is a signed bit: when set it is -1 and not 1.
module register_ (input logic clk, rst, d);
  logic q;
  always_ff @(posedge clk) if (rst) q <= 1'b1; else q <= d;
  high: assert property (@(posedge clk) disable iff (rst) q);
endmodule
module signedreset_top (input logic clk, input logic signed rst, input logic d);
  register_ u (.clk, .rst(rst), .d);
endmodule

// The child assumes of its input what the driver breaks: no run is left.
module trusting (input logic clk, x);
  trust: assume property (@(posedge clk) !x);
  zero: assert property (@(posedge clk) !x);
endmodule
module broken_top (input logic clk);
  logic t = 1'b0;
  always_ff @(posedge clk) t <= !t;
  trusting u (.clk, .x(t));
endmodule

// The same, but the first 35 cycles are fine.
module overdue_top (input logic clk);
  logic [5:0] count = '0;
  always_ff @(posedge clk) count <= count + 6'd1;
  trusting u (.clk, .x(count == 6'd35));
endmodule

// A cover property is no goal: with x cut from its driver it can always happen.
module watched (input logic clk, x);
  seen: cover property (@(posedge clk) x);
  zero: assert property (@(posedge clk) !x);
endmodule
module covered_top (input logic clk, x);
  watched u (.*);
endmodule

// Fails later than the first search for counterexamples goes.
module late_top (input logic clk);
  logic [4:0] count = '0;
  always_ff @(posedge clk) count <= count + 5'd1;
  sink u (.clk, .x(count == 5'd25));
endmodule
