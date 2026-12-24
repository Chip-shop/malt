// A command queue that starts every transfer at a multiple of four, and a DMA
// engine that relies on it: it only ever replaces the two low bits by a count.
module commands (
  input  logic       clk, rst_n,
  input  logic [7:0] want,
  input  logic       push,
  output logic       start,
  output logic [7:0] addr
);
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) begin
      start <= 1'b0;
      addr  <= '0;
    end else begin
      start <= push;
      if (push) addr <= {want[7:2], 2'b00};
    end
endmodule

module burst (
  input  logic       clk, rst_n,
  input  logic       start,
  input  logic [7:0] addr,
  output logic       active,
  output logic [7:0] bus
);
  logic [7:0] first;
  logic [1:0] beat;
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) begin
      active <= 1'b0;
      first  <= '0;
      beat   <= '0;
      bus    <= '0;
    end else if (active) begin
      beat   <= beat + 2'd1;
      bus    <= bus + 8'd1;
      active <= beat != 2'd3;
    end else begin
      active <= start;
      first  <= addr;
      beat   <= '0;
      bus    <= addr;
    end

  one_line: assert property (@(posedge clk) disable iff (!rst_n)
    active |-> bus[7:2] == first[7:2]);
endmodule

module aligned_top (
  input  logic       clk, rst_n,
  input  logic [7:0] want,
  input  logic       push,
  output logic       active,
  output logic [7:0] bus
);
  logic       start;
  logic [7:0] addr;
  commands u_commands (.*);
  burst    u_burst (.*);
endmodule
