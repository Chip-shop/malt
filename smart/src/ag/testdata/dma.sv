// A descriptor queue that clips every transfer to the end of the memory, and a
// DMA engine that relies on it. A counter that the engine does not need drives
// the descriptors' tag.
module descriptors (
  input  logic       clk, rst_n,
  input  logic [7:0] want_base, want_len,
  input  logic       want,
  output logic       start,
  output logic [7:0] base, len
);
  localparam logic [8:0] SIZE = 9'd200;
  wire [8:0] room = {1'b0, want_base} < SIZE ? SIZE - {1'b0, want_base} : 9'd0;
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) begin
      start <= 1'b0;
      base  <= '0;
      len   <= '0;
    end else begin
      start <= want && {1'b0, want_base} < SIZE;
      base  <= {1'b0, want_base} < SIZE ? want_base : 8'd0;
      len   <= {1'b0, want_len} < room ? want_len : room[7:0];
    end
endmodule

module tagger (
  input  logic       clk, rst_n,
  output logic [3:0] tag
);
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) tag <= '0;
    else tag <= tag + 4'd1;
endmodule

module dma (
  input  logic       clk, rst_n,
  input  logic       start,
  input  logic [7:0] base, len,
  input  logic [3:0] tag,
  output logic       active,
  output logic [8:0] address,
  output logic [3:0] current
);
  logic [8:0] last;
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) begin
      active  <= 1'b0;
      address <= '0;
      last    <= '0;
      current <= '0;
    end else if (active) begin
      address <= address + 9'd1;
      active  <= address + 9'd1 < last;
    end else begin
      active  <= start && len != 8'd0;
      address <= {1'b0, base};
      last    <= {1'b0, base} + {1'b0, len};
      current <= tag;
    end

  in_memory: assert property (@(posedge clk) disable iff (!rst_n)
    active |-> address < 9'd200);
endmodule

module dma_top (
  input  logic       clk, rst_n,
  input  logic [7:0] want_base, want_len,
  input  logic       want,
  output logic       active,
  output logic [8:0] address,
  output logic [3:0] current
);
  logic       start;
  logic [7:0] base, len;
  logic [3:0] tag;
  descriptors u_descriptors (.*);
  tagger      u_tagger (.*);
  dma         u_dma (.*);
endmodule
