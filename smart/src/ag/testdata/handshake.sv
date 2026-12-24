// A producer with a 32-bit payload and a consumer that starts on a word when it
// first sees it and accepts it some cycles later. The consumer is right only if
// the producer keeps the word until it is accepted. Every value of
// (valid, ready) occurs, so no property of a single cycle says that. With HASTY
// the producer does not wait, and the whole design is wrong. With TRUSTING the
// consumer itself assumes what it needs, which proves nothing about the producer.
module producer (
  input  logic        clk, rst_n,
  input  logic        push, ready,
  input  logic [31:0] word,
  output logic        valid,
  output logic [31:0] data
);
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) begin
      valid <= 1'b0;
      data  <= '0;
    end else
`ifndef HASTY
    if (!valid || ready)
`endif
    begin
      valid <= push;
      data  <= word;
    end
endmodule

module consumer (
  input  logic        clk, rst_n,
  input  logic        valid, stall,
  input  logic [31:0] data,
  output logic        ready
);
  logic        busy;
  logic [31:0] first;

  assign ready = !stall;
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) busy <= 1'b0;
    else busy <= valid && !ready;
  always_ff @(posedge clk) if (valid && !busy) first <= data;

  same_word: assert property (@(posedge clk) disable iff (!rst_n)
    busy && valid |-> data == first);
`ifdef TRUSTING
  kept: assume property (@(posedge clk) disable iff (!rst_n)
    valid && !ready |=> $stable(data));
`endif
endmodule

module handshake_top (
  input logic        clk, rst_n,
  input logic        push, stall,
  input logic [31:0] word
);
  logic        valid, ready;
  logic [31:0] data;
  producer u_producer (.*);
  consumer u_consumer (.*);
endmodule
