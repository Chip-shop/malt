// Four channels that share the credits of one buffer, and the buffer, which has
// room for as many bytes as there are credits.
module arbiter (
  input  logic       clk, rst_n,
  input  logic [7:0] want0, want1, want2, want3,
  output logic [7:0] len0, len1, len2, len3
);
  localparam logic [9:0] CREDITS = 10'd192;
  wire [9:0] all = {2'b0, want0} + {2'b0, want1} + {2'b0, want2} + {2'b0, want3};
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) begin
      len0 <= '0;
      len1 <= '0;
      len2 <= '0;
      len3 <= '0;
    end else if (all <= CREDITS) begin
      len0 <= want0;
      len1 <= want1;
      len2 <= want2;
      len3 <= want3;
    end else begin  // less than its part of the credits for each
      len0 <= {2'b0, want0[5:0]} % 8'd48;
      len1 <= {2'b0, want1[5:0]} % 8'd48;
      len2 <= {2'b0, want2[5:0]} % 8'd48;
      len3 <= {2'b0, want3[5:0]} % 8'd48;
    end
endmodule

module buffer (
  input  logic       clk, rst_n,
  input  logic [7:0] len0, len1, len2, len3,
  output logic [9:0] used
);
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) used <= '0;
    else used <= {2'b0, len0} + {2'b0, len1} + {2'b0, len2} + {2'b0, len3};

  no_overflow: assert property (@(posedge clk) disable iff (!rst_n) used <= 10'd192);
endmodule

module lanes_top (
  input  logic       clk, rst_n,
  input  logic [7:0] want0, want1, want2, want3,
  output logic [9:0] used
);
  logic [7:0] len0, len1, len2, len3;
  arbiter u_arbiter (.*);
  buffer  u_buffer (.*);
endmodule
