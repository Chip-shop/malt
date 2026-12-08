// Needs --include-dir include and --define PP_GUARD, and PP_FLIP and FORMAL
// both 1'b0. A tool that missed the guard would see y = a | b, one that read
// another PP_FLIP or FORMAL would see y inverted, and one that missed the
// header or a value would not compile.
`include "pp_defs.vh"
module pp(input a, input b, output y);
`ifdef PP_GUARD
  assign y = `PP_AND(a, b) ^ `PP_FLIP ^ `FORMAL;
`else
  assign y = a | b;
`endif
endmodule
