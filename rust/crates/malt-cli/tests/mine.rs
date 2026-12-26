use malt_ir::process::tool;
use std::{fs, process::Command};

#[test]
fn mine_rtl() {
    if !tool(None, "verilator").is_file() || !tool(None, "ebmc-slang").is_file() {
        eprintln!("RTL mining requires Verilator and ebmc-slang");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let run = |args: &[&str], success: bool| {
        let out = Command::new(env!("CARGO_BIN_EXE_malt"))
            .current_dir(root)
            .args(["mine", "--output", "out.sv", "--traces", "1"])
            .args(args)
            .output()
            .unwrap();
        let log = String::from_utf8_lossy(&out.stderr).into_owned();
        assert_eq!(out.status.success(), success, "{args:?}: {log}");
        let output = root.join("out.sv");
        assert_eq!(output.exists(), success, "{log}");
        if success {
            fs::read_to_string(output).unwrap()
        } else {
            log
        }
    };
    let write = |file: &str, rtl: &str| fs::write(root.join(file), rtl).unwrap();
    write(
        "comb_xor.sv",
        "module comb_xor(input a,b, output y); assign y=a^b; endmodule",
    );
    // Two rows admit spurious relations. Only the XOR should survive induction.
    let comb = run(&["comb_xor.sv", "--jobs", "2", "--cycles", "2"], true);
    assert_eq!(comb.matches("always_comb assert").count(), 1);
    assert!(comb.contains("always_comb assert (y == (a ^ b));"));
    assert!(run(&["--ebmc", "false", "comb_xor.sv"], false).contains("EBMC failed"));

    write(
        "clocked_xor.sv",
        "module clocked_xor(input clk,sample,rst_n,a,b, output y); assign y=a^b; endmodule",
    );
    assert!(
        run(
            &[
                "--clock",
                "sample",
                "--reset",
                "rst_n",
                "--active-low",
                "clocked_xor.sv"
            ],
            true
        )
        .contains("@(posedge sample) disable iff (!rst_n) (y == (a ^ b))")
    );
    write("defs.sv", "package defs; typedef logic bit_t; endpackage\n");
    write(
        "review.sv",
        "module review_xor(input clk,a,b, output defs::bit_t y); assign y=a^b;
        unrelated: assert property (@(posedge clk) a); endmodule",
    );
    assert!(
        run(&["defs.sv", "review.sv"], true)
            .contains("assert property (@(posedge clk) (y == (a ^ b)));")
    );
    assert!(
        run(&["comb_xor.sv", "clocked_xor.sv"], false)
            .contains("multiple top-level modules clocked_xor comb_xor; specify --top")
    );

    write(
        "nor1.sv",
        "module nor1(input CK,a,b, output reg q); wire n; nor g(n,a,b); always @(posedge CK) q <= n; endmodule",
    );
    assert!(run(&["nor1.sv"], true).contains("@(posedge CK) (n == !(a | b))"));
    fs::create_dir(root.join("inc")).unwrap();
    write("inc/pp.vh", "`define AND(a,b) ((a) & (b))\n");
    write(
        "pp.sv",
        "`include \"pp.vh\"\nmodule pp(input a,b, output y);\n`ifdef GUARD\nassign y=`AND(a,b) ^ `FLIP;\n`endif\nendmodule",
    );
    let pp = run(
        &["-I", "inc", "-D", "GUARD", "--define", "FLIP=1'b0", "pp.sv"],
        true,
    );
    assert!(pp.contains("!(y) || (a)") && !pp.contains("`include"));
}
