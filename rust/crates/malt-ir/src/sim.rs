use crate::{formal::Oracle, process::run};
use slang_sys::ModuleInfo;
use std::{fs, io, path::Path, process::Command};
/// Sample settled inputs and outputs before each optional clock edge.
/// Stripped sources are used only for simulation.
pub fn simulate(
    o: &Oracle,
    info: &ModuleInfo,
    tool: &Path,
    signals: &[(String, u8)],
    traces: u32,
    cycles: u32,
) -> io::Result<Vec<Vec<Vec<u64>>>> {
    let d = &o.design;
    let mut c = Command::new(tool);
    c.current_dir(&o.work)
        .args([
            "--binary",
            "--timing",
            "--no-assert",
            "-Wno-fatal",
            "--top-module",
            "malt_tb",
            "-j",
        ])
        .arg(o.jobs.clamp(1, 4).to_string());
    for p in &d.includes {
        c.arg(format!("-I{}", p.display()));
    }
    for def in &d.defines {
        c.arg(format!("-D{def}"));
    }
    for (i, f) in d.files.iter().enumerate() {
        if let Some(p) = f.parent() {
            c.arg(format!("-I{}", p.display()));
        }
        if let Ok(plain) = info.strip(f) {
            let copy = o.work.join(format!("sim_{i}.sv"));
            fs::write(&copy, plain)?;
            c.arg(copy);
        } else {
            c.arg(f);
        }
    }
    let top = info.top().ok_or_else(|| io::Error::other("no top"))?;
    let mut tb = "module malt_tb;\n".to_owned();
    let mut drives = String::new();
    let mut ports = vec![];
    for p in &top.ports {
        if p.direction != "input" {
            continue;
        }
        let name = &p.name;
        if p.width == 0 {
            let Some(decl) = &p.decl else {
                return Err(io::Error::other("non-integral simulation input"));
            };
            if p.leaves.is_empty() {
                return Err(io::Error::other("non-integral simulation input"));
            }
            tb += &format!("{decl};\n");
            ports.push(format!(".{name}({name})"));
            for (sel, w) in &p.leaves {
                drives += &format!(
                    "{name}{sel} = type({name}{sel})'({w}'({{{}{{$urandom}}}}));\n",
                    w.div_ceil(32)
                );
                if *w > 1 {
                    drives += &format!(
                        "case ($urandom_range({})) 0: {name}{sel} = type({name}{sel})'('0); 1: {name}{sel} = type({name}{sel})'('1); default: ; endcase\n",
                        if cycles >= 1024 { 4095 } else { 7 }
                    );
                }
            }
            continue;
        }
        tb += &format!("logic [{}:0] {name} = '0;\n", p.width - 1);
        ports.push(format!(".{name}({name})"));
        if name != &d.clock && !d.reset.as_ref().is_some_and(|(r, _)| r == name) {
            if cycles >= 1024 && p.width > 32 {
                tb += &format!("logic [{}:0] bias_{name};\n", p.width - 1);
                drives += &format!(
                    "if ($urandom_range(31)==0) bias_{name}={}'({{{}{{$urandom}}}}); foreach ({name}[i]) {name}[i] = $urandom_range(99) < (bias_{name}[i] ? 95 : 5);\n",
                    p.width,
                    p.width.div_ceil(32)
                );
                continue;
            }
            drives += &format!(
                "{name} = {}'({{{}{{$urandom}}}});\n",
                p.width,
                p.width.div_ceil(32)
            );
            if p.width == 1 {
                // Burst and stall traces make occupancy boundaries observable.
                tb += &format!("integer bias_{name};\n");
                drives += &format!("if (trial>=2) {name}=($urandom_range(99) < bias_{name});\n");
            } else {
                if cycles >= 1024 {
                    drives += &format!("if (trial%3!=0) {name} = {name} >> (trial%{});\n", p.width);
                }
                drives += &format!(
                    "case ($urandom_range({})) 0: {name}='0; 1: {name}='1; default: ; endcase\n",
                    if cycles >= 1024 { 4095 } else { 7 }
                );
            }
        }
    }
    let clock = &d.clock;
    tb += &format!(
        "{} dut({});\ninitial begin for(int trial=0;trial<{traces};trial++) begin\n",
        d.top,
        ports.join(",")
    );
    for p in &top.ports {
        let name = &p.name;
        if p.direction == "input"
            && p.width == 1
            && name != clock
            && !d.reset.as_ref().is_some_and(|(r, _)| r == name)
        {
            tb += &format!("bias_{name} = $urandom_range(1) ? 90 : 10;\n");
        }
    }
    let tick = if clock.is_empty() {
        String::new()
    } else {
        format!("{clock}=1; #1 {clock}=0;")
    };
    if let Some((r, low)) = &d.reset {
        tb += &format!(
            "{r} = {}; repeat(1 + trial % 4) begin #1 {tick} end {r} = {};\n",
            u8::from(!low),
            u8::from(*low)
        )
    }
    let sample = signals
        .iter()
        .map(|(name, _)| format!("dut.{name}"))
        .collect::<Vec<_>>()
        .join(", ");
    tb += &format!(
        "$display(\"TRACE\"); repeat({cycles}) begin\n{drives}#1 $display(\"ROW{}\", {sample}); {tick} end end $finish; end endmodule\n",
        " %h".repeat(signals.len())
    );
    let path = o.work.join("malt_tb.sv");
    fs::write(&path, tb)?;
    let build = run(c.arg(path), o.timeout)?;
    fs::write(
        o.work.join("verilator.log"),
        format!("{}\n{}", build.stdout, build.stderr),
    )?;
    if !build.status.success() {
        return Err(io::Error::other(format!(
            "Verilator build failed: {}",
            build.stderr
        )));
    }
    let output = run(
        Command::new(o.work.join("obj_dir/Vmalt_tb")).current_dir(&o.work),
        o.timeout,
    )?;
    if !output.status.success() {
        return Err(io::Error::other("simulation failed"));
    }
    let mut result: Vec<Vec<Vec<u64>>> = vec![];
    for line in output.stdout.lines() {
        if line == "TRACE" {
            result.push(vec![])
        }
        if let Some(s) = line.strip_prefix("ROW ") {
            let row = s
                .split_ascii_whitespace()
                .map(|v| u64::from_str_radix(v, 16))
                .collect::<Result<Vec<_>, _>>()
                .map_err(io::Error::other)?;
            if row.len() != signals.len() {
                return Err(io::Error::other("sample width"));
            }
            result
                .last_mut()
                .ok_or_else(|| io::Error::other("sample outside trace"))?
                .push(row)
        }
    }
    if result.len() != traces as usize || result.iter().any(|t| t.len() != cycles as usize) {
        return Err(io::Error::other("incomplete simulation"));
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formal::Design;
    use std::time::Duration;

    #[test]
    fn unpacked_struct_and_array_inputs() {
        let dir = tempfile::tempdir().unwrap();
        let rtl = dir.path().join("unpacked.sv");
        fs::write(
            &rtl,
            "package sim_pkg;
                typedef enum logic [1:0] { IDLE = 2'd0, RUN = 2'd1 } mode_e;
                typedef struct { mode_e mode; logic [3:0] data; } req_t;
            endpackage
            module top(input logic clk, input sim_pkg::req_t req, input logic [3:0] lane [2], output logic [3:0] y);
                always_ff @(posedge clk) y <= req.data ^ lane[0] ^ lane[1] ^ {2'd0, req.mode};
            endmodule",
        )
        .unwrap();
        let info = slang_sys::Sources {
            files: vec![rtl.display().to_string()],
            ..Default::default()
        }
        .read(Some("top"))
        .unwrap();
        let top = info.top().unwrap();
        let req = top.ports.iter().find(|p| p.name == "req").unwrap();
        assert_eq!(req.decl.as_deref(), Some("sim_pkg::req_t req"));
        assert_eq!(req.leaves, [(".mode".into(), 2), (".data".into(), 4)]);
        let lane = top.ports.iter().find(|p| p.name == "lane").unwrap();
        assert_eq!(lane.leaves.len(), 2);
        let o = Oracle {
            design: Design {
                files: vec![rtl],
                top: "top".into(),
                clock: "clk".into(),
                ..Default::default()
            },
            ebmc: Default::default(),
            crisp: Default::default(),
            checker: Default::default(),
            work: dir.path().to_owned(),
            timeout: Duration::from_secs(60),
            jobs: 2,
            bound: 4,
        };
        let traces = simulate(&o, &info, Path::new("verilator"), &[("y".into(), 4)], 2, 8).unwrap();
        assert_eq!(traces.len(), 2);
        assert!(traces.iter().all(|t| t.len() == 8));
    }
}
