use clap::Parser;
use malt_ir::{
    Verdict,
    formal::{Design, Monitor, Oracle},
    process::tool,
};
use malt_sygus::{Examples, LazyLearner};
use slang_sys::Sources;
use std::{
    error::Error,
    fs,
    path::{Path, PathBuf},
    process::ExitCode,
    time::{Duration, Instant},
};
type Result<T> = std::result::Result<T, Box<dyn Error>>;
mod conservation;
mod mine;
#[cfg(test)]
fn available(name: &str) -> bool {
    tool(None, name).is_file()
}
#[derive(Parser)]
struct Conservation {
    /// Write candidates without issuing a proof.
    #[arg(long, conflicts_with = "certify")]
    mine_only: bool,
    #[arg(long)]
    goal: Option<String>,
    #[arg(long)]
    top: String,
    #[arg(short = 'I')]
    include: Vec<PathBuf>,
    #[arg(short = 'D', long = "define")]
    defines: Vec<String>,
    #[arg(long,default_value_t=2,value_parser=clap::value_parser!(u32).range(1..=4))]
    jobs: u32,
    #[arg(long, default_value = "malt-work")]
    workdir: PathBuf,
    #[arg(long)]
    ebmc: Option<PathBuf>,
    #[arg(long)]
    crisp: Option<PathBuf>,
    #[arg(long)]
    vmc_check: Option<PathBuf>,
    #[arg(long)]
    verilator: Option<PathBuf>,
    #[arg(long)]
    certify: bool,
    #[arg(long, default_value_t = 480)]
    timeout: u64,
    /// Simulation traces (minimum 96).
    #[arg(long, default_value_t = 96)]
    traces: u32,
    /// Cycles per trace (minimum 1024 for banks, 3072 otherwise).
    #[arg(long, default_value_t = 1024)]
    cycles: u32,
    #[arg(long)]
    clock: Option<String>,
    /// Use relaxed Slang elaboration for search and replay.
    #[arg(long)]
    relaxed: bool,
    /// Keep reset for simulation and guards without constraining the initial state.
    #[arg(long)]
    no_initial_reset: bool,
    #[arg(long)]
    reset: Option<String>,
    #[arg(long, requires = "reset")]
    active_low: bool,
    #[arg(required = true)]
    files: Vec<PathBuf>,
}
#[derive(Parser)]
#[command(about = "Mine SVA invariants and conservation laws", version)]
enum Action {
    /// Mine and prove invariants without a goal assertion.
    Mine(Box<mine::Mine>),
    /// Discover conservation laws from raw RTL.
    Conservation(Box<Conservation>),
    /// Synthesize and replay a MALT .traces problem.
    #[command(visible_alias = "bench-sygus")]
    Sygus {
        file: PathBuf,
        /// Emit bindable SVA for this top module on stdout.
        #[arg(long)]
        top: Option<String>,
        #[arg(long, default_value = "clk")]
        clock: String,
        #[arg(long)]
        reset: Option<String>,
        #[arg(long, requires = "reset")]
        active_low: bool,
        #[arg(long)]
        held_out: Option<PathBuf>,
    },
    /// Learn a safety machine over ranked predicates in a .traces file.
    #[command(visible_alias = "bench-automaton")]
    Automaton {
        file: PathBuf,
        #[arg(long, default_value_t = 5)]
        states: usize,
        #[arg(long)]
        held_out: Option<PathBuf>,
    },
    /// Find exact affine laws on the positive cycles of a .traces file.
    BenchCounter { file: PathBuf },
    /// Inspect a VCD or elaborate RTL and list instance ports.
    Inspect {
        #[arg(long)]
        relaxed: bool,
        #[arg(long)]
        top: Option<String>,
        #[arg(short = 'I')]
        include: Vec<String>,
        #[arg(short = 'D')]
        defines: Vec<String>,
        #[arg(required = true)]
        files: Vec<String>,
    },
}
fn read(path: &Path) -> Result<Examples> {
    Ok(Examples::parse(&fs::read_to_string(path)?)?)
}
fn execute() -> Result<u8> {
    let t = Instant::now();
    let action = Action::parse();
    if matches!(action, Action::Mine(_) | Action::Conservation(_)) {
        malt_ir::process::handle_termination()?;
    }
    match action {
        Action::Mine(args) => return args.run(),
        Action::Conservation(args) => return solve(*args),
        Action::Sygus {
            file,
            held_out,
            top,
            clock,
            reset,
            active_low,
        } => {
            let data = read(&file)?;
            let r = LazyLearner::default().learn(&data).ok_or("no separator")?;
            if top.is_none() {
                println!("training={} {r:?}", r.separates(&data));
            }
            if let Some(path) = held_out {
                let other = read(&path)?;
                if other.signals != data.signals {
                    return Err("different interface".into());
                }
                let exact = r.separates(&other);
                if top.is_some() {
                    eprintln!("held_out={exact}");
                } else {
                    println!("held_out={exact}");
                }
            }
            if let Some(top) = top {
                let d = Design {
                    top,
                    clock,
                    reset: reset.map(|r| (r, active_low)),
                    ..Default::default()
                };
                let m = r.monitor(Monitor {
                    signals: data
                        .signals
                        .into_iter()
                        .map(|(s, w)| (s, w.into()))
                        .collect(),
                    ..Default::default()
                });
                print!("{}", m.render(&d, false)?);
            }
        }
        Action::Automaton {
            file,
            states,
            held_out,
        } => {
            let data = read(&file)?;
            let widths = data.signals.iter().map(|s| s.1).collect::<Vec<_>>();
            let m = malt_automaton::predicates::fit(&widths, &data.traces, states)
                .map_err(|e| format!("{e:?}"))?;
            println!(
                "states={} focused={} predicates={} replay={} {:?}",
                m.machine.edges.len(),
                m.atoms.len(),
                m.size,
                m.correct(&data.traces) == data.traces.len(),
                m.atoms
            );
            if let Some(path) = held_out {
                let other = read(&path)?;
                if other.signals != data.signals {
                    return Err("different interface".into());
                }
                println!(
                    "held_out={}/{}",
                    m.correct(&other.traces),
                    other.traces.len()
                );
            }
            println!("{:?}", m.machine);
        }
        Action::BenchCounter { file } => {
            let d = read(&file)?;
            let cols = (0..d.signals.len())
                .map(|i| {
                    d.traces
                        .iter()
                        .filter(|t| t.0)
                        .flat_map(|(_, rows)| rows.iter().map(|r| r[i]))
                        .collect()
                })
                .collect::<Vec<_>>();
            let vars = d
                .signals
                .iter()
                .map(|(s, w)| (s.as_str(), *w as u32))
                .collect::<Vec<_>>();
            for l in malt_counter::laws(&cols)? {
                println!("{}", l.sv(&vars).ok_or("law emission")?)
            }
        }
        Action::Inspect {
            relaxed,
            files,
            top,
            include,
            defines,
        } => {
            if files.len() == 1 && files[0].ends_with(".vcd") {
                let t = malt_ir::Trace::parse(&fs::read_to_string(&files[0])?)?;
                println!("signals={} frames={}", t.signals.len(), t.frames.len());
            } else {
                let info = Sources {
                    files,
                    includes: include,
                    relaxed,
                    defines,
                }
                .read(top.as_deref())?;
                for span in info.spans {
                    println!(
                        "{} {} {}..{}",
                        span.file.display(),
                        span.name,
                        span.start,
                        span.endmodule
                    )
                }
                for (path, i) in info.instances {
                    println!("{path} {} {:?}", i.module, i.ports)
                }
            }
        }
    }
    eprintln!("{:.6} s", t.elapsed().as_secs_f64());
    Ok(0)
}
fn paths(files: &[PathBuf]) -> Result<Vec<PathBuf>> {
    Ok(files
        .iter()
        .map(|p| p.canonicalize())
        .collect::<std::io::Result<_>>()?)
}
fn strings(files: &[PathBuf]) -> Vec<String> {
    files.iter().map(|p| p.display().to_string()).collect()
}
fn main() -> ExitCode {
    match execute() {
        Ok(code) => ExitCode::from(code),
        Err(e) => {
            eprintln!("malt: {e}");
            ExitCode::FAILURE
        }
    }
}
fn solve(mut a: Conservation) -> Result<u8> {
    let top = std::mem::take(&mut a.top);
    let files = paths(&a.files)?;
    let includes = paths(&a.include)?;
    let info = Sources {
        files: strings(&files),
        includes: strings(&includes),
        defines: a.defines.clone(),
        relaxed: a.relaxed,
    }
    .read(Some(&top))?;
    let root = info.top().ok_or("missing top")?;
    let clock = a
        .clock
        .take()
        .or_else(|| root.clock().map(String::from))
        .ok_or("specify --clock")?;
    let reset = a
        .reset
        .take()
        .map(|r| (r, a.active_low))
        .or_else(|| root.reset().map(|(r, l)| (r.into(), l)));
    fs::create_dir_all(&a.workdir)?;
    let work = tempfile::Builder::new()
        .prefix("run-")
        .tempdir_in(a.workdir.canonicalize()?)?
        .keep();
    eprintln!("workdir {}", work.display());
    if !a.no_initial_reset
        && let Some((r, l)) = &reset
    {
        eprintln!("initial reset {r}={}", u8::from(!l))
    }
    let o = Oracle {
        design: Design {
            files,
            includes,
            defines: std::mem::take(&mut a.defines),
            top,
            clock,
            reset,
            initial_reset: !a.no_initial_reset,
            relaxed: a.relaxed,
        },
        ebmc: tool(a.ebmc.take(), "ebmc-slang"),
        crisp: tool(a.crisp.take(), "crisp"),
        checker: tool(a.vmc_check.take(), "vmc-check"),
        work,
        timeout: Duration::from_secs(a.timeout),
        bound: 0,
        jobs: a.jobs as usize,
    };
    let goal = o.resolve("", a.goal.as_deref())?;
    let v = a.conservation(&o, &info, &goal)?;
    Ok(match v {
        Verdict::Proved(p) => {
            println!("proved {} ({})", p.goal(), p.engine());
            0
        }
        Verdict::Refuted => {
            println!("refuted {goal}");
            3
        }
        Verdict::Unknown => {
            println!("unknown {goal}");
            2
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn conservation_from_rtl() {
        if !available("vmc-check") {
            return;
        }
        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("pair.sv");
        fs::write(
            &src,
            "module leaf(input logic clk, rst_n, inc, dec, input logic [2:0] mirror,
                            output logic [2:0] level);
            always_ff @(posedge clk) level <= !rst_n ? 0 : level + inc - dec;
            empty: assert property (@(posedge clk) disable iff (!rst_n) mirror != 0 || level == 0);
        endmodule
        module pair(input logic clk, rst_n, a, b);
            logic [2:0] mirror, level;
            wire inc = a && mirror != 7;
            wire dec = b && mirror != 0;
            always_ff @(posedge clk) mirror <= !rst_n ? 0 : mirror + inc - dec;
            leaf u(.*);
        endmodule",
        )
        .unwrap();
        let args = [
            "malt",
            src.to_str().unwrap(),
            "--certify",
            "--top",
            "pair",
            "--goal",
            "empty",
            "--workdir",
            dir.path().to_str().unwrap(),
        ];
        assert_eq!(
            solve(Conservation::try_parse_from(args).unwrap()).unwrap(),
            0
        );
    }
}
