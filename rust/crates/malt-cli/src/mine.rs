use super::{Design, Oracle, Result, Sources, fs, paths, strings, tool};
use malt_ir::sim;
use slang_sys::ModuleInfo;
use std::{io::Write, path::PathBuf, time::Duration};

#[derive(clap::Args)]
pub struct Mine {
    /// Use relaxed Slang elaboration for preprocessing and candidate checks.
    #[arg(long)]
    relaxed: bool,
    /// Infer the unique root if omitted.
    #[arg(long)]
    top: Option<String>,
    /// Infer a conventional clock input, otherwise sample combinationally.
    #[arg(long)]
    clock: Option<String>,
    #[arg(long)]
    reset: Option<String>,
    #[arg(long, requires = "reset")]
    active_low: bool,
    #[arg(short = 'I')]
    include: Vec<PathBuf>,
    #[arg(short = 'D', long = "define")]
    defines: Vec<String>,
    #[arg(long, default_value_t = 2, value_parser = clap::value_parser!(u32).range(1..))]
    jobs: u32,
    #[arg(long, default_value = "malt-work")]
    workdir: PathBuf,
    #[arg(long)]
    output: PathBuf,
    #[arg(long)]
    ebmc: Option<PathBuf>,
    #[arg(long)]
    verilator: Option<PathBuf>,
    /// Timeout per external command in seconds.
    #[arg(long, default_value_t = 120, value_parser = clap::value_parser!(u64).range(1..))]
    timeout: u64,
    #[arg(long, default_value_t = 4, value_parser = clap::value_parser!(u32).range(1..))]
    traces: u32,
    #[arg(long, default_value_t = 64, value_parser = clap::value_parser!(u32).range(1..))]
    cycles: u32,
    #[arg(required = true)]
    files: Vec<PathBuf>,
}

type Signal = (String, u8);

// Prefer interface and state before internal nets. Bound the cubic Boolean search
// and the exact integer elimination on large designs.
fn observables(info: &ModuleInfo, d: &Design) -> Vec<Signal> {
    let top = info.top().unwrap();
    let mut signals = vec![];
    for (name, width) in top
        .ports
        .iter()
        .map(|p| (&p.name, p.width))
        .chain(top.state.iter().map(|(n, w, _)| (n, *w)))
        .chain(
            info.widths
                .iter()
                .filter(|(n, _)| !n.contains('.'))
                .map(|(n, w)| (n, *w)),
        )
    {
        if name != &d.clock
            && !d.reset.as_ref().is_some_and(|(r, _)| r == name)
            && (1..=64).contains(&width)
            && !signals.iter().any(|(n, _)| n == name)
        {
            signals.push((name.clone(), width as u8));
            if signals.len() == 64 {
                break;
            }
        }
    }
    signals
}

fn candidates(signals: &[Signal], cols: &[Vec<u64>], inputs: &[bool]) -> Result<Vec<String>> {
    let vars: Vec<_> = signals
        .iter()
        .map(|(n, w)| (n.as_str(), u32::from(*w)))
        .collect();
    let mut facts = vec![];
    for law in malt_counter::laws(cols)? {
        facts.push(law.sv(&vars).ok_or("invalid affine law")?);
    }
    // Bit n of a truth table gives the result for n = 2*a + b.
    let tables = [
        (0b0110u64, "^", ""),
        (0b1000, "&", ""),
        (0b1110, "|", ""),
        (0b1001, "^", "!"),
        (0b0111, "&", "!"),
        (0b0001, "|", "!"),
    ];
    let bits: Vec<_> = (0..signals.len()).filter(|&i| signals[i].1 == 1).collect();
    const LIMIT: usize = 128;
    for &i in &bits {
        let y = &signals[i].0;
        for &j in &bits {
            if i == j || (inputs[i] && inputs[j]) {
                continue;
            }
            let a = &signals[j].0;
            // Equivalent columns already have an affine equality.
            if cols[i] != cols[j]
                && cols[i]
                    .iter()
                    .zip(&cols[j])
                    .all(|(&x, &z)| x == 0 || z == 1)
            {
                facts.push(format!("!({y}) || ({a})"));
                if facts.len() == LIMIT {
                    return Ok(facts);
                }
            }
        }
        if inputs[i] {
            continue;
        }
        for (pos, &j) in bits.iter().enumerate() {
            for &k in &bits[pos + 1..] {
                if i == j || i == k {
                    continue;
                }
                for (table, op, neg) in tables {
                    if (0..cols[i].len())
                        .all(|r| (table >> (2 * cols[j][r] + cols[k][r])) & 1 == cols[i][r])
                    {
                        facts.push(format!(
                            "{y} == {neg}({} {op} {})",
                            signals[j].0, signals[k].0
                        ));
                        if facts.len() == LIMIT {
                            return Ok(facts);
                        }
                    }
                }
            }
        }
    }
    Ok(facts)
}

fn assertion(d: &Design, expr: &str, label: &str) -> String {
    if d.clock.is_empty() {
        format!("    always_comb {label}assert ({expr});\n")
    } else {
        let guard = d.reset.as_ref().map_or(String::new(), |(r, low)| {
            format!("disable iff ({}{r}) ", if *low { "!" } else { "" })
        });
        format!(
            "    {label}assert property (@(posedge {}) {guard}({expr}));\n",
            d.clock
        )
    }
}

impl Mine {
    pub fn run(self) -> Result<u8> {
        if let Ok(out) = self.output.canonicalize() {
            if self
                .files
                .iter()
                .any(|p| p.canonicalize().is_ok_and(|f| f == out))
            {
                return Err("output would overwrite an RTL source".into());
            }
            fs::remove_file(&self.output)?;
        }
        fs::create_dir_all(&self.workdir)?;
        let work = tempfile::Builder::new()
            .prefix("mine-")
            .tempdir_in(self.workdir.canonicalize()?)?
            .keep();
        eprintln!("workdir {}", work.display());
        let source = work.join("design.sv");
        let (name, rtl) = Sources {
            relaxed: self.relaxed,
            files: strings(&paths(&self.files)?),
            includes: strings(&paths(&self.include)?),
            defines: self.defines,
        }
        .preprocess(self.top.as_deref())?;
        fs::write(&source, &rtl)?;
        let info = Sources {
            relaxed: self.relaxed,
            files: vec![source.display().to_string()],
            ..Default::default()
        }
        .read(Some(&name))?;
        let top = info.top().ok_or("missing top")?;
        let clock = self.clock.or_else(|| top.clock().map(str::to_owned));
        if self.reset.is_some() && clock.is_none() {
            return Err("--reset requires a clock".into());
        }
        for name in clock.iter().chain(&self.reset) {
            if !top
                .ports
                .iter()
                .any(|p| p.name == *name && p.direction == "input" && p.width == 1)
            {
                return Err(format!("{name} is not a one-bit input of {}", top.module).into());
            }
        }
        if clock.is_some() && clock == self.reset {
            return Err("clock and reset must be distinct".into());
        }
        let oracle = Oracle {
            design: Design {
                relaxed: self.relaxed,
                files: vec![source.clone()],
                top: top.module.clone(),
                clock: clock.unwrap_or_default(),
                reset: self.reset.map(|r| (r, self.active_low)),
                ..Default::default()
            },
            work,
            jobs: self.jobs as usize,
            timeout: Duration::from_secs(self.timeout),
            ebmc: tool(
                self.ebmc
                    .or_else(|| std::env::var_os("MALT_EBMC_BIN").map(Into::into)),
                "ebmc-slang",
            ),
            crisp: PathBuf::new(),
            checker: PathBuf::new(),
            bound: 2,
        };
        let d = &oracle.design;
        let signals = observables(&info, d);
        if signals.is_empty() {
            return Err("no observable signals".into());
        }
        let rows = sim::simulate(
            &oracle,
            &info,
            &tool(self.verilator, "verilator"),
            &signals,
            self.traces,
            self.cycles,
        )?;
        let cols: Vec<_> = (0..signals.len())
            .map(|i| rows.iter().flatten().map(|r| r[i]).collect())
            .collect();
        let inputs: Vec<_> = signals
            .iter()
            .map(|(n, _)| {
                top.ports
                    .iter()
                    .any(|p| p.name == *n && p.direction == "input")
            })
            .collect();
        let facts = candidates(&signals, &cols, &inputs)?;
        let mut label = "malt_mine_".to_string();
        while rtl.contains(&label) {
            label.push('_');
        }
        let checks: String = facts
            .iter()
            .enumerate()
            .map(|(i, f)| assertion(d, f, &format!("{label}{i}: ")))
            .collect();
        let query = oracle.work.join("check.sv");
        fs::write(&query, info.insert(&source, &d.top, &checks)?)?;
        let goals: Vec<_> = (0..facts.len())
            .map(|i| format!("{}.{label}{i}", d.top))
            .collect();
        let results = oracle.check_candidates(&query, &goals)?;
        let count = results.iter().filter(|&&ok| ok).count();
        let proved: String = facts
            .iter()
            .zip(results)
            .filter(|(_, ok)| *ok)
            .map(|(f, _)| assertion(d, f, ""))
            .collect();
        let output = format!(
            "// MALT: {count} verified assertions added to module {}.\n{}",
            d.top,
            info.insert(&source, &d.top, &proved)?
        );
        let parent = self.output.parent().ok_or("expected an output file")?;
        fs::create_dir_all(parent)?;
        let mut file = tempfile::NamedTempFile::new_in(parent)?;
        file.write_all(output.as_bytes())?;
        file.persist(&self.output)?;
        eprintln!("{}: proved {count}/{} candidates", d.top, facts.len());
        Ok(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn affine_sum_and_reset_polarity() {
        let signals = [("a".into(), 2), ("b".into(), 2), ("sum".into(), 3)];
        let laws = candidates(
            &signals,
            &[vec![0, 1, 1], vec![0, 0, 2], vec![0, 1, 3]],
            &[true, true, false],
        )
        .unwrap();
        assert_eq!(
            laws,
            ["3'($unsigned(a)) + 3'($unsigned(b)) == 3'($unsigned(sum))"]
        );
        let d = Design {
            clock: "clk".into(),
            reset: Some(("rst".into(), false)),
            ..Default::default()
        };
        assert!(assertion(&d, &laws[0], "").contains("disable iff (rst)"));
    }
}
