//! Only closed RTL checks can create proof evidence. Search and cut queries
//! have no API for promoting a trace, solver status or log to a verdict.
use crate::process::{Output, run};
use std::{
    fs,
    io::{self, ErrorKind},
    path::{Path, PathBuf},
    process::Command,
    time::Duration,
};
/// Only the RTL oracle can issue proof evidence. Unknown includes inconclusive
/// searches, failed dependencies and unsuccessful certificate checks.
#[derive(Debug)]
pub enum Verdict {
    Proved(Proof),
    Refuted,
    Unknown,
}
/// Opaque evidence tied to the exact RTL goal and replay engine.
///
/// ```compile_fail
/// use malt_ir::{Verdict,formal::Proof};
/// let _ = Verdict::Proved(Proof {goal: "fake".into(), engine: "solver"});
/// ```
#[derive(Debug)]
pub struct Proof {
    goal: String,
    engine: &'static str,
}
impl Proof {
    pub fn goal(&self) -> &str {
        &self.goal
    }
    pub fn engine(&self) -> &'static str {
        self.engine
    }
}
/// Ordered absolute paths, elaboration options and sampling controls.
/// Reset is a signal name paired with its active-low flag.
#[derive(Clone, Debug, Default)]
pub struct Design {
    pub files: Vec<PathBuf>,
    pub includes: Vec<PathBuf>,
    pub defines: Vec<String>,
    pub top: String,
    pub clock: String,
    pub reset: Option<(String, bool)>,
    /// Also constrain the reset signal in the initial formal state.
    pub initial_reset: bool,
    pub relaxed: bool,
}
/// Replay using trusted external executables and a fresh absolute work directory.
/// The timeout applies separately to each process group.
#[derive(Clone, Debug)]
pub struct Oracle {
    pub design: Design,
    pub ebmc: PathBuf,
    pub crisp: PathBuf,
    pub checker: PathBuf,
    pub work: PathBuf,
    pub timeout: Duration,
    pub jobs: usize,
    pub bound: u32,
}
fn valid(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"_.$[]".contains(&b))
}
fn invalid() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, "invalid RTL query")
}
fn result<'a>(o: &'a Output, goal: &str) -> Option<(&'a str, &'a str)> {
    let prefix = format!("[{goal}] ");
    let mut lines = o
        .stdout
        .rsplit_once("** Results:")?
        .1
        .lines()
        .filter_map(|s| s.strip_prefix(&prefix));
    let pair = lines.next()?.rsplit_once(": ")?;
    lines.next().is_none().then_some(pair)
}
impl Oracle {
    fn frontend(&self) -> Command {
        let mut c = Command::new(&self.ebmc);
        let d = &self.design;
        c.current_dir(&self.work).args([
            "--systemverilog",
            "--frontend",
            if d.relaxed { "slang" } else { "slang-strict" },
            "--top",
            &d.top,
        ]);
        c
    }

    /// Build a search command for this RTL. Its output carries no proof evidence.
    pub fn command(&self) -> io::Result<Command> {
        let d = &self.design;
        if !valid(&d.top)
            || !valid(&d.clock)
            || d.files.is_empty()
            || d.files
                .iter()
                .chain(&d.includes)
                .any(|f| !f.is_absolute() || f.to_string_lossy().contains(['\r', '\n']))
            || d.defines.iter().any(|s| s.contains(['\r', '\n']))
        {
            return Err(invalid());
        }
        let mut c = self.frontend();
        c.args(&d.files);
        for inc in &d.includes {
            c.arg("-I").arg(inc);
        }
        for def in &d.defines {
            c.args(["-D", def]);
        }
        if d.initial_reset
            && let Some((rst, low)) = &d.reset
        {
            if !valid(rst) {
                return Err(invalid());
            }
            c.arg("--reset")
                .arg(format!("{}.{rst}==1'b{}", d.top, u8::from(!low)));
        }
        Ok(c)
    }
    fn exec(&self, c: &mut Command, name: &str) -> io::Result<Output> {
        let out = run(c, self.timeout)?;
        fs::write(
            self.work.join(format!("{name}.log")),
            format!("{}\n{}", out.stdout, out.stderr),
        )?;
        Ok(out)
    }
    /// Check each named assertion independently in the standalone RTL. Reset
    /// guards are part of the assertions, with no extra initial assumptions.
    pub fn check_candidates(
        &self,
        rtl: &std::path::Path,
        goals: &[String],
    ) -> io::Result<Vec<bool>> {
        if !valid(&self.design.top) || goals.iter().any(|g| !valid(g)) {
            return Err(invalid());
        }
        let command = || {
            let mut c = self.frontend();
            c.arg(rtl);
            c
        };
        if goals.is_empty() {
            let out = self.exec(command().arg("--show-properties"), "properties")?;
            if !out.status.success() {
                return Err(io::Error::other(format!(
                    "EBMC failed ({}): {}",
                    out.status, out.stderr
                )));
            }
        }
        let check = |goal: &str| {
            let out = self
                .exec(
                    command()
                        .args(["--property", goal, "--k-induction", "--bound"])
                        .arg(self.bound.to_string()),
                    goal,
                )
                .map_err(|e| io::Error::new(e.kind(), format!("EBMC {goal}: {e}")))?;
            match (out.status.code(), result(&out, goal)) {
                (Some(0), Some((body, "PROVED"))) if body.starts_with("always ") => Ok(true),
                (Some(10), Some((_, "REFUTED" | "INCONCLUSIVE"))) => Ok(false),
                _ => Err(io::Error::other(format!(
                    "EBMC failed for {goal} ({}): {}\n{}",
                    out.status, out.stderr, out.stdout
                ))),
            }
        };
        let mut results = Vec::with_capacity(goals.len());
        for batch in goals.chunks(self.jobs.max(1)) {
            std::thread::scope(|scope| -> io::Result<()> {
                let workers: Vec<_> = batch.iter().map(|g| scope.spawn(|| check(g))).collect();
                for worker in workers {
                    results.push(worker.join().unwrap()?);
                }
                Ok(())
            })?;
        }
        Ok(results)
    }
    /// Resolve a unique safety assertion by full path or local name.
    pub fn resolve(&self, module: &str, goal: Option<&str>) -> io::Result<String> {
        let prefix = if module.is_empty() {
            format!("{}.", self.design.top)
        } else {
            format!("{}.{}.", self.design.top, module)
        };
        let all = self.goals()?;
        let mut goals = all
            .iter()
            .filter(|g| match goal {
                Some(name) if name.starts_with(&format!("{}.", self.design.top)) => *g == name,
                Some(name) => g.starts_with(&prefix) && g.ends_with(&format!(".{name}")),
                None => g.starts_with(&prefix),
            })
            .collect::<Vec<_>>();
        // A wrapper assertion can select a child boundary by a local goal name.
        if goals.is_empty() && !module.is_empty() {
            let top = format!("{}.", self.design.top);
            goals.extend(all.iter().filter(|g| {
                g.strip_prefix(&top).is_some_and(|label| {
                    !label.contains('.') && goal.is_none_or(|name| name == label)
                })
            }));
        }
        if goals.len() != 1 {
            return Err(io::Error::other(format!(
                "expected one safety assertion, found {goals:?}"
            )));
        }
        Ok(goals[0].clone())
    }
    pub fn goals(&self) -> io::Result<Vec<String>> {
        let out = self.exec(self.command()?.arg("--show-properties"), "properties")?;
        if !out.status.success() {
            return Err(io::Error::other(out.stderr));
        }
        let prefix = format!("{}.", self.design.top);
        Ok(out
            .stdout
            .lines()
            .filter_map(|l| l.split_once(": "))
            .filter(|(n, b)| n.starts_with(&prefix) && valid(n) && b.starts_with("always "))
            .map(|(id, _)| id.to_string())
            .collect())
    }
    /// Prove existence of a legal infinite behavior under all design assumptions.
    fn feasible(&self, cert: Option<&Path>) -> io::Result<bool> {
        // Only the full model from this verified bundle includes every
        // driver and assumption. A reduced proof cone may omit constraints.
        let start = std::time::Instant::now();
        if let Some(dir) = cert
            && let Ok(data) = fs::read(dir.join("top.aig"))
            && let Some(t) = crate::aiger::fixed_point(&data, start + self.timeout)
        {
            fs::write(
                self.work.join("feasibility.log"),
                format!(
                    "top.aig: legal self-loop at frame {t} in {:?}\n",
                    start.elapsed()
                ),
            )?;
            return Ok(true);
        }
        // EBMC must certify an infinite extension even for a frame-zero
        // refutation. Bound the memory of its full-model lasso search.
        crate::process::check_cancelled()?;
        let d = &self.design;
        let goal = format!("{}.malt_live.witness", d.top);
        let monitor = format!(
            "module malt_live_monitor(input wire clk); wire never_true = 1'b0; witness: assert property (@(posedge clk) never_true); endmodule\nbind {} malt_live_monitor malt_live(.clk({}));\n",
            d.top, d.clock
        );
        let path = self.work.join("live.sv");
        fs::write(&path, monitor)?;
        let out = self.exec(
            self.command()?.arg(path).args([
                "--coi-seed",
                "--k-induction",
                "--bound",
                "1",
                "--witness-lasso-memory",
                "4096",
                "--property",
                &goal,
            ]),
            "feasibility",
        )?;
        Ok(out.status.code() == Some(10)
            && result(&out, &goal).is_some_and(|(_, s)| s == "REFUTED"))
    }
    /// Look for a run of the whole design that violates the goal, in the
    /// cone that Crisp exports without any cut and with every constraint.
    /// The run counts once it has been computed again on that circuit. If
    /// the design has assumptions, it also comes to rest in one state, so it
    /// goes on forever. No run in this many frames discharges nothing, and
    /// neither does a search that `stop` ends: that one has timed out.
    pub fn refuted(
        &self,
        goal: &str,
        frames: u32,
        stop: impl Fn() -> bool + 'static,
    ) -> io::Result<bool> {
        if !valid(goal) {
            return Err(invalid());
        }
        let path = self.work.join("violation.aig");
        let all = Some(usize::MAX);
        let exported = self.export(goal, &[], &[], None, all, &path, "--export-aiger");
        let circuit = match exported.and_then(|()| crate::aiger::parse(&fs::read(&path)?)) {
            Ok(c) if c.bad.name.ends_with(goal) => c,
            Err(e)
                if crate::process::tool_killed(&e)
                    || matches!(e.kind(), ErrorKind::TimedOut | ErrorKind::Interrupted) =>
            {
                return Err(e);
            }
            _ => return self.refuted_early(goal),
        };
        // Only an assumption of the design has a name in a cone without cuts.
        let forever = circuit.constraints.iter().any(|k| !k.name.is_empty());
        let stop = move || stop() || crate::process::stopping();
        let found = crate::bmc::violation(&circuit, frames, forever, stop)?;
        let mut log = format!("{} frames without a violation\n", found.clean);
        if let Some(t) = found.stuck {
            log += &format!("no run goes on from the violation in frame {t}\n");
        }
        if let Some(run) = &found.run {
            let frame = run.replay(&circuit, forever).ok_or_else(invalid)?;
            log += &format!("violation in frame {frame}, see violation.cex\n");
            fs::write(self.work.join("violation.cex"), run.witness(&circuit))?;
        }
        fs::write(self.work.join("violation.log"), log)?;
        Ok(found.run.is_some())
    }
    /// The first frames of the whole design in EBMC, for a design without
    /// an export.
    fn refuted_early(&self, goal: &str) -> io::Result<bool> {
        let out = self.exec(
            self.command()?
                .args(["--coi", "--property", goal, "--bound"])
                .arg(self.bound.min(6).to_string()),
            "base",
        )?;
        Ok(out.status.code() == Some(10)
            && result(&out, goal)
                .is_some_and(|(body, s)| body.starts_with("always ") && s == "REFUTED"))
    }
    /// Check a named safety assertion with unbounded induction or IC3.
    pub fn verify(&self, goal: &str) -> io::Result<Verdict> {
        if !self.goals()?.iter().any(|g| g == goal) {
            return Err(invalid());
        }
        for (name, args) in [
            (
                "kind",
                vec![
                    "--k-induction".into(),
                    "--bound".into(),
                    self.bound.to_string(),
                ],
            ),
            ("ic3", vec!["--new-ic3".into()]),
        ] {
            let out = self.exec(
                self.command()?
                    .args(["--coi", "--property", goal])
                    .args(args),
                name,
            )?;
            if let Some((body, status)) = result(&out, goal)
                && body.starts_with("always ")
            {
                match (out.status.code(), status) {
                    (Some(10), "REFUTED") => return Ok(Verdict::Refuted),
                    (Some(0), "PROVED") => {
                        if out.stdout.contains(": ASSUMED") && !self.feasible(None)? {
                            return Ok(Verdict::Unknown);
                        }
                        return Ok(Verdict::Proved(Proof {
                            goal: goal.into(),
                            engine: name,
                        }));
                    }
                    _ => {}
                }
            }
        }
        Ok(Verdict::Unknown)
    }
}

/// Only passive, checked monitor logic can be introduced into composition.
/// Each signal is a hierarchical reference and a packed width. Predicates
/// use s0, s1, ... and their previous samples p0, p1, ...
#[derive(Default, Clone)]
pub struct Monitor {
    pub signals: Vec<(String, u16)>,
    /// Same-cycle equations can be required even while reset is asserted.
    pub ungated_reset: bool,
    pub facts: Vec<crate::Expr>,
    pub counters: Vec<(u8, crate::Expr, crate::Expr)>,
    pub state: Option<(u8, crate::Expr)>,
}
impl Monitor {
    /// Emit a bindable assertion, or an assumption for bounded search.
    /// Proof replay always regenerates assertion logic from typed facts.
    pub fn render(&self, d: &Design, assume: bool) -> io::Result<String> {
        self.named(
            d,
            assume,
            if assume {
                "malt_candidate"
            } else {
                "malt_invariant"
            },
        )
    }
    pub fn named(&self, d: &Design, assume: bool, id: &str) -> io::Result<String> {
        use crate::Expr;
        if !valid(id)
            || !valid(&d.top)
            || !valid(&d.clock)
            || d.reset.as_ref().is_some_and(|(r, _)| !valid(r))
        {
            return Err(invalid());
        }
        fn validate(
            e: &Expr,
            count: usize,
            history: &mut std::collections::BTreeSet<usize>,
        ) -> io::Result<()> {
            match e {
                Expr::Signal(s) => {
                    let id = s
                        .strip_prefix(['s', 'p'])
                        .filter(|x| x.bytes().all(|b| b.is_ascii_digit()))
                        .and_then(|n| n.parse::<usize>().ok())
                        .filter(|&i| i < count)
                        .ok_or_else(invalid)?;
                    if s.starts_with('p') {
                        history.insert(id);
                    }
                }
                Expr::Const(_) => (),
                Expr::Binary(_, a, b) => {
                    validate(a, count, history)?;
                    validate(b, count, history)?;
                }
                Expr::Not(x) | Expr::ZeroExtend(x, 1..=128) => validate(x, count, history)?,
                Expr::Mux(a, b, c) => {
                    validate(a, count, history)?;
                    validate(b, count, history)?;
                    validate(c, count, history)?;
                }
                _ => return Err(invalid()),
            }
            Ok(())
        }
        let mut history = std::collections::BTreeSet::new();
        let mut sv = format!("module {id}_monitor(input wire clk, rst);\n");
        let mut widths = vec![];
        for (i, (path, w)) in self.signals.iter().enumerate() {
            let slice = || {
                let (base, range) = path.strip_suffix(']')?.rsplit_once('[')?;
                let (hi, lo) = range.split_once(':')?;
                let width = hi
                    .parse::<u16>()
                    .ok()?
                    .checked_sub(lo.parse().ok()?)?
                    .checked_add(1)?;
                Some(valid(base) && width == *w)
            };
            if *w == 0 || !(valid(path) || slice() == Some(true)) {
                return Err(invalid());
            }
            sv += &format!("wire [{}:0] s{i} = {}.{path};\n", w - 1, d.top);
            widths.push(*w)
        }
        for (w, up, down) in &self.counters {
            validate(up, widths.len(), &mut history)?;
            validate(down, widths.len(), &mut history)?;
            if *w == 0 || *w > 128 || !history.is_empty() {
                return Err(invalid());
            }
            let i = widths.len();
            widths.push(u16::from(*w));
            sv += &format!(
                "reg [{}:0] s{i} = 0; always @(posedge clk) s{i} <= rst ? 0 : s{i} + {w}'({up}) - {w}'({down});\n",
                w - 1
            )
        }
        if let Some((width, next)) = &self.state {
            if !(1..=128).contains(width) {
                return Err(invalid());
            }
            let i = widths.len();
            widths.push(u16::from(*width));
            validate(next, widths.len(), &mut history)?;
            if !history.is_empty() {
                return Err(invalid());
            }
            sv += &format!(
                "reg [{}:0] s{i} = 0; always @(posedge clk) s{i} <= rst ? 0 : {next};\n",
                width - 1
            );
        }
        let mut terms = vec![];
        let mut facts = String::new();
        for (i, f) in self.facts.iter().enumerate() {
            let mut past = std::collections::BTreeSet::new();
            validate(f, widths.len(), &mut past)?;
            let gate = if past.is_empty() { "" } else { "!sampled || " };
            history.extend(past);
            let reset = if self.ungated_reset { "" } else { "rst || " };
            if self.ungated_reset
                && (!history.is_empty() || !self.counters.is_empty() || self.state.is_some())
            {
                return Err(invalid());
            }
            facts += &format!("wire f{i} = {reset}{gate}({f});\n");
            terms.push(format!("f{i}"))
        }
        if !history.is_empty() {
            sv += "reg sampled = 0; always @(posedge clk) sampled <= !rst;\n";
            for i in history {
                sv += &format!(
                    "reg [{}:0] p{i} = 0; always @(posedge clk) p{i} <= rst ? 0 : s{i};\n",
                    widths[i] - 1
                )
            }
        }
        sv += &facts;
        if terms.is_empty() {
            return Err(invalid());
        }
        let kind = if assume { "assume" } else { "assert" };
        let reset = d.reset.as_ref().map_or_else(
            || "1'b0".into(),
            |(name, low)| format!("{}{name}", if *low { "!" } else { "" }),
        );
        sv += &format!(
            "contract: {kind} property (@(posedge clk) {});\nendmodule\nbind {} {id}_monitor {id} (.clk({}), .rst({reset}));\n",
            terms.join(" && "),
            d.top,
            d.clock
        );
        Ok(sv)
    }
}
/// A checked assertion for an external Crisp replay. Only the final
/// obligation may omit its monitor, in which case it checks the RTL goal.
pub struct Obligation<'a> {
    pub name: &'a str,
    pub monitor: Option<&'a Monitor>,
    pub cuts: &'a [String],
    pub uses: &'a [&'a str],
    pub past: &'a [&'a str],
    /// None selects PDR.
    pub induction: Option<u32>,
}
fn composition(
    design: &Design,
    goal: &str,
    steps: &[Obligation<'_>],
) -> io::Result<(String, String)> {
    let mut plan = String::new();
    let mut sv = String::new();
    let mut seen = std::collections::BTreeSet::new();
    for (i, step) in steps.iter().enumerate() {
        let name = step.name;
        if name.is_empty()
            || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
            || step.uses.iter().any(|id| !seen.contains(id))
            || step
                .past
                .iter()
                .any(|id| !steps.iter().any(|s| s.name == *id))
            || !seen.insert(name)
            || step.monitor.is_none() != (i + 1 == steps.len())
        {
            return Err(invalid());
        }
        plan += &format!("\n[obligation {name}]\n");
        if let Some(k) = step.induction {
            plan += &format!("mode kind\ndepth {}\n", k.max(1));
        } else {
            plan += "mode pdr\n";
        }
        let mut deps = std::collections::BTreeSet::new();
        for (kind, ids) in [("use", step.uses), ("past", step.past)] {
            for id in ids {
                if !deps.insert(id) {
                    return Err(invalid());
                }
                plan += &format!("{kind} {id}\n");
            }
        }
        for net in step.cuts {
            if !valid(net) {
                return Err(invalid());
            }
            plan += &format!("cut {net}\n");
        }
        if let Some(m) = step.monitor {
            sv += &m.named(design, false, name)?;
            plan += &format!("property {}.{name}.contract\n", design.top);
        } else {
            plan += &format!("property {goal}\n");
        }
    }
    plan += "\n[files]\n";
    Ok((plan, sv))
}
impl Oracle {
    /// Replay an ordered list of passive assertions with Crisp. Dependencies
    /// for the current cycle must point backward. Raw SALT, SV and solver statuses are never inputs.
    pub fn replay(
        &self,
        goal: &str,
        steps: &[Obligation<'_>],
        certify: bool,
    ) -> io::Result<Verdict> {
        Ok(self
            .try_replay(goal, steps, certify)?
            .unwrap_or(Verdict::Unknown))
    }

    /// None leaves other cuts to try. Some(Unknown) ends a cut search when
    /// the proof is certified but the uncut environment remains unconfirmed.
    pub fn try_replay(
        &self,
        goal: &str,
        steps: &[Obligation<'_>],
        certify: bool,
    ) -> io::Result<Option<Verdict>> {
        // Crisp and the preflight both reject a name that is no assertion.
        if steps.is_empty() || !valid(goal) {
            return Err(invalid());
        }
        let (plan, sv) = composition(&self.design, goal, steps)?;
        self.run_crisp(
            goal,
            &plan,
            (!sv.is_empty()).then_some(sv.as_str()),
            certify,
        )
    }
    /// Export a search circuit. Only candidate cuts have switchable drivers.
    /// Crisp leaves out logic that the goal does not need, and constraints
    /// beyond `rounds`, so a violation in it may be spurious.
    pub fn export_aiger(
        &self,
        goal: &str,
        open: &[String],
        candidates: &[String],
        extra: Option<&Path>,
        rounds: usize,
        out_aig: &Path,
    ) -> io::Result<()> {
        self.export(
            goal,
            open,
            candidates,
            extra,
            Some(rounds),
            out_aig,
            "--export-aiger",
        )
    }

    /// Untrusted route hints from the uncut elaboration.
    pub fn routes(&self, goal: &str, cuts: &[String], out_path: &Path) -> io::Result<()> {
        self.export(goal, &[], cuts, None, None, out_path, "--routes")
    }

    #[allow(clippy::too_many_arguments)]
    fn export(
        &self,
        goal: &str,
        open: &[String],
        candidates: &[String],
        extra: Option<&Path>,
        rounds: Option<usize>,
        out_path: &Path,
        option: &str,
    ) -> io::Result<()> {
        self.command()?;
        if !valid(goal)
            || !open.iter().chain(candidates).all(|s| valid(s))
            || extra.is_some_and(|p| !p.is_absolute() || p.to_string_lossy().contains(['\r', '\n']))
        {
            return Err(invalid());
        }
        let dir = tempfile::tempdir_in(&self.work)?;
        let mut plan = String::new();
        for (name, nets) in [("candidate", candidates), ("open", open)] {
            if name == "open" && nets.is_empty() {
                continue;
            }
            plan += &format!("\n[obligation {name}]\nmode pdr\nproperty {goal}\n");
            for net in nets {
                plan += &format!("cut {net}\n");
            }
        }
        plan += "\n[files]\n";
        self.write_salt(dir.path(), goal, &plan, extra, false)?;
        let mut cmd = Command::new(&self.crisp);
        cmd.current_dir(dir.path())
            .arg(option)
            .arg(std::path::absolute(out_path)?);
        if let Some(rounds) = rounds {
            cmd.args(["--export-rounds", &rounds.to_string()]);
        }
        cmd.arg("proof.salt");
        let out = self.exec(
            &mut cmd,
            if option == "--routes" {
                "routes"
            } else {
                "aiger"
            },
        )?;
        if !out.status.success() {
            return Err(io::Error::other(format!(
                "Crisp export ({}): {}",
                out.status,
                out.stderr.lines().last().unwrap_or("see export log")
            )));
        }
        Ok(())
    }

    fn write_salt(
        &self,
        dir: &Path,
        goal: &str,
        plan: &str,
        extra: Option<&Path>,
        certify: bool,
    ) -> io::Result<()> {
        let d = &self.design;
        let mut salt = format!(
            "[options]\nfrontend slang\nrtl-mode {}\nmode compose\ncertify {}\ngoal {goal}\n",
            if d.relaxed { "relaxed" } else { "strict" },
            if certify { "on" } else { "off" }
        );
        salt += plan;
        for f in &d.files {
            salt += &format!("{}\n", f.display())
        }
        if let Some(path) = extra {
            salt += &format!("{}\n", path.display())
        }
        salt += &format!("\n[design]\ntop {}\nclock {}\n", d.top, d.clock);
        for inc in &d.includes {
            salt += &format!("include {}\n", inc.display())
        }
        for def in &d.defines {
            salt += &format!("define {def}\n")
        }
        if d.initial_reset
            && let Some((name, low)) = &d.reset
        {
            salt += &format!("reset {name} {}\n", if *low { "low" } else { "high" })
        }
        let left = crate::process::remaining().map_or(self.timeout, |d| d.min(self.timeout));
        salt += &format!(
            "\n[resource]\nthread {}\ntimeout {}\n",
            self.jobs.clamp(1, 4),
            left.as_secs().max(1)
        );
        fs::write(dir.join("proof.salt"), salt)
    }

    /// Check at bound 0 that the goal is an assertion, and whether the design
    /// has assumptions. Without this, the verdict is known.
    fn preflight(&self, goal: &str) -> io::Result<Result<bool, Verdict>> {
        let check = self.exec(
            self.command()?
                .args(["--coi", "--property", goal, "--bound", "0"]),
            "preflight",
        )?;
        let status = result(&check, goal);
        if check.status.code() == Some(10) && status.is_some_and(|(_, s)| s == "REFUTED") {
            return Ok(Err(Verdict::Refuted));
        }
        if !check.status.success()
            || !status.is_some_and(|(body, s)| body.starts_with("always ") && s != "ASSUMED")
        {
            return Ok(Err(Verdict::Unknown));
        }
        Ok(Ok(check.stdout.contains(": ASSUMED")))
    }

    /// The verdict of vmc-check on a certificate. Crisp has already run it and
    /// kept its answer. Only a bundle without an answer is checked here.
    fn certified(&self, dir: &Path, goal: &str, stdout: &str) -> io::Result<bool> {
        let cert = dir.join("crisp-out/proof/cert").join(goal);
        let answer = match fs::read_to_string(cert.join("vmc-check.log")) {
            Ok(log) => {
                let line = format!("certificate  {goal}  VERIFIED SAFE");
                if !stdout.lines().any(|l| l.trim_start().starts_with(&line)) {
                    return Ok(false);
                }
                log
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                let lean = run(
                    Command::new(&self.checker)
                        .current_dir(dir)
                        .arg("compose")
                        .arg(cert.join("manifest.json")),
                    self.timeout,
                )?;
                if !lean.status.success() {
                    return Ok(false);
                }
                lean.stdout
            }
            Err(e) => return Err(e),
        };
        fs::write(dir.join("lean.log"), &answer)?;
        Ok(answer.trim() == "VERIFIED SAFE")
    }

    fn run_crisp(
        &self,
        goal: &str,
        plan: &str,
        monitor: Option<&str>,
        certify: bool,
    ) -> io::Result<Option<Verdict>> {
        let certify = certify || monitor.is_some();
        let dir = tempfile::Builder::new()
            .prefix("compose-")
            .tempdir_in(&self.work)?
            .keep();
        if let Some(sv) = monitor {
            fs::write(dir.join("contract.sv"), sv)?;
        }
        self.write_salt(
            &dir,
            goal,
            plan,
            monitor.map(|_| Path::new("contract.sv")),
            certify,
        )?;
        let mut c = Command::new(&self.crisp);
        c.current_dir(&dir)
            .env("CRISP_VMC_CHECK", &self.checker)
            .env("CRISP_EBMC", &self.ebmc)
            .arg("proof.salt");
        if let Some(bin) = self.crisp.parent() {
            for (key, name) in [("CRISP_CADICAL", "cadical"), ("CRISP_SLANG", "slang")] {
                if bin.join(name).is_file() {
                    c.env(key, bin.join(name));
                }
            }
        }
        let out = run(&mut c, self.timeout)?;
        fs::write(
            dir.join("crisp.log"),
            format!("{}\n{}", out.stdout, out.stderr),
        )?;
        let proof = format!("{goal}  proved (composed)");
        if !out.status.success()
            || !out
                .stdout
                .lines()
                .any(|l| l.trim_start().starts_with(&proof))
            || !out
                .stdout
                .lines()
                .any(|l| l.starts_with("1 task, 1 proved, 0 passed, 0 refuted, 0 unknown"))
        {
            return Ok(self
                .preflight(goal)?
                .err()
                .filter(|v| matches!(v, Verdict::Refuted)));
        }
        // The certificate names all assumptions, so the preflight adds nothing.
        let cert = dir.join("crisp-out/proof/cert").join(goal);
        let assumed = if certify {
            if !self.certified(&dir, goal, &out.stdout)? {
                return Ok(None);
            }
            let list = cert.join("assumptions.json");
            let list = fs::read_to_string(list).unwrap_or_default();
            list.split_whitespace().collect::<String>() != "[]"
        } else {
            match self.preflight(goal)? {
                Ok(assumed) => assumed,
                Err(Verdict::Unknown) => return Ok(None),
                Err(verdict) => return Ok(Some(verdict)),
            }
        };
        let feasible = !assumed
            || match self.feasible(certify.then_some(&cert)) {
                Err(e) if certify && e.kind() == ErrorKind::TimedOut => {
                    eprintln!("feasibility: {e}");
                    false
                }
                result => result?,
            };
        if !feasible {
            // Another cut cannot change the full design's assumptions. A
            // different monitor, however, gives a different replay circuit.
            if certify && monitor.is_none() {
                eprintln!("certified safe, but environment feasibility could not be established");
                return Ok(Some(Verdict::Unknown));
            }
            return Ok(None);
        }
        Ok(Some(Verdict::Proved(Proof {
            goal: goal.into(),
            engine: if certify { "crisp+lean" } else { "crisp" },
        })))
    }
}

impl Oracle {
    /// Select inductive facts from a mined pool, then replay them and the
    /// original property on the intact RTL with Lean replay.
    pub fn conserve(
        &self,
        goal: &str,
        signals: &[(String, u8)],
        pool: &malt_counter::mine::Pool,
        certify: bool,
    ) -> io::Result<Verdict> {
        let d = &self.design;
        if !self.goals()?.iter().any(|g| g == goal)
            || !signals.iter().all(|(s, w)| valid(s) && *w > 0)
        {
            return Err(invalid());
        }
        let (reset, low) = d.reset.as_ref().ok_or_else(invalid)?;
        let mut header = "module malt_laws(input logic clk,rst);\n".to_string();
        for (i, (name, w)) in signals.iter().enumerate() {
            header += &format!("wire [{}:0] s{i} = {}.{name};\n", w - 1, d.top);
        }
        let tail = format!(
            "endmodule\nbind {} malt_laws A_malt(.clk({}), .rst({}{reset}));\n",
            d.top,
            d.clock,
            if *low { "!" } else { "" }
        );
        let monitor = |ids: &[usize], search: bool| {
            let mut sv = header.clone();
            let mut held = "held".to_string();
            let mut current = "held".to_string();
            sv += &pool.declarations(ids);
            for &i in ids {
                sv += &format!("wire f{i}=rst || ({});\n", pool.facts()[i].text);
                held += &format!(" && f{i}");
                if pool.facts()[i].depth > 1 {
                    current += &format!(" && f{i}");
                }
            }
            if !search {
                sv += &format!("logic held=1; always_ff @(posedge clk) held <= {held};\n");
            }
            for &i in ids {
                let guard = if search || pool.facts()[i].depth > 1 {
                    String::new()
                } else {
                    format!("!({current}) || ")
                };
                sv += &format!("g{i}: assert property (@(posedge clk) {guard}f{i});\n");
            }
            if !search {
                sv += &format!("contract: assert property (@(posedge clk) {held});\n");
            }
            sv + &tail
        };
        let all = (0..pool.facts().len()).collect::<Vec<_>>();
        let path = self.work.join("proposals.sv");
        fs::write(&path, monitor(&all, true))?;
        let mut cmd = self.command()?;
        cmd.arg(path).args(["--property", goal]);
        for i in &all {
            cmd.arg("--property").arg(format!("{}.A_malt.g{i}", d.top));
        }
        let aig = self.work.join("pool.aag");
        let result = self.exec(
            cmd.args(["--buechi", "--aiger", "--outfile"]).arg(&aig),
            "export",
        )?;
        if !result.status.success() {
            return Err(io::Error::other("could not export candidate circuit"));
        }
        let ids = crate::induction::select(&fs::read_to_string(aig)?, pool)?;
        if ids.is_empty() {
            return Ok(Verdict::Unknown);
        }
        let mut plan = String::new();
        for &i in &ids {
            plan += &format!(
                "\n[obligation g{i}]\nmode kind\ndepth {}\nproperty {}.A_malt.g{i}\n",
                pool.facts()[i].depth,
                d.top
            );
        }
        let deps = ids
            .iter()
            .map(|i| format!("use g{i}\n"))
            .collect::<String>();
        plan += &format!(
            "\n[obligation contract]\nmode kind\ndepth 1\n{deps}property {}.A_malt.contract\n\n[obligation close]\nmode kind\ndepth 1\nuse contract\nproperty {goal}\n\n[files]\n",
            d.top
        );
        Ok(self
            .run_crisp(goal, &plan, Some(&monitor(&ids, false)), certify)?
            .unwrap_or(Verdict::Unknown))
    }
}

#[test]
fn certificates_are_replayed_once() {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().unwrap();
    let work = dir.path().to_owned();
    let tool = |name: &str, body: &str| {
        let path = work.join(name);
        let calls = work.join("calls").display().to_string();
        fs::write(
            &path,
            format!("#!/bin/sh\necho {name} >> {calls}\n{body}\n"),
        )
        .unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
        path
    };
    let o = Oracle {
        design: Design {
            files: vec![work.join("top.sv")],
            top: "top".into(),
            clock: "clk".into(),
            ..Default::default()
        },
        ebmc: tool(
            "ebmc",
            "echo '** Results:'; echo '[top.p] always x: REFUTED'; exit 10",
        ),
        crisp: work.join("crisp"),
        checker: tool("lean", "echo VERIFIED SAFE"),
        work: work.clone(),
        timeout: Duration::from_secs(10),
        jobs: 1,
        bound: 2,
    };
    // One checker verdict suffices, and only a bundle without one is checked.
    // The certificate lists the assumptions, whose feasibility is still open.
    let line = "certificate  top.p  VERIFIED SAFE  cert";
    for (log, line, assumptions, proved, calls) in [
        (
            "echo VERIFIED SAFE > $c/vmc-check.log",
            line,
            "[\n]",
            true,
            "crisp",
        ),
        (":", "certificate  top.p  none", "[]", true, "crisp lean"),
        (
            "echo REJECTED > $c/vmc-check.log",
            line,
            "[]",
            false,
            "crisp",
        ),
        (
            "echo VERIFIED SAFE > $c/vmc-check.log",
            "",
            "[]",
            false,
            "crisp",
        ),
        (
            "echo VERIFIED SAFE > $c/vmc-check.log",
            line,
            "[{}]",
            false,
            "crisp ebmc",
        ),
    ] {
        tool(
            "crisp",
            &format!(
                "c=crisp-out/proof/cert/top.p; mkdir -p $c; printf '{assumptions}' > $c/assumptions.json; {log}\necho '  top.p  proved (composed)'; echo '  {line}'\necho '1 task, 1 proved, 0 passed, 0 refuted, 0 unknown'"
            ),
        );
        let _ = fs::remove_file(work.join("calls"));
        let close = Obligation {
            name: "close",
            monitor: None,
            cuts: &[],
            uses: &[],
            past: &[],
            induction: None,
        };
        let verdict = o.try_replay("top.p", &[close], true).unwrap();
        assert_eq!(
            matches!(verdict, Some(Verdict::Unknown)),
            assumptions == "[{}]"
        );
        assert_eq!(
            matches!(verdict, Some(Verdict::Proved(_))),
            proved,
            "{log} {line}"
        );
        let log = fs::read_to_string(work.join("calls")).unwrap();
        assert_eq!(log.split_whitespace().collect::<Vec<_>>().join(" "), calls);
        if assumptions == "[{}]" {
            // With a monitor the same miss leaves other contracts to try.
            assert!(
                o.run_crisp("top.p", "", Some("module m; endmodule"), true)
                    .unwrap()
                    .is_none()
            );
        }
    }
    // Without a proof, the preflight still refutes at bound 0.
    tool("crisp", "exit 3");
    let steps = [Obligation {
        name: "close",
        monitor: None,
        cuts: &["top.x".into()],
        uses: &[],
        past: &[],
        induction: None,
    }];
    let verdict = o.replay("top.p", &steps, true).unwrap();
    assert!(matches!(verdict, Verdict::Refuted));
    // A killed tool must not reach the refuting preflight, even if it
    // managed to print part of a result before it died.
    tool("crisp", "echo 'top.p  proved (composed)'; kill -KILL $$");
    let err = o.replay("top.p", &steps, true).unwrap_err();
    assert!(crate::process::tool_killed(&err));
    assert!(err.to_string().contains("signal 9"));
    assert!(!crate::process::stopping());
}

#[test]
fn only_a_run_of_the_whole_design_refutes() {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().unwrap();
    let work = dir.path().to_owned();
    let tool = |name: &str, body: &str| {
        let path = work.join(name);
        fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
        path
    };
    let o = Oracle {
        design: Design {
            files: vec![work.join("top.sv")],
            top: "top".into(),
            clock: "clk".into(),
            ..Default::default()
        },
        ebmc: tool("ebmc", "exit 1"),
        // The export has no cut and every constraint, or there is none.
        crisp: tool(
            "crisp",
            &format!(
                "! grep -q '^cut ' proof.salt && [ \"$4\" = {} ] && cat {}/design > $2",
                usize::MAX,
                work.display()
            ),
        ),
        checker: Default::default(),
        work: work.clone(),
        timeout: Duration::from_secs(10),
        jobs: 1,
        bound: 2,
    };
    // A one moves through fourteen latches. It is in latch k in frame k - 1.
    let design = |bad: usize, assumed: Option<usize>| {
        let mut text = format!("aag 14 0 14 0 0 1 {}\n2 0 1\n", assumed.iter().count());
        for q in 2..=14 {
            text += &format!("{} {}\n", 2 * q, 2 * q - 2);
        }
        text += &format!("{bad}\n");
        if let Some(lit) = assumed {
            text += &format!("{lit}\n");
        }
        text += "b0 top.p\n";
        text += if assumed.is_some() { "c0 top.a\n" } else { "" };
        fs::write(work.join("design"), text).unwrap();
    };
    let refuted = |frames| o.refuted("top.p", frames, || false).unwrap();
    let log = || fs::read_to_string(work.join("violation.log")).unwrap();
    // Latch 13 is bad in frame 12, which is beyond the first frames.
    design(26, None);
    assert!(!refuted(8) && log() == "8 frames without a violation\n");
    assert!(refuted(64) && log().ends_with("violation in frame 12, see violation.cex\n"));
    let witness = fs::read_to_string(work.join("violation.cex")).unwrap();
    assert_eq!(witness.lines().count(), 3 + 13 + 1);
    let stopped = o.refuted("top.p", 64, || true).unwrap_err();
    assert_eq!(stopped.kind(), ErrorKind::TimedOut);
    // Nothing is bad in a design that holds.
    design(0, None);
    assert!(!refuted(64) && log() == "64 frames without a violation\n");
    // With an assumption, the run has to go on. It rests once the one is
    // gone, but not if the assumption excludes the frame after the bad one.
    design(26, Some(1));
    assert!(refuted(64));
    design(26, Some(29));
    assert!(!refuted(64) && log().contains("no run goes on from the violation in frame 12"));
    // A design without an export has its first frames in EBMC.
    fs::remove_file(work.join("design")).unwrap();
    assert!(!refuted(64));
    let calls = work.join("calls").display().to_string();
    tool(
        "ebmc",
        &format!(
            "echo \"$@\" > {calls}; echo '** Results:'; echo '[top.p] always x: REFUTED'; exit 10"
        ),
    );
    assert!(refuted(64));
    let args = fs::read_to_string(calls).unwrap();
    assert!(args.contains("--property top.p --bound 2") && !args.contains("--cutpoint"));
}

#[test]
fn composition_edges_and_wide_history() {
    use crate::{Expr, Op};
    let d = Design {
        top: "top".into(),
        clock: "clk".into(),
        ..Default::default()
    };
    let m = Monitor {
        signals: vec![("q".into(), 256), ("d".into(), 256)],
        facts: vec![Expr::signal("s0").binary(Op::Eq, Expr::signal("p1"))],
        ..Default::default()
    };
    let mut steps = [
        Obligation {
            name: "a",
            monitor: Some(&m),
            cuts: &[],
            uses: &[],
            past: &["b"],
            induction: None,
        },
        Obligation {
            name: "b",
            monitor: Some(&m),
            cuts: &[],
            uses: &[],
            past: &["a", "b"],
            induction: None,
        },
        Obligation {
            name: "close",
            monitor: None,
            cuts: &[],
            uses: &["a", "b"],
            past: &[],
            induction: None,
        },
    ];
    let (salt, sv) = composition(&d, "top.goal", &steps).unwrap();
    assert!(salt.contains("use a\nuse b\n") && salt.contains("past a\npast b\n"));
    assert!(sv.contains("reg [255:0] p1") && sv.contains("rst || !sampled"));
    for bad in [&["a", "a"][..], &["missing"], &["close"]] {
        steps[2].uses = bad;
        assert!(composition(&d, "top.goal", &steps).is_err());
    }
}
