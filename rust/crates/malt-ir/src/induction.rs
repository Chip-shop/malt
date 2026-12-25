//! Two consecutive arbitrary cycles of EBMC's candidate AIG. This solver
//! only chooses lemmas. Crisp independently proves base, step and goal.
use cadical_sys::{Limit, Lit, Solver, Status};
use malt_counter::mine::Pool;
use std::{collections::BTreeSet, io};

struct Step {
    solver: Solver,
    bad: Vec<[Lit; 2]>,
}
fn numbers(s: &str) -> io::Result<Vec<usize>> {
    s.split_whitespace()
        .map(|n| n.parse().map_err(io::Error::other))
        .collect()
}
impl Step {
    fn read(src: &str, count: usize) -> io::Result<Self> {
        let invalid = || io::Error::other("invalid candidate AIG");
        let mut lines = src.lines();
        let h = numbers(
            lines
                .next()
                .and_then(|s| s.strip_prefix("aag "))
                .ok_or_else(invalid)?,
        )?;
        let &[m, i, l, o, a, b, c] = h.as_slice() else {
            return Err(invalid());
        };
        if b != count + 1 || m > src.len() {
            return Err(invalid());
        }
        let mut solver = Solver::default();
        let vars = (0..=m)
            .map(|_| [solver.fresh(), solver.fresh()])
            .collect::<Vec<_>>();
        let at = |x: usize, t: usize| -> io::Result<Lit> {
            let v = vars.get(x / 2).ok_or_else(invalid)?[t];
            Ok(if x & 1 == 0 { v } else { !v })
        };
        for x in vars[0] {
            solver.clause(&[!x]);
        }
        let mut lines = lines.skip(i);
        for _ in 0..l {
            let row = numbers(lines.next().ok_or_else(invalid)?)?;
            let &[x, y, ..] = row.as_slice() else {
                return Err(invalid());
            };
            let (u, v) = (at(x, 1)?, at(y, 0)?);
            solver.clause(&[!u, v]);
            solver.clause(&[u, !v]);
        }
        let mut bad = vec![];
        let mut lines = lines.skip(o);
        for k in 0..b + c {
            let x = lines
                .next()
                .ok_or_else(invalid)?
                .parse()
                .map_err(io::Error::other)?;
            let pair = [at(x, 0)?, at(x, 1)?];
            if k < b {
                bad.push(pair)
            } else {
                for v in pair {
                    solver.clause(&[v]);
                }
            }
        }
        for _ in 0..a {
            let row = numbers(lines.next().ok_or_else(invalid)?)?;
            let &[x, y, z] = row.as_slice() else {
                return Err(invalid());
            };
            for t in 0..2 {
                let (u, v, w) = (at(x, t)?, at(y, t)?, at(z, t)?);
                solver.clause(&[!u, v]);
                solver.clause(&[!u, w]);
                solver.clause(&[u, !v, !w]);
            }
        }
        Ok(Self { solver, bad })
    }
    fn ask(&mut self, goal: usize, given: &BTreeSet<usize>, limit: i32) -> Option<BTreeSet<usize>> {
        let s = &mut self.solver;
        if goal == 0 {
            s.assume(!self.bad[0][0]);
        }
        s.assume(self.bad[goal][1]);
        for &i in given {
            s.assume(!self.bad[i][0]);
            if goal == 0 {
                s.assume(!self.bad[i][1]);
            }
        }
        s.limit(Limit::Conflicts, limit);
        if s.solve() != Status::Unsat {
            return None;
        }
        Some(
            given
                .iter()
                .copied()
                .filter(|&i| s.failed(!self.bad[i][0]) || goal == 0 && s.failed(!self.bad[i][1]))
                .collect(),
        )
    }
}

pub fn select(src: &str, pool: &Pool) -> io::Result<Vec<usize>> {
    let mut step = Step::read(src, pool.facts().len())?;
    let mut live = (1..step.bad.len()).collect::<BTreeSet<_>>();
    let standalone = |i: usize| pool.facts()[i - 1].depth > 1;
    let large = live.iter().any(|&i| standalone(i));
    if large {
        live.retain(|&i| pool.facts()[i - 1].focus);
    }
    let limit = |i: usize| {
        if large && (i == 0 || pool.facts()[i - 1].array) {
            350000
        } else {
            30000
        }
    };
    loop {
        let n = live.len();
        for i in live.clone() {
            if !standalone(i) && step.ask(i, &live, limit(i)).is_none() {
                live.remove(&i);
            }
        }
        eprintln!("induction: {} of {n}", live.len());
        if n == live.len() {
            break;
        }
    }
    let mut pending = vec![0];
    let mut seen = BTreeSet::new();
    while let Some(i) = pending.pop() {
        if !seen.insert(i) || (i != 0 && standalone(i)) {
            continue;
        }
        let Some(mut core) = step.ask(i, &live, limit(i)) else {
            return Ok(vec![]);
        };
        for j in core.clone() {
            let mut reduced = core.clone();
            reduced.remove(&j);
            if let Some(smaller) = step.ask(i, &reduced, 5000) {
                core = smaller
            }
        }
        pending.extend(core);
    }
    seen.remove(&0);
    for i in seen.clone() {
        let mut reduced = seen.clone();
        reduced.remove(&i);
        if step.ask(0, &reduced, 60000).is_some()
            && reduced
                .iter()
                .all(|&k| standalone(k) || step.ask(k, &reduced, 60000).is_some())
        {
            seen = reduced
        }
    }
    eprintln!("selected {seen:?}");
    Ok(seen.into_iter().map(|i| i - 1).collect())
}

#[test]
fn induction_queries_do_not_share_assumptions() {
    // The goal latch follows an unconstrained latch that keeps its value.
    let mut step = Step::read("aag 2 0 2 0 0 2 0\n2 4\n4 4\n2\n4\n", 1).unwrap();
    let given = BTreeSet::from([1]);
    assert_eq!(step.ask(0, &given, 100), Some(given.clone()));
    assert!(step.ask(0, &BTreeSet::new(), 100).is_none());
    assert_eq!(step.ask(1, &given, 100), Some(given));
}
