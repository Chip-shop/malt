//! Symbolic safety automata. A letter is a bit set of predicates.
//! The dead state is implicit. Rejection outranks all ordinary edges.
pub mod predicates;
use cadical_sys::{Limit, Lit, Solver, Status};
use std::collections::BTreeMap;

/// One predicate bitset per cycle, optionally pinning the first bad cycle.
#[derive(Clone, Debug)]
pub struct Sample {
    pub letters: Vec<u128>,
    pub positive: bool,
    pub bad_cycle: Option<usize>,
}
/// Bounds for SAT search. Canonical mode orders reachable states by exact BFS.
#[derive(Clone, Copy, Debug)]
pub struct Options {
    pub max_states: usize,
    pub cubes: usize,
    pub canonical: bool,
    pub literals_per_cube: usize,
    pub minimize: bool,
    pub steps: u32,
    pub focus: usize,
}
impl Default for Options {
    fn default() -> Self {
        Self {
            max_states: 5,
            cubes: 2,
            canonical: true,
            literals_per_cube: 4,
            minimize: true,
            steps: 500_000,
            focus: 4,
        }
    }
}
#[derive(Debug, Clone)]
pub struct Cube {
    pub mask: u128,
    pub bits: u128,
}
#[derive(Debug, Clone)]
pub struct Machine {
    /// For each source, destination guards including reject at index states.
    pub edges: Vec<Vec<Vec<Cube>>>,
    pub priority: Vec<usize>,
    pub focused: bool,
    /// Neither polarity of a history literal holds at the first sample.
    pub history: u128,
}
impl Machine {
    /// Prefer a set-dominant latch when the entry and exit events overlap.
    /// This keeps the active obligation in force on a simultaneous restart.
    /// Never override a labeled trace or a pinned failure cycle.
    pub fn prefer_set(&mut self, samples: &[Sample]) {
        if self.edges.len() != 2 || !self.edges[0][2].is_empty() || self.edges[1][2].is_empty() {
            return;
        }
        if let ([set], [clear]) = (self.edges[0][1].as_slice(), self.edges[1][0].as_slice())
            && set.mask.is_power_of_two()
            && clear.mask.is_power_of_two()
            && set.mask & (clear.mask | self.history) == 0
        {
            let mut next = self.clone();
            next.edges[1][0][0].mask |= set.mask;
            next.edges[1][0][0].bits |= set.mask ^ set.bits;
            if samples.iter().all(|s| next.matches(s)) {
                *self = next;
            }
        }
    }
    pub fn cost(&self) -> usize {
        self.edges
            .iter()
            .flatten()
            .flatten()
            .map(|c| 1 + c.mask.count_ones() as usize)
            .sum()
    }
    pub fn reject(&self, letters: &[u128]) -> Option<usize> {
        let mut q = 0;
        for (t, &x) in letters.iter().enumerate() {
            let hit = |d: usize| {
                self.edges[q][d]
                    .iter()
                    .any(|c| (t > 0 || c.mask & self.history == 0) && x & c.mask == c.bits)
            };
            if hit(self.edges.len()) {
                return Some(t);
            }
            if let Some(&d) = self.priority.iter().find(|&&d| hit(d)) {
                q = d
            }
        }
        None
    }
    pub fn matches(&self, s: &Sample) -> bool {
        let bad = self.reject(&s.letters);
        match s.bad_cycle {
            Some(t) => !s.positive && bad == Some(t),
            None => s.positive == bad.is_none(),
        }
    }
}
#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    Invalid,
    Conflict,
    Bound,
    Budget,
}
fn one(s: &mut Solver, n: usize) -> Vec<Lit> {
    let xs: Vec<_> = (0..n).map(|_| s.fresh()).collect();
    s.clause(&xs);
    for (i, &a) in xs.iter().enumerate() {
        for &b in &xs[..i] {
            s.clause(&[!a, !b])
        }
    }
    xs
}
fn all(s: &mut Solver, x: &[Lit]) -> Lit {
    let y = s.fresh();
    let mut clause = vec![y];
    for &a in x {
        s.clause(&[!y, a]);
        clause.push(!a)
    }
    s.clause(&clause);
    y
}
fn any(s: &mut Solver, x: &[Lit]) -> Lit {
    !all(s, &x.iter().map(|&a| !a).collect::<Vec<_>>())
}

// Unary cardinality prefixes. Only forward implications are necessary:
// setting output k to false forbids k+1 true inputs.
fn thresholds(s: &mut Solver, inputs: &[Lit], cap: usize) -> Vec<Lit> {
    let mut prev: Vec<Lit> = vec![];
    for &lit in inputs {
        let current: Vec<_> = (0..(prev.len() + 1).min(cap)).map(|_| s.fresh()).collect();
        for (k, &out) in current.iter().enumerate() {
            if k < prev.len() {
                s.clause(&[!prev[k], out])
            }
            if k == 0 {
                s.clause(&[!lit, out])
            } else {
                s.clause(&[!prev[k - 1], !lit, out])
            }
        }
        prev = current;
    }
    prev
}
struct GuardCube {
    enabled: Lit,
    terms: Vec<(usize, Lit, Lit)>,
}
impl GuardCube {
    fn new(s: &mut Solver, bits: &[usize]) -> Self {
        let enabled = s.fresh();
        let terms = bits
            .iter()
            .map(|&i| {
                let a = s.fresh();
                let b = s.fresh();
                s.clause(&[!a, !b]);
                s.clause(&[!a, enabled]);
                s.clause(&[!b, enabled]);
                (i, a, b)
            })
            .collect();
        Self { enabled, terms }
    }
    fn hit(&self, s: &mut Solver, x: u128, missing: u128) -> Lit {
        let mut conditions = vec![self.enabled];
        for &(i, a, b) in &self.terms {
            if missing >> i & 1 != 0 {
                conditions.extend([!a, !b]);
                continue;
            }
            conditions.push(if x >> i & 1 == 0 { !a } else { !b })
        }
        all(s, &conditions)
    }
    fn decode(&self, s: &Solver) -> Option<Cube> {
        if !s.val(self.enabled)? {
            return None;
        }
        let mut c = Cube { mask: 0, bits: 0 };
        for &(i, a, b) in &self.terms {
            if s.val(a)? {
                c.bits |= 1 << i
            }
            if s.val(b)? {
                c.mask |= 1 << i
            }
        }
        c.mask |= c.bits;
        Some(c)
    }
}
type Row = Vec<Vec<Lit>>;
struct Encoding {
    s: Solver,
    guards: Vec<Vec<Vec<GuardCube>>>,
    before: Row,
    delta: Vec<Row>,
    slots: BTreeMap<(u128, u128), usize>,
    history: u128,
    prefixes: BTreeMap<(usize, usize), usize>,
    at: Row,
}
impl Encoding {
    fn new(n: usize, o: Options, bits: &[usize], samples: &[Sample], history: u128) -> Self {
        let mut s = Solver::default();
        let yes = s.fresh();
        s.clause(&[yes]);
        // A free total priority order on noninitial destinations, independent of BFS.
        let mut before = vec![vec![!yes; n]; n];
        for a in 0..n {
            for b in a + 1..n {
                let win = if a == 0 || !o.canonical {
                    yes
                } else {
                    s.fresh()
                };
                before[a][b] = win;
                before[b][a] = !win;
                for prior in before.iter().take(a).skip(1) {
                    let (x, y, z) = (prior[a], win, prior[b]);
                    s.clause(&[!x, !y, z]);
                    s.clause(&[x, y, !z]);
                }
            }
        }
        let guards = (0..n)
            .map(|q| {
                (0..=n)
                    .map(|d| {
                        let mut cubes: Vec<GuardCube> = vec![];
                        if q != d {
                            for _ in 0..o.cubes {
                                let cube = GuardCube::new(&mut s, bits);
                                if bits.len() > o.literals_per_cube {
                                    let lits: Vec<_> =
                                        cube.terms.iter().flat_map(|&(_, a, b)| [a, b]).collect();
                                    let limit = thresholds(&mut s, &lits, o.literals_per_cube + 1);
                                    s.clause(&[!limit[o.literals_per_cube]]);
                                }
                                if let Some(last) = cubes.last() {
                                    s.clause(&[!cube.enabled, last.enabled])
                                }
                                cubes.push(cube)
                            }
                        }
                        cubes
                    })
                    .collect()
            })
            .collect();
        let mask = bits.iter().fold(0, |m, i| m | 1u128 << i);
        let mut slots = BTreeMap::new();
        for sample in samples {
            for (i, x) in sample
                .letters
                .iter()
                .take(sample.bad_cycle.map_or(usize::MAX, |t| t + 1))
                .enumerate()
            {
                let next = slots.len();
                slots
                    .entry((x & mask, if i == 0 { history } else { 0 }))
                    .or_insert(next);
            }
        }
        let mut letters = vec![(0, 0); slots.len()];
        for (&x, &i) in &slots {
            letters[i] = x
        }
        let mut e = Self {
            s,
            guards,
            before,
            delta: vec![],
            slots,
            history,
            prefixes: BTreeMap::new(),
            at: vec![vec![yes]],
        };
        let mut seen = vec![!yes; n];
        seen[0] = yes;
        for q in 0..n {
            if o.canonical {
                e.s.clause(&[seen[q]])
            }
            let mut row = vec![];
            for &(x, missing) in &letters {
                let next = e.transition(q, x, missing);
                if o.canonical {
                    for d in (1..n).rev() {
                        e.s.clause(&[!next[d], seen[d - 1]]);
                        seen[d] = any(&mut e.s, &[seen[d], next[d]])
                    }
                }
                row.push(next);
            }
            e.delta.push(row)
        }
        e
    }
    fn transition(&mut self, q: usize, x: u128, missing: u128) -> Vec<Lit> {
        let n = self.guards.len();
        let mut hits = vec![];
        for cubes in &self.guards[q] {
            let matches: Vec<_> = cubes
                .iter()
                .map(|c| c.hit(&mut self.s, x, missing))
                .collect();
            hits.push(any(&mut self.s, &matches));
        }
        let next = one(&mut self.s, n + 1);
        self.s.clause(&[!hits[n], next[n]]);
        self.s.clause(&[hits[n], !next[n]]);
        for d in 0..n {
            if d != q {
                self.s.clause(&[!next[d], hits[d]])
            }
            for (r, &h) in hits[..n].iter().enumerate() {
                if r != d {
                    if d == q {
                        self.s.clause(&[!next[d], !h])
                    } else {
                        self.s.clause(&[!next[d], !h, self.before[d][r]])
                    }
                }
            }
        }
        next
    }
    fn constrain(&mut self, t: &Sample, mask: u128) {
        let n = self.guards.len();
        let mut node = 0;
        for (i, &x) in t.letters.iter().enumerate() {
            let l = self.slots[&(x & mask, if i == 0 { self.history } else { 0 })];
            let parent = node;
            node = *self.prefixes.entry((node, l)).or_insert_with(|| {
                let after = one(&mut self.s, n + 1);
                for (q, &active) in self.at[parent].iter().enumerate() {
                    if q == n {
                        self.s.clause(&[!active, after[n]])
                    } else {
                        for (&a, &b) in self.delta[q][l].iter().zip(&after) {
                            self.s.clause(&[!active, !a, b]);
                        }
                    }
                }
                self.at.push(after);
                self.at.len() - 1
            });
            if t.bad_cycle == Some(i) {
                break;
            }
            if t.bad_cycle.is_some() {
                self.s.clause(&[!self.at[node][n]])
            }
        }
        let dead = self.at[node][n];
        self.s.clause(&[if t.positive { !dead } else { dead }]);
    }
    fn decode(&self, focused: bool) -> Machine {
        let mut priority: Vec<_> = (0..self.guards.len()).collect();
        priority.sort_by_key(|&d| {
            self.before[d]
                .iter()
                .filter(|&&x| self.s.val(x) == Some(false))
                .count()
        });
        let edges = self
            .guards
            .iter()
            .map(|row| {
                row.iter()
                    .map(|cs| cs.iter().filter_map(|c| c.decode(&self.s)).collect())
                    .collect()
            })
            .collect();
        Machine {
            edges,
            priority,
            focused,
            history: self.history,
        }
    }
}
/// Fit up to 128 binary predicates. The default search tries a focused
/// alphabet first and checks every decoded machine against all samples.
pub fn learn(samples: &[Sample], width: usize, o: Options) -> Result<Machine, Failure> {
    if width > 128
        || samples.is_empty()
        || samples.iter().any(|t| {
            t.letters.is_empty()
                || t.bad_cycle
                    .is_some_and(|i| t.positive || i >= t.letters.len())
                || t.letters.iter().any(|x| width < 128 && x >> width != 0)
        })
    {
        return Err(Failure::Invalid);
    }
    let mut bits: Vec<_> = (0..width).collect();
    if o.focus > 0 && width > o.focus {
        // Rank by absolute difference between bad endpoints and positive cycles.
        bits.sort_by_cached_key(|&b| {
            let (mut p, mut n, mut pc, mut nc) = (0i128, 0i128, 0i128, 0i128);
            for t in samples {
                if t.positive {
                    for x in &t.letters {
                        p += ((x >> b) & 1) as i128;
                        pc += 1
                    }
                } else {
                    n += ((t.letters[t.bad_cycle.unwrap_or(t.letters.len() - 1)] >> b) & 1) as i128;
                    nc += 1
                }
            }
            -(p * nc - n * pc).abs()
        });
        if let Ok(m) = search(samples, &bits[..o.focus], o, true, 0) {
            return Ok(m);
        }
    }
    search(samples, &bits, o, false, 0)
}
fn search(
    samples: &[Sample],
    bits: &[usize],
    o: Options,
    focused: bool,
    history: u128,
) -> Result<Machine, Failure> {
    let mask = bits.iter().fold(0, |m, i| m | 1u128 << i);
    for t in samples.iter().filter(|t| !t.positive) {
        let len = t.bad_cycle.map_or(t.letters.len(), |t| t + 1);
        if samples.iter().any(|p| {
            let safe = p
                .bad_cycle
                .unwrap_or(if p.positive { p.letters.len() } else { 0 });
            safe >= len
                && p.letters
                    .iter()
                    .zip(&t.letters)
                    .take(len)
                    .all(|(a, b)| (a ^ b) & mask == 0)
        }) {
            return Err(Failure::Conflict);
        }
    }
    let mut budget = o.steps;
    for n in 1..=o.max_states {
        let mut e = Encoding::new(n, o, bits, samples, history);
        e.constrain(&samples[0], mask);
        let mut best = None;
        let mut cost_limits = vec![];
        loop {
            if budget == 0 {
                return Err(Failure::Budget);
            }
            let steps = budget.min(100_000);
            e.s.limit(Limit::Conflicts, steps as i32);
            match e.s.solve() {
                Status::Unknown => {
                    budget -= steps;
                    continue;
                }
                Status::Unsat => {
                    if let Some(m) = best {
                        return Ok(m);
                    } else {
                        break;
                    }
                }
                Status::Sat => {
                    let m = e.decode(focused);
                    if let Some(wrong) = samples.iter().find(|s| !m.matches(s)) {
                        e.constrain(wrong, mask)
                    } else {
                        let cost = m.cost();
                        if !o.minimize || cost == 0 {
                            return Ok(m);
                        }
                        if cost_limits.is_empty() {
                            let terms: Vec<_> = e
                                .guards
                                .iter()
                                .flatten()
                                .flatten()
                                .flat_map(|c| {
                                    std::iter::once(c.enabled)
                                        .chain(c.terms.iter().flat_map(|&(_, a, b)| [a, b]))
                                })
                                .collect();
                            cost_limits = thresholds(&mut e.s, &terms, cost);
                        }
                        e.s.clause(&[!cost_limits[cost - 1]]);
                        best = Some(m)
                    }
                }
            }
            budget -= 1;
        }
    }
    Err(Failure::Bound)
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn canonical_complete() {
        for labels in 0..256 {
            let samples: Vec<_> = (0..8)
                .map(|i| Sample {
                    letters: vec![i >> 2, i >> 1 & 1, i & 1],
                    positive: labels >> i & 1 == 1,
                    bad_cycle: None,
                })
                .collect();
            let run = |canonical| {
                learn(
                    &samples,
                    1,
                    Options {
                        canonical,
                        max_states: 3,
                        ..Default::default()
                    },
                )
                .map(|m| (m.edges.len(), m.cost()))
            };
            assert_eq!(run(true), run(false));
        }
    }
    #[test]
    fn pinned_noisy_count() {
        let mut samples = vec![];
        for seed in 0..16 {
            for len in 1..=4 {
                samples.push(Sample {
                    letters: (0..len).map(|i| 1 | (((i + seed) % 8) << 1)).collect(),
                    positive: len < 4,
                    bad_cycle: (len == 4).then_some(3),
                })
            }
        }
        let m = learn(
            &samples,
            4,
            Options {
                focus: 2,
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(m.edges.len(), 4);
        assert!(samples.iter().all(|s| m.matches(s)));
        samples[0].positive = false;
        assert_eq!(
            learn(&samples, 4, Options::default()).unwrap_err(),
            Failure::Conflict
        );
    }
}

#[test]
fn random_bfs_parity() {
    let mut seed = 17u64;
    let mut draw = |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed as usize % n
    };
    let mut solved = [0; 6];
    let mut blocked = [0; 6];
    for trial in 0..600 {
        let n = 2 + trial % 4;
        let hidden = n + draw(2);
        let edges: Vec<_> = (0..4 * hidden)
            .map(|_| if draw(5) == 0 { hidden } else { draw(hidden) })
            .collect();
        let labeled = draw(5) < 3;
        let count = if labeled {
            12 + draw(24)
        } else {
            4 + draw(2 * n + 2)
        };
        let mut samples = vec![];
        for _ in 0..count {
            let mut letters = vec![];
            let mut state = 0;
            for _ in 0..2 + draw(n + 2) {
                let symbol = draw(4);
                letters.push(symbol as u128);
                if labeled {
                    state = edges[4 * state + symbol];
                    if state == hidden {
                        break;
                    }
                }
            }
            samples.push(Sample {
                letters,
                positive: if labeled {
                    state != hidden
                } else {
                    draw(2) == 0
                },
                bad_cycle: None,
            })
        }
        let options = Options {
            max_states: n,
            cubes: 1 + draw(2),
            literals_per_cube: 1 + draw(2),
            focus: 0,
            ..Default::default()
        };
        let run = |canonical| {
            learn(
                &samples,
                2,
                Options {
                    canonical,
                    ..options
                },
            )
            .map(|m| {
                assert!(samples.iter().all(|t| m.matches(t)));
                (m.edges.len(), m.cost())
            })
        };
        let bfs = run(true);
        assert_eq!(bfs, run(false), "trial {trial}");
        match bfs {
            Ok((states, _)) => solved[states] += 1,
            Err(Failure::Bound) => blocked[n] += 1,
            Err(Failure::Conflict) => (),
            other => panic!("{other:?}"),
        }
    }
    println!("solved {solved:?} blocked {blocked:?}");
    assert!(solved[3..].iter().all(|&n| n > 0) && blocked[5] > 0)
}
