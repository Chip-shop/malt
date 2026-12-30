//! Finite trace synthesis. Learn implications from positive extrema,
//! then cover negative traces. Exact e-classes survive trace refinement.
pub mod graph;
use graph::{Graph, Node};
use malt_automaton::{Machine, Options, Sample};
use malt_ir::{Expr, Op, Value, formal::Monitor};
use std::collections::{HashMap, HashSet};

/// Each trace is a label and a sequence of rows in signal order.
/// A positive trace must be accepted at every cycle.
#[derive(Debug, Clone)]
pub struct Examples {
    pub signals: Vec<(String, u8)>,
    pub traces: Vec<(bool, Vec<Vec<u64>>)>,
}
impl Examples {
    /// Parse a MALT trace set with 1–64 bit signals and hexadecimal samples.
    pub fn parse(src: &str) -> Result<Self, &'static str> {
        let mut w = src.split_ascii_whitespace();
        let number = |v: Option<&str>| v.and_then(|s| s.parse::<usize>().ok()).ok_or("bad number");
        if w.next() != Some("signals") {
            return Err("missing signals");
        }
        let mut signals = vec![];
        for _ in 0..number(w.next())? {
            let name = w.next().ok_or("signal name")?.into();
            let width = number(w.next())?;
            if !(1..=64).contains(&width) {
                return Err("width");
            }
            signals.push((name, width as u8));
        }
        let mut traces = vec![];
        while let Some(t) = w.next() {
            if t != "trace" {
                return Err("trace header");
            }
            let positive = match w.next() {
                Some("+") => true,
                Some("-") => false,
                _ => return Err("label"),
            };
            let mut rows = vec![];
            for _ in 0..number(w.next())? {
                let mut row = vec![];
                for &(_, width) in &signals {
                    let x = u64::from_str_radix(w.next().ok_or("missing value")?, 16)
                        .map_err(|_| "hex value")?;
                    if width < 64 && x >> width != 0 {
                        return Err("truncated value");
                    }
                    row.push(x)
                }
                rows.push(row)
            }
            if rows.is_empty() {
                return Err("empty trace");
            }
            traces.push((positive, rows))
        }
        Ok(Self { signals, traces })
    }
}
type Frame<'a> = (&'a [u64], Option<&'a [u64]>);
fn frames(rows: &[Vec<u64>]) -> impl Iterator<Item = Frame<'_>> {
    rows.iter()
        .enumerate()
        .map(|(i, r)| (r.as_slice(), i.checked_sub(1).map(|j| rows[j].as_slice())))
}
/// Unsigned expression over the current and previous row.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Word {
    Var(usize),
    Past(usize),
    Constant(u128),
    Bin(Op, Box<Self>, Box<Self>),
}
impl Word {
    fn uses(&self, columns: &[usize]) -> bool {
        match self {
            Self::Var(i) | Self::Past(i) => columns.contains(i),
            Self::Bin(_, a, b) => a.uses(columns) || b.uses(columns),
            Self::Constant(_) => false,
        }
    }

    fn bin(&self, op: Op, r: &Self) -> Self {
        Self::Bin(op, Box::new(self.clone()), Box::new(r.clone()))
    }
    fn cost(&self) -> usize {
        match self {
            Self::Bin(_, l, r) => 1 + l.cost() + r.cost(),
            Self::Past(_) => 2,
            _ => 1,
        }
    }
    fn value(&self, f: Frame<'_>) -> Option<u128> {
        match self {
            Self::Var(i) => Some(f.0[*i] as u128),
            Self::Past(i) => Some(f.1?[*i] as u128),
            Self::Constant(x) => Some(*x),
            Self::Bin(op, a, b) => {
                let (a, b) = (a.value(f)?, b.value(f)?);
                match op {
                    Op::Mul => a.checked_mul(b),
                    Op::Add => a.checked_add(b),
                    Op::BitAnd => Some(a & b),
                    Op::Xor => Some(a ^ b),
                    Op::Eq => Some((a == b) as u128),
                    Op::Le => Some((a <= b) as u128),
                    Op::Lt => Some((a < b) as u128),
                    _ => None,
                }
            }
        }
    }
    fn intern(&self, g: &mut Graph) -> usize {
        let n = match self {
            Self::Var(i) => Node::Input(*i, 128),
            Self::Past(i) => Node::Past(Self::Var(*i).intern(g), 1),
            Self::Constant(x) => Node::Const(Value::new(128, *x).unwrap()),
            Self::Bin(op, a, b) => Node::Binary(*op, a.intern(g), b.intern(g)),
        };
        g.insert(n).unwrap()
    }
}
#[derive(Debug, Clone)]
pub struct Clause {
    pub guard: Vec<(Word, bool)>,
    pub test: Word,
}
impl Clause {
    fn binary_field(&self) -> Option<usize> {
        use Word::*;
        let field = match &self.test {
            Bin(Op::Le, v, k) if matches!(**k,Constant(x) if x.is_power_of_two()) => v,
            Bin(Op::Eq, masked, zero) if **zero == Constant(0) => match masked.as_ref() {
                Bin(Op::BitAnd, v, k) if matches!(**k,Constant(x) if x & (x+1) == 0) => v,
                _ => return None,
            },
            _ => return None,
        };
        if let Var(i) = **field { Some(i) } else { None }
    }

    fn cost(&self) -> usize {
        self.test.cost() + self.guard.iter().map(|(t, _)| 1 + t.cost()).sum::<usize>()
    }
    fn fails(&self, f: Frame<'_>) -> bool {
        self.guard
            .iter()
            .all(|(w, b)| w.value(f) == Some(*b as u128))
            && self.test.value(f) == Some(0)
    }
}
/// A conjunction of guarded facts or a finite safety machine.
#[derive(Debug, Clone)]
pub enum Rule {
    Clauses(Vec<Clause>),
    Automaton(Vec<Word>, Machine),
}
fn expr(w: &Word) -> Expr {
    match w {
        Word::Var(i) => Expr::signal(format!("s{i}")),
        Word::Past(i) => Expr::signal(format!("p{i}")),
        Word::Constant(x) => Expr::Const(Value::new(128, *x).unwrap()),
        Word::Bin(op, a, b) => {
            let wide = |x: &Word| Expr::ZeroExtend(expr(x).into(), 128);
            wide(a).binary(*op, wide(b))
        }
    }
}
/// Convert overlapping guards in the solver's priority order. Stuttering
/// is the default and a rejection is checked before the state update.
fn state_monitor(c: &mut Monitor, words: &[Word], m: &malt_automaton::Machine) {
    let states = m.edges.len();
    let width = (usize::BITS - (states - 1).leading_zeros()).max(1) as u8;
    let state = Expr::signal(format!("s{}", c.signals.len() + c.counters.len()));
    let number = |i: usize| Expr::Const(Value::new(width, i as u128).unwrap());
    let guard = |cubes: &[malt_automaton::Cube]| {
        cubes
            .iter()
            .map(|cube| {
                words
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| cube.mask >> i & 1 != 0)
                    .map(|(i, w)| {
                        let x = expr(w);
                        if cube.bits >> i & 1 == 0 {
                            Expr::Not(x.into())
                        } else {
                            x
                        }
                    })
                    .reduce(|a, b| a.binary(Op::And, b))
                    .unwrap_or(Expr::Const(Value::new(1, 1).unwrap()))
            })
            .reduce(|a, b| a.binary(Op::Or, b))
    };
    let mut next = state.clone();
    for (q, row) in m.edges.iter().enumerate() {
        let active = state.clone().binary(Op::Eq, number(q));
        if let Some(bad) = guard(&row[states]) {
            c.facts
                .push(Expr::Not(active.clone().binary(Op::And, bad).into()))
        }
        for &d in m.priority.iter().rev() {
            if let Some(take) = guard(&row[d]) {
                next = Expr::Mux(
                    active.clone().binary(Op::And, take).into(),
                    number(d).into(),
                    next.into(),
                );
            }
        }
    }
    c.state = Some((width, next));
}
impl Rule {
    /// Lower a learned rule to passive SVA monitor logic. Supply the original
    /// signal order and any derived counter columns used during learning.
    pub fn monitor(self, mut c: Monitor) -> Monitor {
        let cs = match self {
            Rule::Automaton(words, m) => {
                state_monitor(&mut c, &words, &m);
                return c;
            }
            Rule::Clauses(cs) => cs,
        };
        for clause in cs {
            let mut fact = expr(&clause.test);
            for (v, positive) in &clause.guard {
                let w = expr(v);
                let inactive = if *positive { Expr::Not(w.into()) } else { w };
                fact = inactive.binary(Op::Or, fact)
            }
            c.facts.push(fact)
        }
        c
    }

    pub fn accepts(&self, rows: &[Vec<u64>]) -> bool {
        match self {
            Self::Clauses(cs) => !frames(rows).any(|f| cs.iter().any(|c| c.fails(f))),
            Self::Automaton(words, m) => m.reject(&letters(rows, words)).is_none(),
        }
    }
    pub fn separates(&self, data: &Examples) -> bool {
        data.traces.iter().all(|(p, t)| *p == self.accepts(t))
    }
}
fn letters(rows: &[Vec<u64>], words: &[Word]) -> Vec<u128> {
    frames(rows)
        .map(|f| {
            words.iter().enumerate().fold(0, |x, (i, w)| {
                x | ((w.value(f).unwrap_or(0) != 0) as u128) << i
            })
        })
        .collect()
}
struct Cover<'a> {
    required: &'a [usize],
    targets_only: bool,
    positive: Vec<Frame<'a>>,
    negative: Vec<&'a [Vec<u64>]>,
    best: HashMap<Vec<u64>, Clause>,
    seen: HashSet<Vec<u128>>,
}
impl Cover<'_> {
    fn offer(&mut self, guard: &[(Word, bool)], test: Word) {
        if !self.required.is_empty()
            && !test.uses(self.required)
            && (self.targets_only || !guard.iter().any(|(w, _)| w.uses(self.required)))
        {
            return;
        }
        let c = Clause {
            guard: guard.to_vec(),
            test,
        };
        if !self.positive.iter().any(|&f| c.fails(f)) {
            self.admit(c)
        }
    }
    /// Keep the cheapest clause for each set of negative traces it excludes.
    fn admit(&mut self, c: Clause) {
        let mut hits = vec![0u64; self.negative.len().div_ceil(64)];
        for (i, t) in self.negative.iter().enumerate() {
            if frames(t).any(|f| c.fails(f)) {
                hits[i / 64] |= 1 << (i % 64)
            }
        }
        if hits.iter().any(|&x| x != 0)
            && self.best.get(&hits).is_none_or(|old| old.cost() > c.cost())
        {
            self.best.insert(hits, c);
        }
    }
    /// Responses to an event of the cycle before. Where a negative trace
    /// breaks a test, its previous sample is the event, one fact per column.
    /// A guard is at most three of those facts such that no positive frame
    /// breaks the test after them, and no part of the guard achieves that.
    /// It leaves the source of the test open, which a fact would turn into
    /// a constant. Positive frames that follow the guard witness it. They
    /// corroborate the clause if they outweigh it: each of them saves the
    /// bits of a test that holds by chance, and each symbol costs one.
    /// Corroborated clauses come first, and smaller guards before larger.
    fn responses(&self, facts: &[(usize, bool)], tests: &[Word]) -> [Vec<Clause>; 6] {
        use Word::*;
        let mut tiers: [Vec<Clause>; 6] = Default::default();
        let n = facts.len();
        let positive: Vec<_> = self
            .positive
            .iter()
            .filter_map(|f| Some((*f, f.1?)))
            .collect();
        // Sixty-four tests at a time, each a bit of a word.
        for tests in tests.chunks(64) {
            let breaks = |f: Frame<'_>| -> u64 {
                let bit = |(t, w): (usize, &Word)| u64::from(w.value(f) == Some(0)) << t;
                tests.iter().enumerate().map(bit).sum()
            };
            let broken: Vec<u64> = positive.iter().map(|f| breaks(f.0)).collect();
            let worth = |t: usize| {
                let kept = broken.iter().filter(|x| *x >> t & 1 == 0).count();
                -(kept as f64 / broken.len() as f64).log2()
            };
            for at in self.negative.iter().flat_map(|t| frames(t)) {
                let Some(event) = at.1 else { continue };
                let due = breaks(at);
                // Positive frames by the facts that their history contradicts:
                // how many they are, and the tests that they break.
                let mut groups: HashMap<usize, (u32, u64)> = HashMap::new();
                for ((_, past), x) in positive.iter().zip(&broken) {
                    let differ =
                        |(b, c): (usize, &(usize, bool))| usize::from(past[c.0] != event[c.0]) << b;
                    let g = groups.entry(facts.iter().enumerate().map(differ).sum());
                    let g = g.or_default();
                    *g = (g.0 + 1, g.1 | x)
                }
                let after = |s: usize| {
                    let agree = groups.iter().filter(|(m, _)| *m & s == 0);
                    agree.fold((0, 0), |a, (_, g)| (a.0 + g.0, a.1 | g.1))
                };
                let mut offer = |s: usize, parts: &[u64]| {
                    let (witnesses, broken) = after(s);
                    let minimal = parts.iter().fold(due & !broken, |a, x| a & x);
                    if witnesses == 0 || minimal == 0 {
                        return broken;
                    }
                    let guard: Vec<_> = (0..n)
                        .filter(|b| s >> b & 1 != 0)
                        .map(|b| match facts[b] {
                            (k, true) => (Past(k), event[k] != 0),
                            (k, false) => (Past(k).bin(Op::Eq, &Constant(event[k].into())), true),
                        })
                        .collect();
                    for (t, test) in tests.iter().enumerate() {
                        let Bin(_, _, source) = test else { continue };
                        if minimal >> t & 1 == 0
                            || guard
                                .iter()
                                .any(|(w, _)| matches!(w, Bin(_, a, _) if a == source))
                        {
                            continue;
                        }
                        let (guard, test) = (guard.clone(), test.clone());
                        let c = Clause { guard, test };
                        let weak = f64::from(witnesses) * worth(t) < c.cost() as f64;
                        tiers[3 * usize::from(weak) + c.guard.len() - 1].push(c)
                    }
                    broken
                };
                // What one fact and what two facts leave broken, of the
                // facts that a positive frame has seen.
                let live: Vec<usize> = (0..n).filter(|b| after(1 << b).0 != 0).collect();
                let (mut one, mut two) = (vec![0; n], vec![0; n * n]);
                let none = after(0).1;
                for (i, &a) in live.iter().enumerate() {
                    one[a] = offer(1 << a, &[none]);
                    for (j, &b) in live[..i].iter().enumerate() {
                        two[a * n + b] = offer(1 << a | 1 << b, &[one[a], one[b]]);
                        for &c in &live[..j] {
                            let parts = [two[a * n + b], two[a * n + c], two[b * n + c]];
                            offer(1 << a | 1 << b | 1 << c, &parts);
                        }
                    }
                }
            }
        }
        tiers
    }
    fn bounds(&mut self, g: &[(Word, bool)], w: &Word) {
        use Word::*;
        let mut min = u128::MAX;
        let mut max = 0;
        let mut ones = u128::MAX;
        let mut any = 0;
        for &f in &self.positive {
            if g.iter().any(|(v, b)| v.value(f) != Some(*b as u128)) {
                continue;
            }
            if let Some(x) = w.value(f) {
                min = min.min(x);
                max = max.max(x);
                ones &= x;
                any |= x;
            }
        }
        if min > max {
            return;
        }
        if min == max {
            self.offer(g, w.bin(Op::Eq, &Constant(min)));
            return;
        }
        self.offer(g, w.bin(Op::Le, &Constant(max)));
        if min > 0 {
            self.offer(g, Constant(min).bin(Op::Le, w))
        }
        if let Var(_) = w {
            let mask = !(ones ^ any) & (u128::MAX >> max.leading_zeros());
            if mask != 0 {
                self.offer(
                    g,
                    w.bin(Op::BitAnd, &Constant(mask))
                        .bin(Op::Eq, &Constant(ones)),
                )
            }
        }
    }
    fn distinct(&mut self, w: &Word) -> bool {
        let mut v = vec![];
        for f in self
            .positive
            .iter()
            .copied()
            .chain(self.negative.iter().flat_map(|t| frames(t)))
        {
            let Some(x) = w.value(f) else { return false };
            v.push(x)
        }
        self.seen.insert(v)
    }
    fn select(&self) -> Option<Vec<Clause>> {
        let mut pool: Vec<_> = self.best.iter().collect();
        pool.sort_by_key(|(m, c)| (c.cost(), *m));
        let mut missing = vec![u64::MAX; self.negative.len().div_ceil(64)];
        let len = missing.len();
        if let Some(last) = missing.last_mut() {
            *last >>= len * 64 - self.negative.len()
        }
        let mut best = None;
        let mut budget = 20000;
        fn visit(
            pool: &[(&Vec<u64>, &Clause)],
            missing: &[u64],
            path: &mut Vec<Clause>,
            cost: usize,
            best: &mut Option<(usize, Vec<Clause>)>,
            budget: &mut usize,
        ) {
            if *budget == 0 || best.as_ref().is_some_and(|(x, _)| cost >= *x) {
                return;
            }
            *budget -= 1;
            let Some(k) = missing.iter().position(|&m| m != 0) else {
                *best = Some((cost, path.clone()));
                return;
            };
            let bit = 1 << missing[k].trailing_zeros();
            for &(hits, c) in pool {
                if hits[k] & bit == 0 {
                    continue;
                }
                let rest: Vec<_> = missing.iter().zip(hits).map(|(m, h)| m & !h).collect();
                path.push(c.clone());
                visit(pool, &rest, path, cost + c.cost(), best, budget);
                path.pop();
            }
        }
        visit(&pool, &missing, &mut vec![], 0, &mut best, &mut budget);
        best.map(|(_, v)| v)
    }
}
/// Reuse one learner across successive refinements of a fixed interface.
#[derive(Default)]
pub struct LazyLearner {
    pub graph: Graph,
    signals: Vec<(String, u8)>,
    terms: Vec<(graph::Id, Word)>,
    previous: Option<Rule>,
    required: Vec<usize>,
    targets_only: bool,
}
impl LazyLearner {
    /// Return a training separator, or None if the grammar or budget is exhausted.
    /// Trace fit alone makes no claim about unobserved RTL behavior.
    pub fn learn(&mut self, data: &Examples) -> Option<Rule> {
        self.learn_with_columns(data, &[])
    }
    /// Restrict each guarded clause to mention at least one selected column.
    /// An empty list leaves the grammar unrestricted. Machine search is unchanged.
    pub fn learn_with_columns(&mut self, data: &Examples, required: &[usize]) -> Option<Rule> {
        self.learn_filtered(data, required, false)
    }

    /// Learn a separator where every clause's consequence involves a target.
    /// Other columns remain available as guards and comparison sources.
    pub fn learn_for_targets(&mut self, data: &Examples, targets: &[usize]) -> Option<Rule> {
        if targets.is_empty() {
            return None;
        }
        self.learn_filtered(data, targets, true)
    }

    fn learn_filtered(
        &mut self,
        data: &Examples,
        required: &[usize],
        targets_only: bool,
    ) -> Option<Rule> {
        if !data.traces.iter().any(|t| !t.0) || !data.traces.iter().any(|t| t.0) {
            return None;
        }
        if self.signals != data.signals
            || self.required != required
            || self.targets_only != targets_only
        {
            *self = Self {
                signals: data.signals.clone(),
                required: required.to_vec(),
                targets_only,
                ..Default::default()
            };
        }
        if let Some(rule) = &self.previous
            && rule.separates(data)
        {
            return Some(rule.clone());
        }
        let rule = synthesize(data, self)?;
        if !rule.separates(data) {
            return None;
        }
        match &rule {
            Rule::Clauses(cs) => {
                for c in cs {
                    c.test.intern(&mut self.graph);
                    for (w, _) in &c.guard {
                        w.intern(&mut self.graph);
                    }
                }
            }
            Rule::Automaton(ws, _) => {
                for w in ws {
                    w.intern(&mut self.graph);
                }
            }
        }
        self.graph.saturate();
        self.previous = Some(rule.clone());
        Some(rule)
    }
}
fn synthesize(data: &Examples, learner: &mut LazyLearner) -> Option<Rule> {
    use Word::*;
    let mut cover = Cover {
        required: &learner.required,
        targets_only: learner.targets_only,
        positive: data
            .traces
            .iter()
            .filter(|t| t.0)
            .flat_map(|t| frames(&t.1))
            .collect(),
        negative: data
            .traces
            .iter()
            .filter(|t| !t.0)
            .map(|t| t.1.as_slice())
            .collect(),
        best: HashMap::new(),
        seen: HashSet::new(),
    };
    let mut words = vec![];
    let mut flags = vec![];
    for (i, (_, width)) in data.signals.iter().enumerate() {
        if *width == 1 {
            flags.push(Var(i))
        } else {
            words.push(Var(i))
        }
    }
    let mut guards = vec![vec![]];
    for v in &flags {
        for b in [true, false] {
            guards.push(vec![(v.clone(), b)])
        }
    }
    // Try payload transport before fitting any sample-dependent constants.
    // With no field metadata a wide word is opaque, including to the
    // arithmetic and automaton grammars below. A wire keeps its width.
    // Only if no such cover exists is an unsigned value compared with one
    // of another width. A column wider than a sample holds no value, so
    // it equals nothing but itself.
    let value = |w: u8| (2..=64).contains(&w);
    for exact in [true, false] {
        for (i, (_, w)) in data.signals.iter().enumerate().filter(|(_, s)| s.1 > 1) {
            for (j, (_, other)) in data.signals.iter().enumerate() {
                if i == j || (w == other) != exact || !(exact || value(*w) && value(*other)) {
                    continue;
                }
                for g in &guards {
                    if i < j {
                        cover.offer(g, Var(i).bin(Op::Eq, &Var(j)));
                    }
                    let pg = g
                        .iter()
                        .map(|(v, b)| {
                            let Var(k) = v else { unreachable!() };
                            (Past(*k), *b)
                        })
                        .collect::<Vec<_>>();
                    cover.offer(&pg, Var(i).bin(Op::Eq, &Past(j)));
                }
            }
        }
        if let Some(cs) = cover.select() {
            return Some(Rule::Clauses(cs));
        }
    }
    let payloads = words.clone();
    words.retain(|w| matches!(w, Var(i) if data.signals[*i].1 <= 8));
    for bit in &flags {
        cover.bounds(&[], bit)
    }
    for g in &guards {
        for w in &words {
            cover.bounds(g, w)
        }
    }
    for (i, a) in words.iter().enumerate() {
        for b in &words[..i] {
            cover.bounds(&[], &a.bin(Op::Add, b));
        }
    }
    if let Some(mut cs) = cover.select()
        && cs.len() == 1
    {
        // A minimal cover can hide an independent requirement when several
        // fields are corrupted together. Retain a corroborated alignment or
        // binary bound on a different field under the same enable.
        if !cs[0].guard.is_empty()
            && let Some(i) = cs[0].binary_field()
        {
            let mut extra = cover
                .best
                .iter()
                .filter_map(|(hits, c)| {
                    let j = c.binary_field()?;
                    let support = hits.iter().map(|h| h.count_ones() as usize).sum::<usize>();
                    (j != i
                        && c.guard == cs[0].guard
                        && support >= 3.max(cover.negative.len().div_ceil(2)))
                    .then_some((j, c))
                })
                .collect::<Vec<_>>();
            extra.sort_by_key(|(j, c)| (*j, c.cost()));
            cs.extend(extra.into_iter().map(|(_, c)| c.clone()));
        }
        return Some(Rule::Clauses(cs));
    }
    if words.len() <= 10 {
        for size in 3..=words.len().min(6) {
            for mask in 1usize..1usize << words.len() {
                if mask.count_ones() as usize == size {
                    let sum = words
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| mask >> i & 1 == 1)
                        .map(|(_, w)| w.clone())
                        .reduce(|a, b| a.bin(Op::Add, &b))?;
                    cover.bounds(&[], &sum)
                }
            }
            if let Some(cs) = cover.select()
                && cs.iter().map(Clause::cost).sum::<usize>() <= 2 * size + 1
            {
                return Some(Rule::Clauses(cs));
            }
        }
    }
    for (i, a) in flags.iter().enumerate() {
        for b in &flags[..i] {
            for x in [true, false] {
                for y in [true, false] {
                    let g = vec![(a.clone(), x), (b.clone(), y)];
                    if cover.targets_only {
                        // Forbid the pair by constraining either flag under the other.
                        cover.offer(&g[..1], b.bin(Op::Eq, &Constant(u128::from(!y))));
                        cover.offer(&g[1..], a.bin(Op::Eq, &Constant(u128::from(!x))));
                    } else {
                        cover.offer(&g, Constant(0));
                    }
                    if flags.len() <= 8 {
                        guards.push(g)
                    }
                    let past = |w: &Word| match w {
                        Var(v) => Past(*v),
                        _ => unreachable!(),
                    };
                    let pg = [(past(a), x), (past(b), y)];
                    for w in [a, b] {
                        for value in [0, 1] {
                            cover.offer(&pg, w.bin(Op::Eq, &Constant(value)))
                        }
                    }
                    if flags.len() <= 8 {
                        for w in &payloads {
                            cover.offer(&pg, w.bin(Op::Eq, &past(w)))
                        }
                    }
                }
            }
        }
    }
    if let Some(cs) = cover.select() {
        return Some(Rule::Clauses(cs));
    }
    // An interface answers an event one cycle later: a flag is driven, or
    // a word carries a value of the event. The answer is read on a
    // required column, and the event is at most three facts of the cycle
    // before, over the first sixteen columns that hold a value. Larger
    // events are tried only where smaller ones do not cover, and events
    // that are merely witnessed only where no corroborated ones do.
    let facts: Vec<_> = (data.signals.iter().enumerate())
        .filter(|(_, s)| s.1 <= 64)
        .map(|(k, s)| (k, s.1 == 1))
        .collect();
    let mut answers = vec![];
    for (i, (_, w)) in data.signals.iter().enumerate() {
        if !cover.required.is_empty() && !cover.required.contains(&i) {
            continue;
        }
        if *w == 1 {
            answers.extend([0, 1].map(|x| Var(i).bin(Op::Eq, &Constant(x))));
            continue;
        }
        for (j, (_, other)) in data.signals.iter().enumerate() {
            if i == j || value(*w) && value(*other) {
                answers.push(Var(i).bin(Op::Eq, &Past(j)))
            }
        }
    }
    for tier in cover.responses(&facts[..facts.len().min(16)], &answers) {
        if tier.is_empty() {
            continue;
        }
        tier.into_iter().for_each(|c| cover.admit(c));
        if let Some(cs) = cover.select() {
            return Some(Rule::Clauses(cs));
        }
    }
    if words.len() <= 10 {
        let mut terms = words.clone();
        let mut ands = vec![];
        if learner.terms.is_empty() {
            for (i, a) in words.iter().enumerate() {
                for b in &words[..i] {
                    for op in [Op::Add, Op::BitAnd, Op::Mul, Op::Xor] {
                        let w = a.bin(op, b);
                        learner.terms.push((w.intern(&mut learner.graph), w));
                    }
                }
            }
            learner.graph.saturate();
        }
        // Repartition on every refinement. A counterexample can split a
        // trace signature but cannot invalidate an algebraic equivalence.
        let mut classes = HashSet::new();
        for (id, w) in &learner.terms {
            if classes.insert(learner.graph.root(*id)) && cover.distinct(w) {
                terms.push(w.clone());
                if matches!(w, Bin(Op::BitAnd, ..)) {
                    ands.push(w.clone())
                }
            }
        }
        for w in &words {
            for g in &guards {
                cover.bounds(g, w)
            }
            if let Var(i) = w {
                let width = data.signals[*i].1;
                let flipped = w.bin(Op::Xor, &Constant(1 << (width - 1)));
                cover.bounds(&[], &flipped);
                for k in 1..width.min(13) {
                    for v in &words {
                        if w != v {
                            cover.bounds(
                                &[],
                                &w.bin(Op::BitAnd, &Constant((1 << k) - 1)).bin(Op::Add, v),
                            )
                        }
                    }
                }
            }
        }
        for a in &terms {
            cover.bounds(&[], a);
            for b in &terms {
                if a == b {
                    continue;
                }
                for op in [Op::Eq, Op::Lt, Op::Le] {
                    let test = a.bin(op, b);
                    cover.offer(&[], test.clone());
                    if a.cost() + b.cost() <= 4 {
                        for g in &guards[1..] {
                            cover.offer(g, test.clone())
                        }
                    }
                }
                if let Some(&f) = cover.positive.first()
                    && let Some(k) = a.value(f)?.checked_sub(b.value(f)?)
                    && k > 0
                {
                    cover.offer(&[], a.bin(Op::Eq, &b.bin(Op::Add, &Constant(k))));
                }
            }
        }
        for (i, a) in ands.iter().enumerate() {
            for b in &ands[..i] {
                cover.bounds(&[], &a.bin(Op::Add, b))
            }
        }
        if let Some(cs) = cover.select() {
            return Some(Rule::Clauses(cs));
        }
    }
    // Only predicates selected by transition or rejection masks affect a machine.
    let uses_target = |predicates: &[Word], machine: &Machine| {
        if !cover.targets_only {
            return true;
        }
        let used = machine
            .edges
            .iter()
            .flatten()
            .flatten()
            .fold(0, |mask, cube| mask | cube.mask);
        predicates
            .iter()
            .enumerate()
            .any(|(i, w)| used >> i & 1 != 0 && w.uses(cover.required))
    };
    // A relational bit can replace several cubes (e.g. phase equality).
    // Reuse the small-alphabet search before widening to masked words.
    if payloads.is_empty()
        && (2..=3).contains(&flags.len())
        && cover
            .positive
            .iter()
            .any(|(row, _)| row.iter().sum::<u64>() > 1)
    {
        use malt_automaton::predicates::{Atom, fit};
        if let Ok(m) = fit(&vec![1; flags.len()], &data.traces, 5) {
            let predicates: Vec<_> = m
                .atoms
                .into_iter()
                .map(|a| match a {
                    Atom::Bit(i) => Var(i),
                    Atom::Equal(i, j) => Var(i).bin(Op::Eq, &Var(j)),
                    _ => unreachable!(),
                })
                .collect();
            if uses_target(&predicates, &m.machine) {
                return Some(Rule::Automaton(predicates, m.machine));
            }
        }
    }
    let mut predicates = flags;
    for add in 0..=4 {
        if add > 0 {
            for w in &words {
                predicates.push(
                    w.bin(Op::BitAnd, &Constant((1 << add) - 1))
                        .bin(Op::Eq, &Constant(0)),
                )
            }
        }
        if predicates.is_empty() || predicates.len() > 10 {
            continue;
        }
        let samples: Vec<_> = data
            .traces
            .iter()
            .map(|(positive, t)| Sample {
                positive: *positive,
                letters: letters(t, &predicates),
                bad_cycle: None,
            })
            .collect();
        if let Ok(mut m) = malt_automaton::learn(&samples, predicates.len(), Options::default()) {
            m.prefer_set(&samples);
            if uses_target(&predicates, &m) {
                return Some(Rule::Automaton(predicates, m));
            }
        }
    }
    None
}

/// Learn a guard for a fixed next-sample predicate evaluated in RTL.
/// Each row is a control valuation at the preceding edge of a failed
/// transfer. Producer rows are legal (exclude them from the guard);
/// consumer counterexamples must all activate it.
pub fn transfer_guard(
    positive: &[Vec<bool>],
    negative: &[Vec<bool>],
) -> Option<Vec<(usize, bool)>> {
    let first = negative.first()?;
    if positive
        .iter()
        .chain(negative)
        .any(|row| row.len() != first.len())
    {
        return None;
    }
    let common = (0..first.len())
        .filter(|&i| negative.iter().all(|row| row[i] == first[i]))
        .collect::<Vec<_>>();
    fn search(
        cols: &[usize],
        first: &[bool],
        positive: &[Vec<bool>],
        guard: &mut Vec<(usize, bool)>,
        left: usize,
    ) -> bool {
        if left == 0 {
            return positive
                .iter()
                .all(|row| guard.iter().any(|&(i, b)| row[i] != b));
        }
        for (k, &i) in cols.iter().enumerate() {
            guard.push((i, first[i]));
            if search(&cols[k + 1..], first, positive, guard, left - 1) {
                return true;
            }
            guard.pop();
        }
        false
    }
    let mut guard = vec![];
    (0..=3)
        .any(|n| search(&common, first, positive, &mut guard, n))
        .then_some(guard)
}
