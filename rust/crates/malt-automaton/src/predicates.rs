//! Enumerate over raw observations before projecting to SAT letters.
//! Equivalence and ranking use training data only.
use super::{Failure, Machine, Options, Sample, search};
use std::collections::{BTreeMap, HashMap, HashSet};
/// Labeled sequences of unsigned signal rows.
pub type Traces = [(bool, Vec<Vec<u64>>)];
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Atom {
    Bit(usize),
    Stable(usize),
    Aligned(usize, u64),
    Equal(usize, usize),
    Less(usize, usize),
    Bound(usize, u64),
    Is(usize, u64),
    Sum(usize, usize, u64),
}
impl Atom {
    fn family(self) -> Option<(u8, usize, usize)> {
        match self {
            Self::Bound(i, _) => Some((0, i, i)),
            Self::Is(i, _) => Some((1, i, i)),
            Self::Sum(i, j, _) => Some((2, i, j)),
            _ => None,
        }
    }
    fn value(self, trace: &[Vec<u64>], t: usize) -> bool {
        let v = &trace[t];
        match self {
            Self::Bit(i) => v[i] != 0,
            Self::Aligned(i, mask) => v[i] & mask == 0,
            Self::Stable(i) => t == 0 || v[i] == trace[t - 1][i],
            Self::Equal(i, j) => v[i] == v[j],
            Self::Less(i, j) => v[i] < v[j],
            Self::Bound(i, x) => v[i] <= x,
            Self::Is(i, x) => v[i] == x,
            Self::Sum(i, j, x) => v[i] + v[j] <= x,
        }
    }
}
fn enumerate(widths: &[u8], traces: &Traces) -> Vec<Atom> {
    let bits = (0..widths.len()).filter(|&i| widths[i] == 1);
    let words = (0..widths.len()).filter(|&i| widths[i] > 1);
    let mut all = bits.map(Atom::Bit).collect::<Vec<_>>();
    all.extend(words.clone().map(Atom::Stable));
    for (i, &w) in widths.iter().enumerate() {
        for (j, &v) in widths.iter().enumerate().skip(i + 1) {
            if (v == 1) == (w == 1) {
                all.push(Atom::Equal(i, j));
            }
        }
    }
    let mut values = vec![];
    let mut sums = vec![];
    for i in words.clone() {
        for j in words.clone().filter(|&j| j != i) {
            all.push(Atom::Less(i, j));
        }
    }
    for i in words.clone() {
        for j in words
            .clone()
            .filter(|&j| j == i || j > i && widths[i] < 64 && widths[j] < 64)
        {
            let mut seen = BTreeMap::<u64, u8>::new();
            for (pos, rows) in traces {
                for r in rows {
                    *seen
                        .entry(if i == j { r[i] } else { r[i] + r[j] })
                        .or_default() |= 1 << u8::from(*pos);
                }
            }
            if i == j && seen.len() <= 16 {
                values.extend(seen.keys().map(|&v| Atom::Is(i, v)));
            }
            let mut groups = [vec![], vec![]];
            for ((&x, &mask), (_, next)) in seen.iter().zip(seen.iter().skip(1)) {
                groups[usize::from(mask != 3 && mask == *next)].push(x);
            }
            let mut limit = 256;
            for g in groups {
                let n = g.len().min(limit);
                for k in 0..n {
                    let x = g[k * g.len() / n];
                    if i == j {
                        all.push(Atom::Bound(i, x));
                    } else {
                        sums.push(Atom::Sum(i, j, x));
                    }
                }
                limit -= n;
            }
        }
    }
    for i in words {
        for k in 1..widths[i].min(5) {
            all.push(Atom::Aligned(i, (1 << k) - 1));
        }
    }
    all.extend(values);
    all.extend(sums);
    all
}
struct Predicate {
    atom: Atom,
    values: Vec<u8>,
}
/// Score unseen negative suffixes, discounting patterns unique to one
/// positive trace. Combine a ninth bit with eight previous choices.
fn score(looks: &[Vec<u16>], traces: &Traces, p: &Predicate) -> f64 {
    let mut explained = vec![0f64; traces.len()];
    let mut owner = HashMap::<u64, (usize, usize)>::new();
    for length in [1, 2, 4, 7] {
        owner.clear();
        let mask = (1u64 << (9 * length)) - 1;
        let mut n = 0;
        let mut unique = 0;
        for pos in [true, false] {
            let mut offset = 0;
            for (t, ((ok, _), trace)) in traces.iter().zip(looks).enumerate() {
                let start = offset;
                offset += trace.len();
                if *ok != pos {
                    continue;
                }
                if pos && n >= 4096 {
                    break;
                }
                let mut key = 0;
                for (k, &look) in trace.iter().enumerate() {
                    key = ((key << 9) | (2 * look as u64 + p.values[start + k] as u64 + 1)) & mask;
                    if !pos {
                        continue;
                    }
                    n += 1;
                    let (id, count) = owner.entry(key).or_insert((t, 0));
                    if *id == t {
                        *count += 1;
                        unique += 1
                    } else {
                        unique -= *count;
                        *id = usize::MAX;
                        *count = 0
                    }
                }
                if !pos && !owner.contains_key(&key) {
                    explained[t] = explained[t].max(1. - unique as f64 / n.max(1) as f64);
                }
            }
        }
    }
    explained.iter().sum()
}
fn ranking(pool: &[Predicate], traces: &Traces) -> Vec<usize> {
    let mut left = (0..pool.len()).collect::<Vec<_>>();
    let mut looks = traces
        .iter()
        .map(|(_, r)| vec![0u16; r.len()])
        .collect::<Vec<_>>();
    let mut result = vec![];
    while !left.is_empty() && result.len() < 8 {
        let mut order = left
            .iter()
            .map(|&i| (score(&looks, traces, &pool[i]), i))
            .collect::<Vec<_>>();
        order.sort_by(|a, b| b.0.total_cmp(&a.0).then(a.1.cmp(&b.1)));
        let best = order[0].1;
        result.push(best);
        for (v, &x) in looks.iter_mut().flatten().zip(&pool[best].values) {
            *v = *v * 2 + x as u16;
        }
        left.clear();
        let mut counts = BTreeMap::new();
        for (_, i) in order.into_iter().skip(1) {
            if let Some(f) = pool[i].atom.family() {
                let n = counts.entry(f).or_insert(0);
                *n += 1;
                if *n > 4 {
                    continue;
                }
            }
            left.push(i)
        }
    }
    result
}
/// A replayable machine with the ordered predicate projection it uses.
pub struct Learned {
    pub size: usize,
    pub atoms: Vec<Atom>,
    pub machine: Machine,
}
fn project(atoms: &[Atom], traces: &Traces) -> Vec<Sample> {
    traces
        .iter()
        .map(|(positive, rows)| Sample {
            positive: *positive,
            bad_cycle: None,
            letters: (0..rows.len())
                .map(|t| {
                    atoms
                        .iter()
                        .enumerate()
                        .fold(0, |x, (i, a)| x | ((a.value(rows, t) as u128) << i))
                })
                .collect(),
        })
        .collect()
}
impl Learned {
    pub fn correct(&self, traces: &Traces) -> usize {
        project(&self.atoms, traces)
            .iter()
            .filter(|s| self.machine.matches(s))
            .count()
    }
}
/// Rank predicates on the training set and synthesize a safety machine.
/// Pass held-out traces only to [Learned::correct] with the same columns.
pub fn fit(widths: &[u8], traces: &Traces, max_states: usize) -> Result<Learned, Failure> {
    if max_states == 0
        || traces.is_empty()
        || widths.iter().any(|w| !(1..=64).contains(w))
        || traces.iter().any(|(_, r)| {
            r.is_empty()
                || r.iter().any(|v| {
                    v.len() != widths.len()
                        || v.iter().zip(widths).any(|(x, w)| *w < 64 && x >> w != 0)
                })
        })
    {
        return Err(Failure::Invalid);
    }
    let mut seen = HashSet::new();
    let mut pool = vec![];
    for atom in enumerate(widths, traces) {
        let history = matches!(atom, Atom::Stable(_));
        let mut key = vec![];
        let mut first = None;
        let mut values = vec![];
        for (_, r) in traces {
            for t in 0..r.len() {
                let v = atom.value(r, t);
                values.push(u8::from(v));
                if !history || t > 0 {
                    key.push(v ^ *first.get_or_insert(v));
                }
            }
        }
        if (history || key.contains(&true)) && !key.is_empty() && seen.insert((history, key)) {
            pool.push(Predicate { atom, values });
        }
    }
    let size = pool.len();
    let order = ranking(&pool, traces);
    // Use a restricted transition search before deep SAT instances.
    let bits = pool
        .iter()
        .enumerate()
        .filter_map(|(i, p)| matches!(p.atom, Atom::Bit(_)).then_some(i))
        .collect::<Vec<_>>();
    let mut pairs = order.clone();
    pairs.extend(bits.iter().filter(|i| !order.contains(i)));
    if max_states > 1 {
        for j in 1..pairs.len() {
            for i in 0..j {
                let atoms = vec![pool[pairs[i]].atom, pool[pairs[j]].atom];
                if atoms.iter().any(|a| matches!(a, Atom::Stable(_))) {
                    continue;
                }
                if let Some(machine) = walk(&project(&atoms, traces), max_states) {
                    return Ok(Learned {
                        machine,
                        atoms,
                        size,
                    });
                }
            }
        }
    }
    let mut attempts = vec![];
    // Keep one-hot alphabets small before adding derived equalities.
    if !bits.is_empty()
        && bits.len() <= 8
        && traces
            .iter()
            .filter(|(p, _)| *p)
            .flat_map(|(_, r)| r)
            .all(|r| {
                r.iter()
                    .zip(widths)
                    .filter(|(v, w)| **w == 1 && **v != 0)
                    .count()
                    <= 1
            })
    {
        attempts.push(bits.clone());
    }
    for n in [1, 2, 3, 4, 6, 8] {
        if n > order.len() {
            break;
        }
        let mut ids = order[..n].to_vec();
        for (i, p) in pool.iter().enumerate() {
            if p.atom.family().is_some() || ids.contains(&i) {
                continue;
            }
            let mut mapping = [None; 256];
            if p.values.iter().enumerate().all(|(t, &v)| {
                let code = order[..n]
                    .iter()
                    .fold(0, |h, &j| h * 2 + pool[j].values[t] as usize);
                *mapping[code].get_or_insert(v) == v
            }) {
                ids.push(i);
            }
        }
        ids.sort_unstable();
        if ids.len() <= 128 && !attempts.contains(&ids) {
            attempts.push(ids);
        }
    }
    if size <= 128 && attempts.last().is_none_or(|s| s.len() < size) {
        attempts.push((0..size).collect());
    }
    for ids in attempts {
        let atoms = ids.iter().map(|&i| pool[i].atom).collect::<Vec<_>>();
        let mut samples = project(&atoms, traces);
        samples.sort_by_key(|s| s.letters.len());
        let opts = Options {
            max_states,
            steps: 40000,
            minimize: true,
            ..Default::default()
        };
        if let Ok(mut machine) = search(
            &samples,
            &(0..atoms.len()).collect::<Vec<_>>(),
            opts,
            atoms.len() < size,
            atoms.iter().enumerate().fold(0, |h, (i, a)| {
                h | (u128::from(matches!(a, Atom::Stable(_))) << i)
            }),
        ) {
            machine.prefer_set(&samples);
            return Ok(Learned {
                machine,
                atoms,
                size,
            });
        }
    }
    Err(Failure::Budget)
}

/// Fast hypothesis for small alphabets. Each letter moves one state
/// forward, backward or nowhere on a cycle. The observed positive
/// transitions specify the safe subgraph. Require complete trace replay.
fn walk(samples: &[Sample], max: usize) -> Option<Machine> {
    use super::Cube;
    let alphabet = 4;
    for n in 2..=max {
        let mut best: Option<Machine> = None;
        for mut code in 1..3usize.pow(alphabet as u32) {
            let delta = (0..alphabet)
                .map(|_| {
                    let step = [0, 1, n - 1][code % 3];
                    code /= 3;
                    step
                })
                .collect::<Vec<_>>();
            let mut seen = vec![vec![false; alphabet]; n];
            for s in samples.iter().filter(|s| s.positive) {
                let mut state = 0;
                for &x in &s.letters {
                    seen[state][x as usize] = true;
                    state = (state + delta[x as usize]) % n;
                }
            }
            // Interior counter states can take a step toward either endpoint.
            // Extrapolate from the neighbor in the opposite direction only
            // for moving letters. Every negative trace can veto this choice.
            for q in 1..n - 1 {
                for x in 0..alphabet {
                    seen[q][x] |=
                        (delta[x] == 1 || seen[q + 1][x]) && (delta[x] == n - 1 || seen[q - 1][x]);
                }
            }
            if seen.iter().any(|v| !v.contains(&true)) {
                continue;
            }
            let mut edges = vec![vec![vec![]; n + 1]; n];
            for (q, row) in seen.iter().enumerate() {
                for (x, &ok) in row.iter().enumerate() {
                    let d = if ok { (q + delta[x]) % n } else { n };
                    if d != q {
                        edges[q][d].push(Cube {
                            mask: (alphabet - 1) as u128,
                            bits: x as u128,
                        });
                    }
                }
            }
            let m = Machine {
                edges,
                priority: (0..n).collect(),
                focused: true,
                history: 0,
            };
            if best.as_ref().is_none_or(|b| b.cost() > m.cost())
                && samples.iter().all(|s| m.matches(s))
            {
                best = Some(m);
            }
        }
        if best.is_some() {
            return best;
        }
    }
    None
}

#[test]
fn focus_beyond_letter_width() {
    let rows = (0..256u64)
        .map(|x| (x % 2 == 0, vec![vec![x % 2, x, 17 * x % 251]]))
        .collect::<Vec<_>>();
    let run = || fit(&[1, 8, 8], &rows, 3).unwrap();
    let model = run();
    assert!(model.size > 128);
    assert_eq!(model.correct(&rows), rows.len());
    assert_eq!(model.atoms, run().atoms);
}
