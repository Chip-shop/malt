//! Name-independent proposals. Simulation ranks candidates, never proofs.
use super::{ArraySum, Filter, Ghost, Law, count, facts_at_ends};
/// Column indices for sampled words, pointers and packed arrays.
#[derive(Default, Debug)]
pub struct Table {
    pub words: usize,
    pub indices: Vec<usize>,
    pub banks: Vec<Bank>,
}
#[derive(Debug)]
pub struct Bank {
    pub data: usize,
    pub len: usize,
    pub indexes: Vec<usize>,
    pub masks: Vec<usize>,
}
/// Numbered candidate facts and their required monitor declarations.
#[derive(Default)]
pub struct Pool {
    code: Vec<String>,
    facts: Vec<Candidate>,
    counters: usize,
}
pub struct Candidate {
    pub text: String,
    pub depth: usize,
    pub focus: bool,
    pub array: bool,
    uses: Vec<usize>,
}
impl Pool {
    pub fn facts(&self) -> &[Candidate] {
        &self.facts
    }
    pub fn declarations(&self, ids: &[usize]) -> String {
        let mut used = vec![false; self.code.len()];
        for &id in ids {
            for &j in &self.facts[id].uses {
                used[j] = true
            }
        }
        self.code
            .iter()
            .zip(used)
            .filter(|(_, keep)| *keep)
            .map(|(s, _)| format!("{s}\n"))
            .collect()
    }
    pub fn listing(&self) -> String {
        format!(
            "{}\n{}",
            self.code.join("\n"),
            self.facts
                .iter()
                .map(|f| f.text.as_str())
                .collect::<Vec<_>>()
                .join("\n")
        )
    }
    fn offer(&mut self, text: String, terms: &[&Column], depth: usize, focus: bool) {
        let uses = terms.iter().filter_map(|c| c.wire).collect::<Vec<_>>();
        let array = uses.iter().any(|&i| i >= self.counters);
        self.facts.push(Candidate {
            text,
            depth,
            focus,
            array,
            uses,
        })
    }
}
struct Column {
    wire: Option<usize>,
    name: String,
    width: u8,
    values: Vec<u64>,
}
fn events(bits: &[Column]) -> (Vec<Column>, usize) {
    let mut result = vec![];
    let insert = |result: &mut Vec<Column>, name: String, values: Vec<u64>| {
        if values.iter().sum::<u64>() >= 8 && !result.iter().any(|c: &Column| c.values == values) {
            result.push(Column {
                wire: None,
                name,
                values,
                width: 1,
            });
        }
    };
    for b in bits {
        insert(&mut result, b.name.clone(), b.values.clone());
    }
    let simple = result.len();
    for (i, a) in bits.iter().enumerate() {
        for b in &bits[i + 1..] {
            insert(
                &mut result,
                format!("{} && {}", a.name, b.name),
                a.values.iter().zip(&b.values).map(|(x, y)| x & y).collect(),
            );
        }
    }
    (result, simple)
}
fn counters(bits: &[Column], starts: &[bool], pool: &mut Pool) -> Vec<Column> {
    let (ev, simple) = events(bits);
    let mut ranked = vec![];
    for (i, a) in ev.iter().enumerate() {
        for (j, b) in ev.iter().enumerate() {
            if i == j || i >= simple && j >= simple {
                continue;
            }
            let Some(level) = count(
                (0..starts.len()).map(|t| (starts[t], a.values[t] != 0, b.values[t] != 0)),
                1024,
            ) else {
                continue;
            };
            let high = *level.iter().max().unwrap();
            let moves = level
                .windows(2)
                .enumerate()
                .filter(|(t, p)| !starts[t + 1] && p[0] > p[1])
                .count();
            let returns = level
                .windows(2)
                .enumerate()
                .filter(|(t, p)| !starts[t + 1] && p[0] > 0 && p[1] == 0)
                .count();
            if high == 0 || moves < 8 || returns < 2 {
                continue;
            }
            let up = level.windows(2).filter(|p| p[0] < p[1]).count();
            if up > moves * 2 && (i >= simple || j >= simple) {
                continue;
            }
            let score = moves as f64 / (high as f64).powi(2)
                * if i < simple && j < simple { 5. } else { 1. };
            ranked.push((score, i, j, high));
        }
    }
    ranked.sort_by(|a, b| b.0.total_cmp(&a.0));
    let mut out = vec![];
    for (_, i, j, high) in ranked {
        let (a, b) = (&ev[i], &ev[j]);
        let values = count(
            (0..starts.len()).map(|t| (starts[t], a.values[t] != 0, b.values[t] != 0)),
            1024,
        )
        .unwrap();
        if out.iter().any(|c: &Column| c.values == values) {
            continue;
        }
        let name = format!("cnt{}", out.len());
        let bound = high.max(2).next_power_of_two();
        pool.code.push(
            Ghost {
                name: &name,
                up: &a.name,
                down: &b.name,
                bound,
            }
            .sv("clk", "rst", false)
            .unwrap(),
        );
        pool.counters += 1;
        let column = Column {
            wire: Some(pool.code.len() - 1),
            name,
            width: bound.ilog2() as u8 + 1,
            values,
        };
        pool.offer(format!("{} <= {high}", column.name), &[&column], 1, false);
        out.push(column);
        if out.len() == 32 {
            break;
        }
    }
    out
}
impl Table {
    /// Infer candidate balances from traces of pre-edge unsigned rows.
    pub fn mine(&self, widths: &[u8], rows: &[Vec<Vec<u64>>]) -> Result<Pool, &'static str> {
        if self.words > widths.len()
            || widths.iter().any(|&w| !(1..=64).contains(&w))
            || rows.is_empty()
            || rows
                .iter()
                .any(|r| r.is_empty() || r.iter().any(|v| v.len() != widths.len()))
            || self
                .indices
                .iter()
                .any(|&i| i >= widths.len() || widths[i] > 32)
            || self.banks.iter().any(|b| {
                b.len == 0
                    || b.data >= widths.len()
                    || !(widths[b.data] as usize).is_multiple_of(b.len)
                    || b.indexes.iter().chain(&b.masks).any(|&i| i >= widths.len())
            })
        {
            return Err("invalid conservation samples");
        }
        let starts = rows
            .iter()
            .flat_map(|r| (0..r.len()).map(|i| i == 0))
            .collect::<Vec<_>>();
        let col = |i: usize| rows.iter().flatten().map(|r| r[i]).collect::<Vec<_>>();
        let mut pool = Pool::default();
        let mut terms = vec![];
        let mut bits = vec![];
        for (i, &width) in widths[..self.words].iter().enumerate() {
            let values = col(i);
            if values.iter().all(|x| *x == values[0]) {
                continue;
            }
            if width <= 2 {
                for k in 0..width {
                    let name = if width == 1 {
                        format!("s{i}")
                    } else {
                        format!("s{i}[{k}]")
                    };
                    let v = values.iter().map(|x| (x >> k) & 1).collect::<Vec<_>>();
                    if v.iter().any(|x| *x != v[0]) {
                        bits.push(Column {
                            wire: None,
                            name,
                            values: v,
                            width: 1,
                        });
                    }
                }
            } else {
                terms.push(Column {
                    wire: None,
                    name: format!("s{i}"),
                    values,
                    width,
                });
            }
        }
        let mut counts = counters(&bits, &starts, &mut pool);
        let ends = bits.iter().chain(&counts).collect::<Vec<_>>();
        let facts = facts_at_ends(
            &ends.iter().map(|c| c.values.clone()).collect::<Vec<_>>(),
            &ends.iter().map(|c| c.width).collect::<Vec<_>>(),
            &starts,
            4.,
        );
        for f in facts {
            pool.offer(
                format!(
                    "{} {} {} || {}{}",
                    ends[f.word].name,
                    if f.equal { "!=" } else { "==" },
                    f.end,
                    if f.set { "" } else { "!" },
                    ends[f.bit].name
                ),
                &[ends[f.word]],
                1,
                !f.equal && f.end == 0,
            );
        }
        terms.extend(bits);
        terms.append(&mut counts);
        for &i in &self.indices {
            let high = *col(i).iter().max().unwrap();
            if high + 1 < 1 << widths[i] {
                pool.offer(format!("s{i} <= {high}"), &[], 1, true);
            }
        }
        for bank in &self.banks {
            let data = bank.data;
            let len = bank.len;
            let stride = widths[data] as usize / len;
            let mut regions = bank
                .masks
                .iter()
                .copied()
                .map(Filter::Mask)
                .collect::<Vec<_>>();
            for &read in &bank.indexes {
                for &write in &bank.indexes {
                    if read != write {
                        regions.push(Filter::Ring { read, write });
                    }
                }
            }
            for region in regions {
                for bit in std::iter::once(None).chain((0..stride).map(Some)) {
                    let sum = ArraySum { len, stride, bit };
                    let Some(values) = rows
                        .iter()
                        .flatten()
                        .map(|r| sum.eval(r[data] as u128, region.map(|j| r[j] as u128)))
                        .collect::<Option<Vec<_>>>()
                    else {
                        continue;
                    };
                    if values.iter().all(|x| *x == values[0]) {
                        continue;
                    }
                    let name = format!("sum{}", terms.len());
                    let names = (0..widths.len())
                        .map(|i| format!("s{i}"))
                        .collect::<Vec<_>>();
                    pool.code.push(
                        sum.sv(&name, &names[data], region.map(|j| names[j].as_str()))
                            .unwrap(),
                    );
                    terms.push(Column {
                        wire: Some(pool.code.len() - 1),
                        name,
                        width: len.ilog2() as u8 + 1,
                        values,
                    });
                    if let (Filter::Mask(m), Some(b)) = (region, bit) {
                        let mask = (0..len)
                            .rev()
                            .map(|k| format!("s{data}[{}]", k * stride + b))
                            .collect::<Vec<_>>()
                            .join(",");
                        if rows.iter().flatten().all(|r| {
                            (0..len).all(|k| r[data] >> (k * stride + b) & 1 <= r[m] >> k & 1)
                        }) {
                            pool.offer(format!("({{{mask}}} & ~s{m}) == 0"), &[], len + 1, true);
                        }
                    }
                }
            }
        }
        relations(&terms, &mut pool);
        Ok(pool)
    }
}
/// Sparse affine laws. An additive fingerprint rejects most groups in
/// constant time. Confirm every surviving relation over the integers.
fn relations(terms: &[Column], pool: &mut Pool) {
    let sig = terms
        .iter()
        .map(|c| {
            c.values.iter().fold(0u64, |h, x| {
                h.wrapping_mul(1000003)
                    .wrapping_add(x.wrapping_sub(c.values[0]))
            })
        })
        .collect::<Vec<_>>();
    for (i, a) in terms.iter().enumerate() {
        for (j, b) in terms.iter().enumerate().skip(i + 1) {
            let mut check = |group: &[&Column], weights: &[i64]| {
                let value = |t: usize| {
                    group
                        .iter()
                        .zip(weights)
                        .map(|(c, w)| c.values[t] as i128 * *w as i128)
                        .sum::<i128>()
                };
                let n = value(0);
                if (1..a.values.len()).all(|t| value(t) == n) {
                    let law = Law {
                        constant: n.into(),
                        factors: weights.iter().map(|&w| w.into()).collect(),
                    };
                    // Focus expensive array induction on sparse balances
                    // linking a counter to state or one filtered region.
                    let counters = group
                        .iter()
                        .filter(|c| c.wire.is_some_and(|i| i < pool.counters))
                        .count();
                    let sums = group
                        .iter()
                        .filter(|c| c.wire.is_some_and(|i| i >= pool.counters))
                        .count();
                    let focus = counters > 0
                        && sums <= 1
                        && (group.len() == 2 || sums == 1 || counters == 2);
                    pool.offer(
                        law.sv(&group
                            .iter()
                            .map(|c| (c.name.as_str(), c.width as u32))
                            .collect::<Vec<_>>())
                            .unwrap(),
                        group,
                        1,
                        focus,
                    );
                }
            };
            for y in [-1, 1] {
                let h = sig[i].wrapping_add_signed((sig[j] as i64).wrapping_mul(y));
                if h == 0 {
                    check(&[a, b], &[1, y]);
                }
                for (k, c) in terms.iter().enumerate().skip(j + 1) {
                    if sig[k] == h {
                        check(&[a, b, c], &[1, y, -1]);
                    }
                    if sig[k] == h.wrapping_neg() {
                        check(&[a, b, c], &[1, y, 1]);
                    }
                }
            }
        }
    }
}

#[test]
fn learns_masked_balance_from_events() {
    let table = Table {
        words: 2,
        banks: vec![Bank {
            data: 3,
            len: 2,
            masks: vec![2],
            indexes: vec![],
        }],
        ..Table::default()
    };
    // The second slot holds stale data even when the queue is empty.
    let samples = vec![vec![1, 0, 0, 12], vec![0, 1, 1, 13], vec![0, 0, 0, 12]];
    let widths = [1, 1, 2, 4];
    let pool = table.mine(&widths, &vec![samples; 12]).unwrap();
    let balance = pool
        .facts()
        .iter()
        .position(|f| f.array && f.text.contains("cnt0"))
        .unwrap();
    let sv = pool.declarations(&[balance]);
    assert!(sv.contains("cnt0") && sv.contains("sum") && sv.contains("s2"));
    assert!(pool.facts().iter().any(|f| f.text.contains(" || ")));
    assert!(table.mine(&widths, &[vec![vec![0]]]).is_err());
}
