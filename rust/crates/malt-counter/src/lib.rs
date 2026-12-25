//! Candidate invariants. All claims still need RTL proof.
pub mod mine;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

/// A primitive integer equality, dot(factors, row) = constant.
#[derive(Debug, PartialEq, Eq)]
pub struct Law {
    pub factors: Vec<BigInt>,
    pub constant: BigInt,
}

fn primitive(v: &mut [BigInt]) {
    let gcd = v.iter().fold(BigInt::zero(), |g, x| g.gcd(x));
    if !gcd.is_zero() && !gcd.is_one() {
        for x in v.iter_mut() {
            *x /= &gcd
        }
    }
    if v.iter()
        .find(|x| !x.is_zero())
        .is_some_and(Signed::is_negative)
    {
        for x in v {
            *x = -&*x
        }
    }
}
/// A basis of affine laws for the observed columns.
pub type LinearLaws = Vec<Law>;

/// Eliminate columns from right to left with a constant column first.
/// Each dependent column yields a primitive integer vector in the kernel.
pub fn laws(columns: &[Vec<u64>]) -> Result<LinearLaws, &'static str> {
    let n = columns.len();
    let m = columns.first().ok_or("no columns")?.len();
    if m == 0 || columns.iter().any(|c| c.len() != m) {
        return Err("empty or ragged samples");
    }
    let mut basis: Vec<(usize, Vec<BigInt>)> = vec![];
    let mut found = vec![];
    for j in (0..=n).rev() {
        let mut col = if j == n {
            vec![BigInt::one(); m]
        } else {
            columns[j].iter().copied().map(BigInt::from).collect()
        };
        col.resize(m + n + 1, BigInt::zero());
        col[m + j] = BigInt::one();
        for (pivot, b) in &basis {
            let k = col[*pivot].clone();
            if k.is_zero() {
                continue;
            }
            let scale = &b[*pivot];
            for (x, y) in col.iter_mut().zip(b) {
                *x = &*x * scale - y * &k
            }
            primitive(&mut col)
        }
        if let Some(pivot) = col[..m].iter().position(|x| !x.is_zero()) {
            basis.push((pivot, col))
        } else {
            let mut factors = col.split_off(m);
            primitive(&mut factors);
            let constant = -factors.pop().unwrap();
            found.push(Law { factors, constant })
        }
    }
    found.reverse();
    Ok(found)
}
impl Law {
    /// Separate nonnegative sides. Size every product before summation.
    pub fn sv(&self, signals: &[(&str, u32)]) -> Option<String> {
        if signals.len() != self.factors.len() {
            return None;
        }
        let mut max = [BigInt::zero(), BigInt::zero()];
        for (&(_, width), k) in signals.iter().zip(&self.factors) {
            if !(1..=128).contains(&width) {
                return None;
            }
            max[k.is_negative() as usize] += k.abs() * ((BigInt::one() << width) - 1);
        }
        max[self.constant.is_positive() as usize] += self.constant.abs();
        let w = max.iter().map(BigInt::bits).max()?.max(1);
        let mut side = [vec![], vec![]];
        for (&(name, _), k) in signals.iter().zip(&self.factors) {
            if k.is_zero() {
                continue;
            }
            let x = format!("{w}'($unsigned({name}))");
            side[k.is_negative() as usize].push(if k.abs().is_one() {
                x
            } else {
                format!("{w}'d{} * {x}", k.abs())
            });
        }
        if !self.constant.is_zero() {
            side[self.constant.is_positive() as usize].push(format!("{w}'d{}", self.constant.abs()))
        }
        for terms in &mut side {
            if terms.is_empty() {
                terms.push(format!("{w}'d0"))
            }
        }
        Some(format!(
            "{} == {}",
            side[0].join(" + "),
            side[1].join(" + ")
        ))
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct Fact {
    pub word: usize,
    pub end: u64,
    pub equal: bool,
    pub bit: usize,
    pub set: bool,
}
/// Find single-bit implications at the two observed endpoints of a word.
pub fn facts_at_ends(
    columns: &[Vec<u64>],
    widths: &[u8],
    starts: &[bool],
    confidence: f64,
) -> Vec<Fact> {
    let mut facts = vec![];
    if starts.is_empty()
        || columns.len() != widths.len()
        || columns.iter().any(|c| c.len() != starts.len())
        || !confidence.is_finite()
    {
        return facts;
    }
    let keep = |i: usize| !columns[i + 1..].contains(&columns[i]);
    let bits: Vec<_> = (0..columns.len())
        .filter(|&i| widths[i] == 1 && keep(i) && columns[i].iter().all(|&v| v < 2))
        .collect();
    let words: Vec<_> = (0..columns.len())
        .filter(|&i| widths[i] > 1 && keep(i))
        .collect();
    let threshold = confidence + (1. + 8. * words.len() as f64 * bits.len() as f64).log2();
    for word in words {
        let c = &columns[word];
        let lo = *c.iter().min().unwrap();
        let hi = *c.iter().max().unwrap();
        if lo == hi {
            continue;
        }
        for end in [lo, hi] {
            let mut visits = [0usize; 2];
            let mut count = [0usize; 2];
            for (i, &v) in c.iter().enumerate() {
                let at = v == end;
                count[at as usize] += 1;
                if i == 0 || starts[i] || (c[i - 1] == end) != at {
                    visits[at as usize] += 1
                }
            }
            for &bit in &bits {
                let mut high = [0usize; 2];
                for (&v, &b) in c.iter().zip(&columns[bit]) {
                    high[(v == end) as usize] += b as usize
                }
                for a in 0..2 {
                    if high[a] != 0 && high[a] != count[a] {
                        continue;
                    }
                    let set = high[a] != 0;
                    let same = if set {
                        high[1 - a]
                    } else {
                        count[1 - a] - high[1 - a]
                    };
                    let chance = (same as f64 + 1.) / (count[1 - a] as f64 + 1.);
                    if -chance.log2() * visits[a] as f64 >= threshold {
                        facts.push(Fact {
                            word,
                            end,
                            equal: a == 1,
                            bit,
                            set,
                        })
                    }
                }
            }
        }
    }
    facts
}

#[derive(Debug, Clone, Copy)]
pub enum Filter<T> {
    All,
    Mask(T),
    Ring {
        read: T,
        write: T,
    },
    Flagged {
        read: T,
        write: T,
        flag: T,
        active_low: bool,
    },
}
/// Sum packed lanes or one selected bit per lane under a [Filter].
#[derive(Debug, Clone, Copy)]
pub struct ArraySum {
    pub len: usize,
    pub stride: usize,
    pub bit: Option<usize>,
}
impl ArraySum {
    fn valid(self) -> bool {
        self.len > 0
            && self.len <= 128
            && self.stride > 0
            && self.bit.is_none_or(|b| {
                b < self.stride && self.len.checked_mul(self.stride).is_some_and(|x| x <= 128)
            })
    }
    pub fn eval(self, data: u128, filter: Filter<u128>) -> Option<u64> {
        if !self.valid() {
            return None;
        }
        let filter = if let Filter::Flagged {
            read,
            write,
            flag,
            active_low,
        } = filter
        {
            if flag > 1 || read >= self.len as u128 || write >= self.len as u128 {
                return None;
            }
            if read == write && ((flag != 0) ^ active_low) {
                Filter::All
            } else {
                Filter::Ring { read, write }
            }
        } else {
            filter
        };
        if let Filter::Ring { read, write } = filter
            && (read >= self.len as u128 || write >= self.len as u128)
        {
            return None;
        }
        let mut sum = 0;
        for i in 0..self.len {
            let j = i as u128;
            let use_it = match filter {
                Filter::Flagged { .. } => unreachable!(),
                Filter::All => true,
                Filter::Mask(m) => m >> i & 1 != 0,
                Filter::Ring { read, write } => {
                    if read <= write {
                        read <= j && j < write
                    } else {
                        j >= read || j < write
                    }
                }
            };
            if use_it
                && self
                    .bit
                    .is_none_or(|b| data >> (i * self.stride + b) & 1 != 0)
            {
                sum += 1
            }
        }
        Some(sum)
    }
    pub fn sv(self, name: &str, data: &str, filter: Filter<&str>) -> Option<String> {
        if !self.valid() {
            return None;
        }
        let mask = match filter {
            Filter::All => "1'b1".to_owned(),
            Filter::Mask(m) => format!("{m}[i]"),
            Filter::Flagged {
                read: r,
                write: w,
                flag,
                active_low,
            } => {
                let polarity = if active_low { "!" } else { "" };
                format!(
                    "({r} == {w} ? {polarity}({flag}) : ({r} < {w} ? (i >= {r} && i < {w}) : (i >= {r} || i < {w})))"
                )
            }
            Filter::Ring { read: r, write: w } => {
                format!("({r} <= {w} ? (i >= {r} && i < {w}) : (i >= {r} || i < {w}))")
            }
        };
        let term = self.bit.map_or_else(
            || "1'b1".into(),
            |b| format!("{data}[i * {} + {b}]", self.stride),
        );
        let len = self.len;
        let width = len.ilog2() + 1;
        Some(format!(
            "logic [{}:0] {name}_of; always_comb for (int i=0; i<{len}; i++) {name}_of[i] = ({mask}) && {term}; wire [{}:0] {name} = {width}'($countones({name}_of));",
            len - 1,
            width - 1
        ))
    }
}

impl<T> Filter<T> {
    pub fn map<U>(self, f: impl Fn(T) -> U) -> Filter<U> {
        match self {
            Filter::All => Filter::All,
            Filter::Mask(m) => Filter::Mask(f(m)),
            Filter::Ring { read, write } => Filter::Ring {
                read: f(read),
                write: f(write),
            },
            Filter::Flagged {
                read,
                write,
                flag,
                active_low,
            } => Filter::Flagged {
                read: f(read),
                write: f(write),
                flag: f(flag),
                active_low,
            },
        }
    }
}

/// Packed samples, lowest element first. The caller obtains possible
/// index, mask and flag columns from the elaborated interface.
pub struct Array<'a> {
    pub len: usize,
    pub stride: usize,
    pub data: &'a [u128],
    pub indexes: &'a [usize],
    pub masks: &'a [usize],
    pub flags: &'a [usize],
}
pub struct Feature {
    pub sum: ArraySum,
    pub region: Filter<usize>,
    pub values: Vec<u64>,
}
impl Array<'_> {
    pub fn features(&self, columns: &[Vec<u64>]) -> Result<Vec<Feature>, &'static str> {
        if self.data.is_empty()
            || self.stride == 0
            || self.len == 0
            || self.len.checked_mul(self.stride).is_none_or(|n| n > 128)
            || columns.iter().any(|c| c.len() != self.data.len())
            || self
                .indexes
                .iter()
                .chain(self.masks)
                .chain(self.flags)
                .any(|&i| i >= columns.len())
        {
            return Err("invalid packed array or selector");
        }
        let mut regions = vec![Filter::All];
        regions.extend(self.masks.iter().copied().map(Filter::Mask));
        let size = ArraySum {
            len: self.len,
            stride: self.stride,
            bit: None,
        };
        let evaluate = |sum: ArraySum, r: Filter<usize>| {
            self.data
                .iter()
                .enumerate()
                .map(|(t, &x)| sum.eval(x, r.map(|i| columns[i][t] as u128)))
                .collect::<Option<Vec<u64>>>()
        };
        let mut shortest = usize::MAX;
        let mut intervals = vec![];
        for &read in self.indexes {
            for &write in self.indexes {
                if read == write {
                    continue;
                }
                let flags = self.flags.iter().flat_map(|&flag| {
                    [true, false].map(move |active_low| Filter::Flagged {
                        read,
                        write,
                        flag,
                        active_low,
                    })
                });
                for r in std::iter::once(Filter::Ring { read, write }).chain(flags) {
                    let Some(count) = evaluate(size, r) else {
                        continue;
                    };
                    if count.iter().all(|&v| v == count[0]) {
                        continue;
                    }
                    let mut matrix = vec![count];
                    matrix.extend_from_slice(columns);
                    let Some(law) = laws(&matrix)?.into_iter().find(|l| !l.factors[0].is_zero())
                    else {
                        continue;
                    };
                    let cost = law.factors.iter().filter(|v| !v.is_zero()).count()
                        + usize::from(!law.constant.is_zero());
                    if cost < shortest {
                        intervals.clear();
                        shortest = cost
                    }
                    if cost == shortest {
                        intervals.push(r)
                    }
                }
            }
        }
        regions.extend(intervals);
        let mut out = Vec::<Feature>::new();
        for region in regions {
            for bit in std::iter::once(None).chain((0..self.stride).map(Some)) {
                let sum = ArraySum { bit, ..size };
                let Some(values) = evaluate(sum, region) else {
                    continue;
                };
                if values.iter().any(|&x| x != values[0]) && !out.iter().any(|v| v.values == values)
                {
                    out.push(Feature {
                        sum,
                        region,
                        values,
                    });
                }
            }
        }
        Ok(out)
    }
}

#[test]
fn discover_ring() {
    let data = [1, 3, 1, 3, 0, 0, 0, 1];
    let cols = vec![
        vec![0, 0, 0, 1, 0, 1, 1, 1],
        vec![0, 1, 0, 0, 1, 1, 0, 1],
        vec![0, 0, 1, 0, 0, 0, 0, 1],
        vec![0, 1, 2, 1, 1, 0, 1, 2],
    ];
    let a = Array {
        len: 2,
        stride: 1,
        data: &data,
        indexes: &[0, 1],
        masks: &[],
        flags: &[2],
    };
    let features = a.features(&cols).unwrap();
    assert!(features.iter().any(|f| f.values == cols[3]
        && matches!(
            f.region,
            Filter::Flagged {
                active_low: false,
                ..
            }
        )));
    assert!(a.features(&cols[..2]).is_err());
}

#[derive(Debug, Clone, Copy)]
pub struct Ghost<'a> {
    pub name: &'a str,
    pub up: &'a str,
    pub down: &'a str,
    pub bound: u64,
}
impl Ghost<'_> {
    pub fn sv(&self, clock: &str, reset: &str, active_low: bool) -> Option<String> {
        let w = self.bound.checked_ilog2()? + 1;
        let n = self.name;
        let polarity = if active_low { "!" } else { "" };
        Some(format!(
            "logic [{}:0] {n} = '0;\nalways_ff @(posedge {clock})\n  if ({polarity}({reset})) {n} <= '0;\n  else {n} <= {n} + {w}'($unsigned({})) - {w}'($unsigned({}));",
            w - 1,
            self.up,
            self.down
        ))
    }
}
/// Count before the edge. An excursion outside the proposed bound rejects a pair.
pub fn count(events: impl IntoIterator<Item = (bool, bool, bool)>, limit: u64) -> Option<Vec<u64>> {
    let mut x = 0u64;
    let mut values = vec![];
    for (start, up, down) in events {
        if start {
            x = 0
        }
        values.push(x);
        match (up, down) {
            (true, false) => x = x.checked_add(1)?,
            (false, true) => x = x.checked_sub(1)?,
            _ => {}
        }
        if x > limit {
            return None;
        }
    }
    Some(values)
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn kernel() {
        let m = u64::MAX;
        let l = laws(&[vec![m, m - 2, 1], vec![0, 2, m - 1], vec![1, 1, 1]]).unwrap();
        assert_eq!(l.len(), 2);
        assert_eq!(l[0].constant, BigInt::from(m));
        assert!(
            l[0].sv(&[("a", 64), ("b", 64), ("c", 1)])
                .unwrap()
                .contains("65'")
        );
        let l = laws(&[vec![0, 2, 4], vec![0, 3, 6]]).unwrap();
        assert_eq!(l[0].factors, [3.into(), (-2).into()]);
    }
    #[test]
    fn endpoints() {
        let x: Vec<_> = (0..100).map(|x| x % 4).collect();
        let flag = x.iter().map(|&v| (v == 0) as u64).collect();
        let f = facts_at_ends(&[x, flag], &[3, 1], &[false; 100], 10.);
        assert!(f.contains(&Fact {
            word: 0,
            end: 0,
            equal: true,
            bit: 1,
            set: true
        }));
    }
    #[test]
    fn wrap() {
        let s = ArraySum {
            len: 4,
            stride: 2,
            bit: Some(1),
        };
        assert_eq!(
            s.eval(0b10000010, Filter::Ring { read: 3, write: 1 }),
            Some(2)
        );
        assert_eq!(s.eval(255, Filter::Ring { read: 3, write: 3 }), Some(0));
        assert_eq!(s.eval(255, Filter::Mask(5)), Some(2));
        assert_eq!(s.eval(255, Filter::Ring { read: 4, write: 1 }), None);
    }
    #[test]
    fn polarity() {
        let c = Ghost {
            name: "g",
            up: "a",
            down: "b",
            bound: u64::MAX,
        };
        assert!(c.sv("clk", "rst", true).unwrap().contains("if (!(rst))"));
        assert!(c.sv("clk", "rst", false).unwrap().contains("[63:0]"));
        assert!(count([(true, false, true)], 1).is_none());
        assert_eq!(
            count([(true, true, false), (false, false, true)], 1).unwrap(),
            [0, 1]
        );
    }
}

/// Enumerate nonconstant differences of event counts. Require
/// repeated visits to both boundaries before retaining a hypothesis.
pub fn discover(
    events: &[Vec<bool>],
    starts: &[bool],
    limit: u64,
    min_visits: usize,
) -> Vec<(usize, usize, u64)> {
    let mut found = vec![];
    if events.iter().any(|c| c.len() != starts.len()) {
        return found;
    }
    for (up, a) in events.iter().enumerate() {
        for (down, b) in events.iter().enumerate() {
            if up == down {
                continue;
            }
            let Some(level) = count((0..starts.len()).map(|i| (starts[i], a[i], b[i])), limit)
            else {
                continue;
            };
            let high = level.iter().copied().max().unwrap_or(0);
            if high == 0 {
                continue;
            }
            let visits = |x| {
                level
                    .iter()
                    .enumerate()
                    .filter(|&(i, &v)| v == x && (i == 0 || starts[i] || level[i - 1] != x))
                    .count()
            };
            if visits(0) >= min_visits && visits(high) >= min_visits {
                found.push((up, down, high))
            }
        }
    }
    found
}
#[test]
fn ordered_pairs() {
    let a: Vec<_> = (0..60).map(|i| i % 4 < 2).collect();
    let b = a.iter().map(|v| !*v).collect();
    assert_eq!(discover(&[a, b], &[false; 60], 4, 10), [(0, 1, 2)]);
}
