//! Single-bad-state AIGER circuits in ASCII or binary format.
use std::io;

fn invalid() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidData,
        "invalid or unsupported AIGER cone",
    )
}

#[derive(Debug, PartialEq)]
pub struct Signal {
    pub lit: usize,
    pub name: String,
}

#[derive(Debug, PartialEq)]
pub struct Circuit {
    pub max: usize,
    pub inputs: Vec<Signal>,
    pub latches: Vec<Signal>,
    // Next and reset literals in latch order.
    pub state: Vec<(usize, usize)>,
    pub gates: Vec<[usize; 3]>,
    pub bad: Signal,
    pub constraints: Vec<Signal>,
}

fn line<'a>(data: &mut &'a [u8]) -> io::Result<&'a str> {
    let end = data.iter().position(|&b| b == b'\n').ok_or_else(invalid)?;
    let (s, rest) = data.split_at(end);
    *data = &rest[1..];
    std::str::from_utf8(s).map_err(|_| invalid())
}

fn number(s: &str) -> io::Result<usize> {
    s.parse().map_err(|_| invalid())
}

fn delta(data: &mut &[u8]) -> io::Result<usize> {
    let mut n = 0;
    for shift in (0..32).step_by(7) {
        let (&b, rest) = data.split_first().ok_or_else(invalid)?;
        *data = rest;
        n |= usize::from(b & 127) << shift;
        if b < 128 {
            return Ok(n);
        }
    }
    Err(invalid())
}

pub fn parse(mut data: &[u8]) -> io::Result<Circuit> {
    let mut header = line(&mut data)?.split_whitespace();
    let binary = match header.next() {
        Some("aig") => true,
        Some("aag") => false,
        _ => return Err(invalid()),
    };
    let fields = header.map(number).collect::<io::Result<Vec<_>>>()?;
    let &[max, ni, nl, no, ng, 1, ref rest @ ..] = fields.as_slice() else {
        return Err(invalid());
    };
    let nc = rest.first().copied().unwrap_or(0);
    if rest.len() > 3
        || rest.iter().skip(1).any(|&n| n != 0)
        || max > i32::MAX as usize / 2
        || ni > max
        || nl > max
        || ng > max
        || ni + nl + ng > max
        || (binary && ni + nl + ng != max)
    {
        return Err(invalid());
    }
    let signal = |lit| Signal {
        lit,
        name: String::new(),
    };
    let mut inputs = Vec::new();
    for i in 1..=ni {
        inputs.push(signal(if binary {
            2 * i
        } else {
            number(line(&mut data)?)?
        }));
    }
    let mut latches = Vec::new();
    let mut state = Vec::new();
    for i in 1..=nl {
        let mut row = line(&mut data)?.split_whitespace().map(number);
        let lit = if binary {
            2 * (ni + i)
        } else {
            row.next().ok_or_else(invalid)??
        };
        let next = row.next().ok_or_else(invalid)??;
        let reset = row.next().transpose()?.unwrap_or(0);
        if row.next().is_some() || (reset > 1 && reset != lit) {
            return Err(invalid());
        }
        latches.push(signal(lit));
        state.push((next, reset));
    }
    for _ in 0..no {
        number(line(&mut data)?)?;
    }
    let mut bad = signal(number(line(&mut data)?)?);
    let mut constraints = Vec::new();
    for _ in 0..nc {
        constraints.push(signal(number(line(&mut data)?)?));
    }
    let mut gates = Vec::with_capacity(ng.min(data.len() / 2));
    for i in 1..=ng {
        gates.push(if binary {
            let lhs = 2 * (ni + nl + i);
            let a = lhs.checked_sub(delta(&mut data)?).ok_or_else(invalid)?;
            [
                lhs,
                a,
                a.checked_sub(delta(&mut data)?).ok_or_else(invalid)?,
            ]
        } else {
            let mut row = line(&mut data)?.split_whitespace().map(number);
            let gate = [
                row.next().ok_or_else(invalid)??,
                row.next().ok_or_else(invalid)??,
                row.next().ok_or_else(invalid)??,
            ];
            if row.next().is_some() {
                return Err(invalid());
            }
            gate
        });
    }
    while !data.is_empty() {
        let row = line(&mut data)?;
        if row == "c" {
            break;
        }
        let (id, name) = row.split_once(' ').ok_or_else(invalid)?;
        let (kind, index) = id.split_at_checked(1).ok_or_else(invalid)?;
        let i = number(index)?;
        let item = match kind {
            "i" => inputs.get_mut(i),
            "l" => latches.get_mut(i),
            "b" if i == 0 => Some(&mut bad),
            "c" => constraints.get_mut(i),
            "o" if i < no => continue,
            _ => None,
        }
        .ok_or_else(invalid)?;
        if !item.name.is_empty() || name.is_empty() {
            return Err(invalid());
        }
        item.name = name.into();
    }

    // Check definitions before indexing. ASCII gates can be out of order.
    let mut defined = vec![false; max + 1];
    defined[0] = true;
    let define = |seen: &mut [bool], lit: usize| -> io::Result<()> {
        if lit % 2 != 0 || lit / 2 > max || std::mem::replace(&mut seen[lit / 2], true) {
            return Err(invalid());
        }
        Ok(())
    };
    for s in inputs.iter().chain(&latches) {
        define(&mut defined, s.lit)?;
    }
    let known = |seen: &[bool], lit: usize| seen.get(lit / 2) == Some(&true);
    let mut start = 0;
    while start < gates.len() {
        let before = start;
        for i in before..gates.len() {
            let [lhs, a, b] = gates[i];
            if known(&defined, a) && known(&defined, b) {
                define(&mut defined, lhs)?;
                gates.swap(start, i);
                start += 1;
            } else if binary {
                return Err(invalid());
            }
        }
        if before == start {
            return Err(invalid());
        }
    }
    if !known(&defined, bad.lit)
        || constraints.iter().any(|c| !known(&defined, c.lit))
        || state.iter().any(|&(n, _)| !known(&defined, n))
    {
        return Err(invalid());
    }
    Ok(Circuit {
        max,
        inputs,
        latches,
        state,
        gates,
        bad,
        constraints,
    })
}

/// Search the complete checked circuit for a reachable one-step loop.
/// Choose zero for uninitialized bits and reuse the last inputs when legal.
/// Only concrete replay can succeed. A miss leaves feasibility open.
pub(crate) fn fixed_point(data: &[u8], deadline: std::time::Instant) -> Option<usize> {
    let mut c = parse(data).ok()?;
    if c.constraints.is_empty() {
        return None;
    }
    let mut state: Vec<_> = c
        .state
        .iter()
        .map(|&(_, init)| u8::from(init == 1))
        .collect();
    let mut v = vec![0u8; c.max + 1];
    let read = |v: &[u8], lit: usize| v[lit / 2] ^ (lit & 1) as u8;
    let load = |v: &mut [u8], state: &[u8]| {
        v[0] = 0;
        for (q, &bit) in c.latches.iter().zip(state) {
            v[q.lit / 2] = bit;
        }
    };
    let legal = |v: &mut [u8], state: &[u8]| {
        load(v, state);
        for &[z, x, y] in &c.gates {
            v[z / 2] = read(v, x) & read(v, y);
        }
        c.constraints.iter().all(|k| read(v, k.lit) == 1)
    };
    for t in 0..128 {
        if std::time::Instant::now() >= deadline || crate::process::stopping() {
            return None;
        }
        if !legal(&mut v, &state) {
            // Guess inputs by propagating forced bits through AND gates in
            // both directions. Values >= 2 are unknown in either polarity.
            v.fill(2);
            load(&mut v, &state);
            for k in &c.constraints {
                v[k.lit / 2] = 1 ^ (k.lit & 1) as u8;
            }
            for _ in 0..16 {
                for &[z, x, y] in &c.gates {
                    match (read(&v, x), read(&v, y)) {
                        (0, _) | (_, 0) => v[z / 2] = 0,
                        (1, 1) => v[z / 2] = 1,
                        _ => {}
                    }
                }
                let mut changed = false;
                for &[z, x, y] in c.gates.iter().rev() {
                    let out = v[z / 2];
                    for (a, b) in [(x, y), (y, x)] {
                        if v[a / 2] >= 2 && (out == 1 || out == 0 && read(&v, b) == 1) {
                            v[a / 2] = out ^ (a & 1) as u8;
                            changed = true;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
            for input in &c.inputs {
                v[input.lit / 2] &= 1;
            }
            if !legal(&mut v, &state) {
                // Propagation cannot choose between alternatives such as a | b.
                // Search from reset with a true target, keeping every constraint.
                // The bounded checker replays the entire prefix and final self-loop.
                c.bad.lit = 1;
                let run = crate::bmc::violation(&c, 1, true, move || {
                    std::time::Instant::now() >= deadline || crate::process::stopping()
                })
                .ok()?
                .run?;
                return run.inputs.len().checked_sub(1);
            }
        }
        let mut same = true;
        for (bit, &(next, _)) in state.iter_mut().zip(&c.state) {
            let new = read(&v, next);
            same &= new == *bit;
            *bit = new;
        }
        if same {
            return Some(t);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_reachable_legal_loop_counts() {
        let run = |aig: &[u8]| {
            fixed_point(
                aig,
                std::time::Instant::now() + std::time::Duration::from_secs(1),
            )
        };
        // A forced input shifts through two latches. The same prefix can
        // settle forever or become illegal just as the state repeats.
        assert_eq!(run(b"aig 3 1 2 0 0 1 1\n2\n4\n0\n2\n"), Some(2));
        assert_eq!(run(b"aig 3 1 2 0 0 1 2\n2\n4\n0\n2\n7\n"), None);
        assert_eq!(run(b"aig 1 1 0 0 0 1 2\n0\n2\n3\n"), None);
        // Either input must be high. Both are guessed low. The last
        // constraint in the second circuit forbids the eventual state.
        let prefix = "2\n4\n6 1\n8 6\n0\n11\n";
        let run_pair =
            |n, extra| run(format!("aag 5 2 2 0 1 1 {n}\n{prefix}{extra}10 3 5\n").as_bytes());
        assert_eq!(run_pair(1, ""), Some(2));
        assert_eq!(run_pair(2, "9\n"), None);
    }

    #[test]
    fn equivalent_encodings() {
        let symbols = "i0 x\nl0 q\nb0 goal\nc0 env\nc\ncomment\n";
        let a = parse(format!("aag 3 1 1 0 1 1 1\n2\n4 6 4\n7\n2\n6 4 2\n{symbols}").as_bytes())
            .unwrap();
        let b =
            parse(format!("aig 3 1 1 0 1 1 1\n6 4\n7\n2\n\x02\x02{symbols}").as_bytes()).unwrap();
        assert_eq!(a, b);
        assert_eq!(b.gates, [[6, 4, 2]]);
        assert_eq!(b.state, [(6, 4)]);
        assert_eq!(b.constraints[0].name, "env");
        assert!(parse(b"aig 1 0 0 0 1 1\n2\n\x80").is_err());
    }
}
