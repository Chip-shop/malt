//! Bounded search for a run of a circuit to its bad state, one frame at a
//! time. A frame is folded against the reset state and against what the
//! constraints force before any of it reaches the solver. A run is evidence
//! only once [Run::replay] has computed it again without the solver.
use crate::aiger::Circuit;
use cadical_sys::{Lit, Solver, Status};
use std::{collections::HashMap, io, rc::Rc};

/// The free values of a run. The state of a register without a reset value
/// comes first, in latch order, then the inputs of every frame.
#[derive(Debug, PartialEq)]
pub struct Run {
    pub initial: Vec<bool>,
    pub inputs: Vec<Vec<bool>>,
}

impl Run {
    /// Compute the run. The frame of its first bad state, if the constraints
    /// hold in all frames up to there. With `forever` they must hold in every
    /// frame of the run, and the last one must lead back to its own state:
    /// its inputs then continue the run without end.
    pub fn replay(&self, c: &Circuit, forever: bool) -> Option<usize> {
        let mut free = self.initial.iter();
        let mut state = Vec::with_capacity(c.state.len());
        for &(_, reset) in &c.state {
            state.push(match reset {
                0 => false,
                1 => true,
                _ => *free.next()?,
            });
        }
        if free.next().is_some() {
            return None;
        }
        let mut value = vec![false; c.max + 1];
        let read = |value: &[bool], lit: usize| value[lit / 2] ^ (lit & 1 == 1);
        let mut bad = None;
        let mut settled = false;
        for (t, frame) in self.inputs.iter().enumerate() {
            if frame.len() != c.inputs.len() {
                return None;
            }
            for (input, &v) in c.inputs.iter().zip(frame) {
                value[input.lit / 2] = v;
            }
            for (latch, &v) in c.latches.iter().zip(&state) {
                value[latch.lit / 2] = v;
            }
            for &[z, x, y] in &c.gates {
                value[z / 2] = read(&value, x) && read(&value, y);
            }
            if !c.constraints.iter().all(|k| read(&value, k.lit)) {
                return None;
            }
            if bad.is_none() && read(&value, c.bad.lit) {
                bad = Some(t);
                if !forever {
                    return bad;
                }
            }
            settled = true;
            for (bit, &(next, _)) in state.iter_mut().zip(&c.state) {
                let new = read(&value, next);
                settled &= new == *bit;
                *bit = new;
            }
        }
        bad.filter(|_| settled)
    }

    /// The run as an AIGER witness of the circuit.
    pub fn witness(&self, c: &Circuit) -> String {
        let bits = |v: &mut dyn Iterator<Item = bool>| -> String {
            v.map(|b| if b { '1' } else { '0' }).collect()
        };
        let mut free = self.initial.iter().copied();
        let mut state = c.state.iter().map(|&(_, reset)| match reset {
            0 => false,
            1 => true,
            _ => free.next().unwrap_or(false),
        });
        let mut text = format!("1\nb0\n{}\n", bits(&mut state));
        for frame in &self.inputs {
            text += &bits(&mut frame.iter().copied());
            text.push('\n');
        }
        text + ".\n"
    }
}

/// A literal of the unrolled circuit: twice a node, plus one if negated.
/// Node 0 is false.
type Edge = u32;
const LEAF: [Edge; 2] = [Edge::MAX; 2];

struct Unrolling<'a> {
    c: &'a Circuit,
    solver: Solver,
    /// The inputs of each gate. A leaf is free.
    nodes: Vec<[Edge; 2]>,
    gates: HashMap<[Edge; 2], u32>,
    vars: Vec<Option<Lit>>,
    initial: Vec<Edge>,
    inputs: Vec<Vec<Edge>>,
    state: Vec<Edge>,
    value: Vec<Edge>,
}

/// What a new frame adds to the runs that reach it.
struct Frame {
    bad: Edge,
    /// Whether the state after the frame is the one before it.
    settled: Edge,
}

impl<'a> Unrolling<'a> {
    fn new(c: &'a Circuit, stop: impl Fn() -> bool + 'static) -> Self {
        let mut solver = Solver::default();
        solver.interrupt(stop);
        let mut u = Self {
            c,
            solver,
            nodes: vec![LEAF],
            gates: HashMap::new(),
            vars: vec![None],
            initial: vec![],
            inputs: vec![],
            state: vec![],
            value: vec![0; c.max + 1],
        };
        for &(_, reset) in &c.state {
            let edge = match reset {
                0 | 1 => reset as Edge,
                _ => u.leaf(),
            };
            u.state.push(edge);
        }
        u.initial = u.state.iter().copied().filter(|&e| e > 1).collect();
        u
    }

    fn leaf(&mut self) -> Edge {
        self.nodes.push(LEAF);
        self.vars.push(None);
        2 * (self.nodes.len() as Edge - 1)
    }

    fn and(&mut self, a: Edge, b: Edge) -> Edge {
        if a == 0 || b == 0 || a == b ^ 1 {
            return 0;
        }
        if a == 1 || a == b {
            return b;
        }
        if b == 1 {
            return a;
        }
        let key = [a.min(b), a.max(b)];
        if let Some(&node) = self.gates.get(&key) {
            return 2 * node;
        }
        let node = self.nodes.len() as u32;
        self.nodes.push(key);
        self.vars.push(None);
        self.gates.insert(key, node);
        2 * node
    }

    fn read(&self, lit: usize) -> Edge {
        self.value[lit / 2] ^ (lit & 1) as Edge
    }

    /// Unroll one more frame. None if no run reaches it.
    fn frame(&mut self, stop: &dyn Fn() -> bool) -> io::Result<Option<Frame>> {
        let c = self.c;
        let first = self.nodes.len() as u32;
        let mut inputs: Vec<Edge> = c.inputs.iter().map(|_| self.leaf()).collect();
        let mark = self.nodes.len();
        loop {
            // Folding a long chain of forced inputs can outlast the SAT budget.
            check_stop(stop)?;
            for (input, &edge) in c.inputs.iter().zip(&inputs) {
                self.value[input.lit / 2] = edge;
            }
            for (latch, &edge) in c.latches.iter().zip(&self.state) {
                self.value[latch.lit / 2] = edge;
            }
            for &[z, x, y] in &c.gates {
                self.value[z / 2] = self.and(self.read(x), self.read(y));
            }
            // A constraint that is a conjunction holds in each of its terms.
            // An input of this frame that is such a term is a constant.
            let mut forced = false;
            let mut seen = std::collections::HashSet::new();
            let mut stack: Vec<Edge> = c.constraints.iter().map(|k| self.read(k.lit)).collect();
            while let Some(edge) = stack.pop() {
                let node = edge >> 1;
                if edge <= 1 || !seen.insert(edge) {
                    continue;
                }
                if self.nodes[node as usize] != LEAF {
                    if edge & 1 == 0 {
                        stack.extend(self.nodes[node as usize]);
                    }
                } else if let Some(input) = node.checked_sub(first)
                    && let Some(input) = inputs.get_mut(input as usize)
                    && *input > 1
                {
                    *input = 1 ^ (edge & 1);
                    forced = true;
                }
            }
            if !forced {
                break;
            }
            for key in self.nodes.drain(mark..) {
                self.gates.remove(&key);
            }
            self.vars.truncate(mark);
        }
        for constraint in &c.constraints {
            match self.read(constraint.lit) {
                0 => return Ok(None),
                1 => {}
                edge => {
                    let lit = self.lit(edge);
                    self.solver.clause(&[lit]);
                }
            }
        }
        let mut settled = 1;
        let mut next = Vec::with_capacity(self.state.len());
        for i in 0..c.state.len() {
            let (old, new) = (self.state[i], self.read(c.state[i].0));
            let rose = self.and(new, old ^ 1);
            let fell = self.and(old, new ^ 1);
            let same = self.and(rose ^ 1, fell ^ 1);
            settled = self.and(settled, same);
            next.push(new);
        }
        self.state = next;
        self.inputs.push(inputs);
        Ok(Some(Frame {
            bad: self.read(c.bad.lit),
            settled,
        }))
    }

    /// Unroll one more frame, if a run can reach it.
    fn grow(&mut self, frames: &mut Vec<Frame>, stop: &dyn Fn() -> bool) -> io::Result<bool> {
        let frame = self.frame(stop)?;
        let grown = frame.is_some();
        frames.extend(frame);
        Ok(grown)
    }

    /// Whether one of these edges is true.
    fn any(&mut self, edges: &[Edge]) -> Edge {
        let mut none = 1;
        for &edge in edges {
            none = self.and(none, edge ^ 1);
        }
        none ^ 1
    }

    /// The solver's literal of an edge, with the clauses of all it reads.
    fn lit(&mut self, edge: Edge) -> Lit {
        let mut stack = vec![edge >> 1];
        while let Some(&node) = stack.last() {
            let n = node as usize;
            if self.vars[n].is_some() {
                stack.pop();
                continue;
            }
            let [a, b] = self.nodes[n];
            if self.nodes[n] == LEAF {
                let v = self.solver.fresh();
                if n == 0 {
                    self.solver.clause(&[!v]);
                }
                self.vars[n] = Some(v);
                continue;
            }
            let sign = |v: Lit, e: Edge| if e & 1 == 1 { !v } else { v };
            match (self.vars[(a >> 1) as usize], self.vars[(b >> 1) as usize]) {
                (Some(x), Some(y)) => {
                    let (x, y) = (sign(x, a), sign(y, b));
                    let v = self.solver.fresh();
                    self.solver.clause(&[!v, x]);
                    self.solver.clause(&[!v, y]);
                    self.solver.clause(&[v, !x, !y]);
                    self.vars[n] = Some(v);
                }
                (x, y) => {
                    if x.is_none() {
                        stack.push(a >> 1);
                    }
                    if y.is_none() {
                        stack.push(b >> 1);
                    }
                }
            }
        }
        let v = self.vars[(edge >> 1) as usize].unwrap();
        if edge & 1 == 1 { !v } else { v }
    }

    /// Whether some run makes all these edges true.
    fn solve(&mut self, edges: &[Edge]) -> io::Result<bool> {
        if edges.contains(&0) {
            return Ok(false);
        }
        for &edge in edges {
            let lit = self.lit(edge);
            self.solver.assume(lit);
        }
        match self.solver.solve() {
            Status::Sat => Ok(true),
            Status::Unsat => Ok(false),
            Status::Unknown => {
                crate::process::check_cancelled()?;
                Err(io::Error::new(
                    io::ErrorKind::TimedOut,
                    "search interrupted",
                ))
            }
        }
    }

    /// The run that the solver found, through the frames unrolled so far.
    fn run(&self, frames: usize) -> Run {
        let value = |&edge: &Edge| {
            let var = self.vars[(edge >> 1) as usize];
            edge == 1 || edge > 1 && var.and_then(|v| self.solver.val(v)).unwrap_or(false)
        };
        Run {
            initial: self.initial.iter().map(value).collect(),
            inputs: self.inputs[..frames]
                .iter()
                .map(|frame| frame.iter().map(value).collect())
                .collect(),
        }
    }
}

/// How far a search went, and the run it found.
pub struct Found {
    /// The frames without a bad state in any run.
    pub clean: u32,
    pub run: Option<Run>,
    /// A frame with a bad state that no run was shown to continue from.
    pub stuck: Option<u32>,
}

/// Search the first frames for a run to a bad state. The frames are searched
/// together, and four times as many whenever none of them has one, so a
/// deep run costs no proof for each frame before it. With `forever`, the run
/// also goes on legally without end: a few frames after the bad state it
/// stays in one state. A large circuit is not unrolled through all frames.
/// An error leaves the question open.
pub fn violation(
    c: &Circuit,
    frames: u32,
    forever: bool,
    stop: impl Fn() -> bool + 'static,
) -> io::Result<Found> {
    let stop = Rc::new(stop);
    let mut u = Unrolling::new(c, {
        let stop = stop.clone();
        move || stop()
    });
    let found = search(&mut u, frames, forever, &*stop);
    if crate::process::stopping() {
        // The process ends, and that frees a large solver much sooner.
        std::mem::forget(u);
    }
    found
}

fn check_stop(stop: &dyn Fn() -> bool) -> io::Result<()> {
    if stop() {
        crate::process::check_cancelled()?;
        return Err(io::Error::new(
            io::ErrorKind::TimedOut,
            "search interrupted",
        ));
    }
    Ok(())
}

fn search(
    u: &mut Unrolling,
    frames: u32,
    forever: bool,
    stop: &dyn Fn() -> bool,
) -> io::Result<Found> {
    // Frames in which a run may come to rest after its bad state.
    const REST: usize = 16;
    // Gates of all frames. A search of this size needs about 15 GiB.
    const GATES: usize = 24 << 20;
    let c = u.c;
    let mut found = Found {
        clean: 0,
        run: None,
        stuck: None,
    };
    let mut all: Vec<Frame> = vec![];
    loop {
        check_stop(stop)?;
        let more =
            all.len() < frames as usize && u.nodes.len() < GATES && u.grow(&mut all, stop)?;
        if more && !all.len().is_power_of_two() | (all.len().trailing_zeros() % 2 == 1) {
            continue;
        }
        let open: Vec<Edge> = all[found.clean as usize..].iter().map(|f| f.bad).collect();
        let any = u.any(&open);
        if u.solve(&[any])? {
            let bad = u.run(all.len()).replay(c, false);
            let bad = bad.ok_or_else(|| io::Error::other("the run of the search is not one"))?;
            // It rests within a frame of the bad state, or a few more.
            let mut rest = usize::from(forever);
            while rest > 0 {
                while all.len() <= bad + rest
                    && u.nodes.len() < 2 * GATES
                    && u.grow(&mut all, stop)?
                {}
                let settled: Vec<Edge> = all[bad..].iter().map(|f| f.settled).collect();
                let settled = u.any(&settled);
                if u.solve(&[all[bad].bad, settled])? {
                    break;
                }
                if rest >= REST || all.len() <= bad + rest {
                    found.stuck = Some(bad as u32);
                    return Ok(found);
                }
                rest *= 4;
            }
            let mut run = u.run(all.len());
            // The run ends with the first of its frames in which it rests.
            for frame in std::mem::take(&mut run.inputs) {
                run.inputs.push(frame);
                if run.inputs.len() > bad && run.replay(c, forever).is_some() {
                    break;
                }
            }
            if run.replay(c, forever).is_none() {
                return Err(io::Error::other("the run of the search is not one"));
            }
            found.run = Some(run);
            return Ok(found);
        }
        if any != 0 {
            let any = u.lit(any);
            u.solver.clause(&[!any]);
        }
        found.clean = all.len() as u32;
        if !more {
            return Ok(found);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aiger::parse;

    /// A counter of this many bits that is bad when all of them are set, and
    /// that only counts while the input is high.
    fn counter(bits: usize, constraint: &str) -> Circuit {
        let mut gates = vec![];
        let mut next = 2 * (bits + 2);
        let mut and = |a: usize, b: usize| {
            gates.push(format!("{next} {a} {b}\n"));
            next += 2;
            next - 2
        };
        let mut latches = String::new();
        let mut carry = 2;
        let mut all = 1;
        for i in 0..bits {
            let q = 2 * (i + 2);
            let both = and(q, carry);
            let neither = and(q ^ 1, carry ^ 1);
            latches += &format!("{q} {}\n", and(both ^ 1, neither ^ 1));
            carry = both;
            all = and(all, q);
        }
        let constraints = usize::from(!constraint.is_empty());
        let text = format!(
            "aag {} 1 {bits} 0 {} 1 {constraints}\n2\n{latches}{all}\n{constraint}{}",
            next / 2 - 1,
            gates.len(),
            gates.concat()
        );
        parse(text.as_bytes()).unwrap()
    }

    #[test]
    fn the_nearest_violation_is_found_and_replayed() {
        // Four bits are all set after fifteen increments, in frame 15.
        let c = counter(4, "");
        let far = violation(&c, 15, false, || false).unwrap();
        assert!(far.run.is_none() && far.clean == 15);
        let found = violation(&c, 64, false, || false).unwrap();
        let run = found.run.unwrap();
        assert_eq!((found.clean, run.inputs.len()), (4, 16));
        assert!(run.inputs[..15].iter().all(|frame| frame[0]));
        assert_eq!(run.replay(&c, false), Some(15));
        assert!(run.witness(&c).starts_with("1\nb0\n0000\n1\n"));
        // A run with one increment less is not a violation.
        let mut short = run;
        short.inputs[3][0] = false;
        assert_eq!(short.replay(&c, false), None);
    }

    #[test]
    fn a_forced_input_is_a_constant() {
        // The constraint keeps the input high, so each frame has one state.
        let c = counter(6, "2\n");
        let mut u = Unrolling::new(&c, || false);
        for _ in 0..63 {
            assert_eq!(u.frame(&|| false).unwrap().unwrap().bad, 0);
        }
        assert_eq!(u.frame(&|| false).unwrap().unwrap().bad, 1);
        assert_eq!(u.nodes.len(), 1 + 64);
        let run = violation(&c, 64, false, || false).unwrap().run.unwrap();
        assert_eq!(run.replay(&c, false), Some(63));
    }

    #[test]
    fn a_run_goes_on_only_where_the_constraints_let_it() {
        // A one shifts through three latches. The state is bad in frame 2
        // only, and it rests from frame 3 on.
        let live = parse(b"aag 4 0 3 0 1 1 0\n2 1\n4 2\n6 4\n8\n8 4 7\n").unwrap();
        let found = violation(&live, 32, true, || false).unwrap();
        let run = found.run.unwrap();
        assert_eq!((found.clean, run.inputs.len()), (1, 4));
        assert_eq!(run.replay(&live, true), Some(2));
        // A constraint on the last latch ends every run before frame 3.
        let dead = parse(b"aag 4 0 3 0 1 1 1\n2 1\n4 2\n6 4\n8\n7\n8 4 7\n").unwrap();
        let found = violation(&dead, 32, false, || false).unwrap();
        assert_eq!(found.run.unwrap().replay(&dead, false), Some(2));
        let found = violation(&dead, 32, true, || false).unwrap();
        assert!(found.run.is_none() && found.stuck == Some(2));
        // The counter rests in its bad state once the input is low.
        let c = counter(4, "");
        let run = violation(&c, 64, true, || false).unwrap().run.unwrap();
        assert_eq!(run.inputs.last(), Some(&vec![false]));
        assert_eq!(run.replay(&c, true), Some(15));
    }

    #[test]
    fn an_interrupted_search_is_an_error() {
        let c = counter(12, "");
        let e = violation(&c, 5000, false, || true).err().unwrap();
        assert_eq!(e.kind(), io::ErrorKind::TimedOut);
        let started = std::cell::Cell::new(false);
        let forced = counter(2, "2\n");
        let e = Unrolling::new(&forced, || false).frame(&|| started.replace(true));
        assert_eq!(e.err().unwrap().kind(), io::ErrorKind::TimedOut);
    }
}
