//! Hash-consed e-nodes and congruence closure. Trace coincidences must
//! never enter this graph as equalities.
use malt_ir::{Op, Value};
use std::collections::HashMap;
pub type Id = usize;
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Node {
    Input(usize, u8),
    Const(Value),
    Binary(Op, Id, Id),
    Not(Id),
    Past(Id, u32),
}
#[derive(Default)]
pub struct Graph {
    nodes: Vec<Node>,
    parent: Vec<Id>,
    width: Vec<u8>,
    index: HashMap<Node, Id>,
}
impl Graph {
    pub fn root(&self, mut id: Id) -> Id {
        while self.parent[id] != id {
            id = self.parent[id]
        }
        id
    }
    fn canonical(&self, n: Node) -> Node {
        match n {
            Node::Binary(op, a, b) => {
                let (mut a, mut b) = (self.root(a), self.root(b));
                if a > b
                    && matches!(
                        op,
                        Op::Add
                            | Op::Mul
                            | Op::BitAnd
                            | Op::BitOr
                            | Op::Xor
                            | Op::Eq
                            | Op::And
                            | Op::Or
                    )
                {
                    std::mem::swap(&mut a, &mut b)
                }
                Node::Binary(op, a, b)
            }
            Node::Not(a) => Node::Not(self.root(a)),
            Node::Past(a, t) => Node::Past(self.root(a), t),
            other => other,
        }
    }
    pub fn insert(&mut self, n: Node) -> Option<Id> {
        let n = self.canonical(n);
        if let Some(&id) = self.index.get(&n) {
            return Some(self.root(id));
        }
        let w = match n {
            Node::Input(_, w) => Value::new(w, 0)?.width(),
            Node::Const(v) => v.width(),
            Node::Binary(op, a, b) => Value::new(self.width[a], 0)?
                .apply(op, Value::new(self.width[b], 0)?)?
                .width(),
            Node::Not(_) => 1,
            Node::Past(a, _) => self.width[a],
        };
        let id = self.parent.len();
        self.nodes.push(n.clone());
        self.width.push(w);
        self.parent.push(id);
        self.index.insert(n, id);
        Some(id)
    }
    fn merge(&mut self, a: Id, b: Id) -> bool {
        let (a, b) = (self.root(a), self.root(b));
        if a == b {
            return false;
        }
        assert_eq!(self.width[a], self.width[b]);
        let (keep, drop) = if matches!(self.nodes[b], Node::Const(_))
            || (!matches!(self.nodes[a], Node::Const(_)) && b < a)
        {
            (b, a)
        } else {
            (a, b)
        };
        self.parent[drop] = keep;
        true
    }
    pub fn saturate(&mut self) {
        use Node::*;
        use Op::*;
        loop {
            let mut changed = false;
            for i in 0..self.nodes.len() {
                let n = self.canonical(self.nodes[i].clone());
                if let Some(old) = self.index.insert(n.clone(), i) {
                    changed |= self.merge(i, old)
                }
                let literal = |a: Id| match self.nodes[a] {
                    Const(v) => Some(v),
                    _ => None,
                };
                let mut folded = None;
                let same = match n {
                    Past(a, 0) => Some(a),
                    Past(a, t) => match self.nodes[a] {
                        Past(x, u) => t.checked_add(u).and_then(|d| self.insert(Past(x, d))),
                        _ => None,
                    },
                    Not(a) => match self.nodes[a] {
                        Not(x) if self.width[x] == 1 => Some(x),
                        Const(v) => {
                            folded = Value::new(1, (v.bits() == 0) as u128);
                            None
                        }
                        _ => None,
                    },
                    Binary(op, a, b) => {
                        if let (Some(x), Some(y)) = (literal(a), literal(b)) {
                            folded = x.apply(op, y)
                        }
                        let zero = |x| literal(x).is_some_and(|v| v.bits() == 0);
                        match op {
                            Add | BitOr | Xor if zero(a) => Some(b),
                            Add | BitOr | Xor | Sub | Shl | Shr if zero(b) => Some(a),
                            Mul | BitAnd if zero(a) => Some(a),
                            Mul | BitAnd if zero(b) => Some(b),
                            BitOr | BitAnd if a == b => Some(a),
                            And | Or if a == b && self.width[a] == 1 => Some(a),
                            Or if zero(a) && self.width[b] == 1 => Some(b),
                            Or if zero(b) && self.width[a] == 1 => Some(a),
                            And if zero(a) || zero(b) => {
                                folded = Value::new(1, 0);
                                None
                            }
                            Sub | Xor | Lt | Eq | Le if a == b => {
                                folded = Value::new(self.width[i], matches!(op, Eq | Le) as u128);
                                None
                            }
                            _ => None,
                        }
                    }
                    _ => None,
                };
                if let Some(j) = same.or_else(|| folded.and_then(|v| self.insert(Const(v)))) {
                    changed |= self.merge(i, j)
                }
            }
            if !changed {
                break;
            }
        }
    }
}
#[test]
fn congruence() {
    let mut g = Graph::default();
    let a = g.insert(Node::Input(0, 64)).unwrap();
    let zero = g.insert(Node::Const(Value::new(64, 0).unwrap())).unwrap();
    let b = g.insert(Node::Binary(Op::Add, a, zero)).unwrap();
    let cmp = g.insert(Node::Binary(Op::Eq, a, b)).unwrap();
    let c = g.insert(Node::Past(a, 1)).unwrap();
    let d = g.insert(Node::Past(b, 1)).unwrap();
    let nested = g.insert(Node::Past(d, 2)).unwrap();
    let past = g.insert(Node::Past(a, 3)).unwrap();
    g.saturate();
    assert_eq!(g.root(nested), g.root(past));
    assert_eq!(
        g.root(cmp),
        g.insert(Node::Const(Value::new(1, 1).unwrap())).unwrap()
    );
    assert_eq!(g.root(c), g.root(d));
    assert_ne!(g.root(c), g.root(a));
}
