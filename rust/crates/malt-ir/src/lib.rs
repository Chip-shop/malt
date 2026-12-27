//! Shared, unsigned bit-vector semantics and property syntax.
pub mod aiger;
pub mod bmc;
pub mod formal;
mod induction;
pub mod process;
#[cfg(feature = "simulation")]
pub mod sim;
mod vcd;
pub use formal::Verdict;
use std::fmt::{self, Display, Formatter};
pub use vcd::Trace;
/// The fixed-width bit-vector representation used by expressions and VCD samples.
pub type BitVec = Value;

/// A 1–128 bit vector. Construction truncates to the specified width.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Value {
    width: u8,
    bits: u128,
}
impl Value {
    pub fn new(width: u8, bits: u128) -> Option<Self> {
        if !(1..=128).contains(&width) {
            return None;
        }
        Some(Self {
            width,
            bits: bits & (u128::MAX >> (128 - width)),
        })
    }
    pub fn width(self) -> u8 {
        self.width
    }
    pub fn bits(self) -> u128 {
        self.bits
    }
    pub fn signed(self) -> i128 {
        ((self.bits << (128 - self.width)) as i128) >> (128 - self.width)
    }
    pub fn apply(self, op: Op, b: Self) -> Option<Self> {
        use Op::*;
        let (x, y) = (self.bits, b.bits);
        if self.width != b.width && !matches!(op, Shl | Shr | And | Or | Implies) {
            return None;
        }
        let n = match op {
            Add => x.wrapping_add(y),
            Sub => x.wrapping_sub(y),
            Mul => x.wrapping_mul(y),
            BitAnd => x & y,
            BitOr => x | y,
            Xor => x ^ y,
            Shl | Shr if y >= self.width as u128 => 0,
            Shl => x << (y as u32),
            Shr => x >> (y as u32),
            _ => {
                return Self::new(
                    1,
                    match op {
                        Eq => x == y,
                        Lt => x < y,
                        Le => x <= y,
                        And => x != 0 && y != 0,
                        Or => x != 0 || y != 0,
                        Implies => x == 0 || y != 0,
                        _ => unreachable!(),
                    } as u128,
                );
            }
        };
        Self::new(self.width, n)
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Ord, PartialOrd)]
pub enum Op {
    Implies,
    Or,
    And,
    BitOr,
    Xor,
    BitAnd,
    Eq,
    Lt,
    Le,
    Shl,
    Shr,
    Add,
    Sub,
    Mul,
}
impl Op {
    fn syntax(self) -> (&'static str, u8) {
        use Op::*;
        match self {
            Implies => ("|->", 1),
            Or => ("||", 3),
            And => ("&&", 4),
            BitOr => ("|", 5),
            Xor => ("^", 6),
            BitAnd => ("&", 7),
            Eq => ("==", 8),
            Lt => ("<", 9),
            Le => ("<=", 9),
            Shl => ("<<", 10),
            Shr => (">>", 10),
            Add => ("+", 11),
            Sub => ("-", 11),
            Mul => ("*", 12),
        }
    }
}
/// Property syntax. Display preserves SystemVerilog operator precedence.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Ord, PartialOrd)]
pub enum Expr {
    Signal(String),
    Const(Value),
    Not(Box<Self>),
    Past(Box<Self>, u32),
    ZeroExtend(Box<Self>, u8),
    Binary(Op, Box<Self>, Box<Self>),
    Mux(Box<Self>, Box<Self>, Box<Self>),
}
impl Expr {
    pub fn signal(s: impl Into<String>) -> Self {
        Self::Signal(s.into())
    }
    pub fn binary(self, op: Op, b: Self) -> Self {
        Self::Binary(op, Box::new(self), Box::new(b))
    }
    fn render(&self, f: &mut Formatter<'_>, outer: u8) -> fmt::Result {
        let p = match self {
            Self::Mux(..) => 2,
            Self::Binary(op, ..) => op.syntax().1,
            Self::Not(_) => 13,
            _ => 14,
        };
        if p < outer {
            write!(f, "(")?
        }
        match self {
            Self::Signal(s) => write!(f, "{s}")?,
            Self::Const(v) => write!(f, "{}'d{}", v.width, v.bits)?,
            Self::ZeroExtend(e, w) => write!(f, "{w}'($unsigned({e}))")?,
            Self::Past(e, t) => write!(f, "$past({e}, {t})")?,
            Self::Not(e) => {
                write!(f, "!")?;
                e.render(f, p + 1)?
            }
            Self::Binary(op, a, b) => {
                a.render(f, p + u8::from(*op == Op::Implies))?;
                write!(f, " {} ", op.syntax().0)?;
                b.render(f, p + 1)?
            }
            Self::Mux(a, b, c) => {
                a.render(f, p + 1)?;
                write!(f, " ? ")?;
                b.render(f, p + 1)?;
                write!(f, " : ")?;
                c.render(f, p + 1)?
            }
        }
        if p < outer {
            write!(f, ")")?
        }
        Ok(())
    }
    pub fn assertion(&self, clock: &str, reset: Option<&Expr>) -> String {
        let disable = reset
            .map(|r| format!("disable iff ($sampled({r})) "))
            .unwrap_or_default();
        format!("assert property (@(posedge {clock}) {disable}{self});")
    }
}
impl Display for Expr {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        self.render(f, 0)
    }
}
#[test]
fn widths() {
    assert!(Value::new(0, 0).is_none());
    assert!(Value::new(129, 0).is_none());
    for w in [1, 64, 128] {
        let v = Value::new(w, u128::MAX).unwrap();
        assert_eq!(v.signed(), -1);
        assert_eq!(
            v.apply(Op::Shl, Value::new(128, w.into()).unwrap())
                .unwrap()
                .bits(),
            0
        );
        assert_eq!(
            v.apply(Op::Add, Value::new(w, 1).unwrap()).unwrap().bits(),
            0
        )
    }
    assert_eq!(Value::new(64, 1 << 63).unwrap().signed(), i64::MIN as i128);
}
#[test]
fn precedence() {
    let [s, a, b, y] = ["sel", "ra", "rb", "y"].map(Expr::signal);
    let m = Expr::Mux(s.into(), a.into(), b.into());
    assert_eq!(
        m.binary(Op::Or, y.clone()).to_string(),
        "(sel ? ra : rb) || y"
    );
    assert_eq!(
        y.clone()
            .binary(Op::Sub, y.clone().binary(Op::Add, y.clone()))
            .to_string(),
        "y - (y + y)"
    );
    assert_eq!(
        y.assertion("clk", Some(&Expr::signal("rst"))),
        "assert property (@(posedge clk) disable iff ($sampled(rst)) y);"
    );
}
