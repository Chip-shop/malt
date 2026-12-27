//! Owning, single-threaded binding. No unterminated clause can escape a call.
use std::{
    ffi::{c_char, c_int, c_void},
    num::NonZeroI32,
    ptr::NonNull,
};
type Raw = *mut c_void;
unsafe extern "C" {
    fn ccadical_init() -> Raw;
    fn ccadical_release(s: Raw);
    fn ccadical_add(s: Raw, l: i32);
    fn ccadical_assume(s: Raw, l: i32);
    fn ccadical_solve(s: Raw) -> i32;
    fn ccadical_failed(s: Raw, l: i32) -> i32;
    fn ccadical_val(s: Raw, l: i32) -> i32;
    fn ccadical_fixed(s: Raw, l: i32) -> i32;
    fn ccadical_freeze(s: Raw, l: i32);
    fn ccadical_limit(s: Raw, name: *const c_char, n: i32);
    fn ccadical_set_option(s: Raw, name: *const c_char, v: i32);
    fn ccadical_set_terminate(
        s: Raw,
        state: *mut c_void,
        stop: extern "C" fn(*mut c_void) -> c_int,
    );
}
type Stop = Box<dyn Fn() -> bool>;
extern "C" fn stopped(state: *mut c_void) -> c_int {
    // SAFETY: the solver owns the closure that it registered with this state.
    c_int::from(unsafe { (*state.cast::<Stop>())() })
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Ord, PartialOrd)]
pub struct Lit(NonZeroI32);
impl Lit {
    pub fn new(n: i32) -> Option<Self> {
        n.checked_abs()?;
        NonZeroI32::new(n).map(Self)
    }
    pub fn get(self) -> i32 {
        self.0.get()
    }
}
impl std::ops::Not for Lit {
    type Output = Self;
    fn not(self) -> Self {
        Self(-self.0)
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Sat,
    Unsat,
    Unknown,
}
pub enum Limit {
    Conflicts,
    Decisions,
}
pub struct Solver {
    ptr: NonNull<c_void>,
    status: Status,
    max: i32,
    stop: Option<Box<Stop>>,
}
impl Default for Solver {
    fn default() -> Self {
        let ptr = NonNull::new(unsafe { ccadical_init() }).expect("CaDiCaL allocation");
        unsafe { ccadical_set_option(ptr.as_ptr(), c"factorcheck".as_ptr(), 0) };
        Self {
            ptr,
            status: Status::Unknown,
            max: 0,
            stop: None,
        }
    }
}
impl Drop for Solver {
    fn drop(&mut self) {
        unsafe { ccadical_release(self.ptr.as_ptr()) }
    }
}
impl Solver {
    pub fn fresh(&mut self) -> Lit {
        self.max = self.max.checked_add(1).expect("variable exhaustion");
        Lit::new(self.max).unwrap()
    }
    fn track(&mut self, l: Lit) {
        self.max = self.max.max(l.get().abs());
        self.status = Status::Unknown;
    }
    pub fn clause(&mut self, clause: &[Lit]) {
        self.status = Status::Unknown;
        for &l in clause {
            self.track(l);
            unsafe { ccadical_add(self.ptr.as_ptr(), l.get()) }
        }
        unsafe { ccadical_add(self.ptr.as_ptr(), 0) }
    }
    pub fn assume(&mut self, l: Lit) {
        self.track(l);
        unsafe { ccadical_assume(self.ptr.as_ptr(), l.get()) }
    }
    pub fn solve(&mut self) -> Status {
        self.status = match unsafe { ccadical_solve(self.ptr.as_ptr()) } {
            10 => Status::Sat,
            20 => Status::Unsat,
            _ => Status::Unknown,
        };
        self.status
    }
    pub fn val(&self, l: Lit) -> Option<bool> {
        if self.status != Status::Sat {
            return None;
        }
        let v = unsafe { ccadical_val(self.ptr.as_ptr(), l.get().abs()) };
        (v != 0).then_some(v == l.get())
    }
    pub fn failed(&self, l: Lit) -> bool {
        self.status == Status::Unsat && unsafe { ccadical_failed(self.ptr.as_ptr(), l.get()) != 0 }
    }
    pub fn fixed(&self, l: Lit) -> Option<bool> {
        let v = unsafe { ccadical_fixed(self.ptr.as_ptr(), l.get()) };
        (v != 0).then_some(v > 0)
    }
    pub fn freeze(&mut self, l: Lit) {
        self.track(l);
        unsafe { ccadical_freeze(self.ptr.as_ptr(), l.get()) }
    }
    /// Give up a search, with an unknown status, as soon as this holds.
    pub fn interrupt(&mut self, stop: impl Fn() -> bool + 'static) {
        let stop = self.stop.insert(Box::new(Box::new(stop)));
        let state = (&raw mut **stop).cast();
        unsafe { ccadical_set_terminate(self.ptr.as_ptr(), state, stopped) }
    }
    pub fn limit(&mut self, limit: Limit, n: i32) {
        let name = match limit {
            Limit::Conflicts => c"conflicts",
            Limit::Decisions => c"decisions",
        };
        unsafe { ccadical_limit(self.ptr.as_ptr(), name.as_ptr(), n) }
    }
}
#[test]
fn incremental() {
    assert!(Lit::new(0).is_none() && Lit::new(i32::MIN).is_none());
    let mut s = Solver::default();
    let a = s.fresh();
    let b = s.fresh();
    s.freeze(a);
    s.clause(&[a, b]);
    s.clause(&[!b]);
    s.assume(!a);
    assert_eq!(s.solve(), Status::Unsat);
    assert!(s.failed(!a));
    s.limit(Limit::Conflicts, 100);
    assert_eq!(s.solve(), Status::Sat);
    assert_eq!(s.val(!a), Some(false));
    assert_eq!(s.fixed(!b), Some(true));
    s.clause(&[]);
    assert_eq!(s.val(a), None);
    assert_eq!(s.solve(), Status::Unsat);
}

#[test]
fn an_interrupted_search_is_unknown() {
    // Three pigeons in two holes need a search.
    let mut s = Solver::default();
    let x: Vec<[Lit; 2]> = (0..3).map(|_| [s.fresh(), s.fresh()]).collect();
    for p in &x {
        s.clause(p);
    }
    for hole in 0..2 {
        for (i, p) in x.iter().enumerate() {
            for q in &x[..i] {
                s.clause(&[!p[hole], !q[hole]]);
            }
        }
    }
    s.interrupt(|| true);
    assert_eq!(s.solve(), Status::Unknown);
    s.interrupt(|| false);
    assert_eq!(s.solve(), Status::Unsat);
}
