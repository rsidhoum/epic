//! CaDiCaL through its C interface, for what the `cadical` crate does not
//! offer: setting options (`ground` wants the solver to prefer false).

use std::ffi::{c_char, c_int, c_void, CString};
use std::time::Instant;

unsafe extern "C" {
    fn ccadical_init() -> *mut c_void;
    fn ccadical_release(p: *mut c_void);
    fn ccadical_add(p: *mut c_void, lit: c_int);
    fn ccadical_assume(p: *mut c_void, lit: c_int);
    fn ccadical_solve(p: *mut c_void) -> c_int;
    fn ccadical_val(p: *mut c_void, lit: c_int) -> c_int;
    fn ccadical_failed(p: *mut c_void, lit: c_int) -> c_int;
    fn ccadical_set_terminate(p: *mut c_void, state: *mut c_void, f: Option<extern "C" fn(*mut c_void) -> c_int>);
    fn ccadical_set_option(p: *mut c_void, name: *const c_char, val: c_int);
}

extern "C" fn past_deadline(state: *mut c_void) -> c_int {
    // SAFETY: `state` is the boxed deadline of the `RawSat` that registered
    // this callback, alive as long as its solver.
    let d = unsafe { &*(state as *const Option<Instant>) };
    d.map_or(false, |d| Instant::now() >= d) as c_int
}

pub struct RawSat {
    ptr: *mut c_void,
    deadline: Box<Option<Instant>>,
}

impl RawSat {
    /// A solver that gives up at `deadline`.
    pub fn new(deadline: Option<Instant>) -> Self {
        // SAFETY: a fresh solver; the callback state outlives it (dropped after release).
        unsafe {
            let ptr = ccadical_init();
            let mut deadline = Box::new(deadline);
            ccadical_set_terminate(ptr, &mut *deadline as *mut Option<Instant> as *mut c_void, Some(past_deadline));
            RawSat { ptr, deadline }
        }
    }

    pub fn set_option(&mut self, name: &str, val: i32) {
        let name = CString::new(name).unwrap();
        // SAFETY: valid solver and C string.
        unsafe { ccadical_set_option(self.ptr, name.as_ptr(), val) }
    }

    pub fn add_clause(&mut self, clause: &[i32]) {
        // SAFETY: valid solver; literals are nonzero.
        unsafe {
            for &l in clause {
                ccadical_add(self.ptr, l);
            }
            ccadical_add(self.ptr, 0);
        }
    }

    /// `Some(true)` satisfiable, `Some(false)` unsatisfiable, `None`
    /// stopped at the deadline.
    pub fn solve(&mut self) -> Option<bool> {
        if self.deadline.map_or(false, |d| Instant::now() >= d) {
            return None;
        }
        // SAFETY: valid solver.
        match unsafe { ccadical_solve(self.ptr) } {
            10 => Some(true),
            20 => Some(false),
            _ => None,
        }
    }

    pub fn solve_with(&mut self, assumptions: &[i32]) -> Option<bool> {
        // SAFETY: valid solver.
        unsafe {
            for &l in assumptions {
                ccadical_assume(self.ptr, l);
            }
        }
        self.solve()
    }

    /// The value of `lit` in the model of the last satisfiable call.
    pub fn value(&self, lit: i32) -> bool {
        // SAFETY: valid solver, after a satisfiable solve.
        unsafe { ccadical_val(self.ptr, lit) > 0 }
    }

    /// Was assumption `lit` used by the last unsatisfiable call?
    pub fn failed(&self, lit: i32) -> bool {
        // SAFETY: valid solver, after an unsatisfiable solve.
        unsafe { ccadical_failed(self.ptr, lit) != 0 }
    }
}

impl Drop for RawSat {
    fn drop(&mut self) {
        // SAFETY: released once; the deadline box is dropped after this.
        unsafe { ccadical_release(self.ptr) }
    }
}
