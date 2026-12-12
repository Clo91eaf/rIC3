use giputils::TerminateCtrl;
use logicrs::{Lit, LitVec, Var, satif::Satif};
use std::ffi::{CString, c_char, c_int, c_void};

unsafe extern "C" {
    fn kissat_init() -> *mut c_void;
    fn kissat_release(s: *mut c_void);
    fn kissat_add(s: *mut c_void, lit: c_int);
    fn kissat_solve(s: *mut c_void) -> c_int;
    fn kissat_value(s: *mut c_void, lit: c_int) -> c_int;
    fn kissat_set_option(s: *mut c_void, op: *mut c_char, v: c_int) -> c_int;
    fn kissat_terminate(s: *mut c_void);
    fn kissat_set_conflict_limit(s: *mut c_void, limit: u32);
    fn kissat_set_terminate(
        s: *mut c_void,
        state: *mut c_void,
        callback: Option<unsafe extern "C" fn(*mut c_void) -> c_int>,
    );
}

fn lit_to_kissat_lit(lit: &Lit) -> i32 {
    let mut res = Into::<usize>::into(lit.var()) as i32 + 1;
    if !lit.polarity() {
        res = -res;
    }
    res
}

#[allow(unused)]
fn kissat_lit_to_lit(lit: i32) -> Lit {
    let p = lit > 0;
    let v = Var::new(lit.unsigned_abs() as usize - 1);
    Lit::new(v, p)
}

pub struct Kissat {
    solver: *mut c_void,
    num_var: usize,
}

impl Kissat {
    pub fn new() -> Self {
        let solver = unsafe { kissat_init() };
        #[allow(dangling_pointers_from_temporaries)]
        unsafe {
            kissat_set_option(solver, CString::new("quiet").unwrap().as_ptr() as *mut _, 1)
        };
        Self { solver, num_var: 0 }
    }
}

impl Satif for Kissat {
    #[inline]
    fn new_var(&mut self) -> Var {
        self.num_var += 1;
        Var::new(self.num_var - 1)
    }

    #[inline]
    fn num_var(&self) -> usize {
        self.num_var
    }

    #[inline]
    fn add_clause(&mut self, clause: &[Lit]) {
        for lit in clause.iter().map(lit_to_kissat_lit) {
            unsafe { kissat_add(self.solver, lit) };
        }
        unsafe { kissat_add(self.solver, 0) };
    }

    fn solve(&mut self, assumps: &[Lit]) -> bool {
        if !assumps.is_empty() {
            panic!("unsupport assumption");
        }
        match unsafe { kissat_solve(self.solver) } {
            10 => true,
            20 => false,
            _ => panic!(),
        }
    }

    fn solve_with_constraint(&mut self, assumps: &[Lit], constraint: Vec<LitVec>) -> bool {
        self.try_solve(assumps, constraint).unwrap()
    }

    fn try_solve(&mut self, assumps: &[Lit], constraint: Vec<LitVec>) -> Option<bool> {
        if !assumps.is_empty() {
            panic!("unsupport assumption");
        }
        if !constraint.is_empty() {
            panic!("unsupport constraint");
        }
        match unsafe { kissat_solve(self.solver) } {
            10 => Some(true),
            20 => Some(false),
            _ => None,
        }
    }

    fn sat_value(&self, lit: Lit) -> Option<bool> {
        let lit = lit_to_kissat_lit(&lit);
        let res = unsafe { kissat_value(self.solver, lit) };
        if res == lit {
            Some(true)
        } else if res == -lit {
            Some(false)
        } else {
            None
        }
    }

    fn set_seed(&mut self, seed: u64) {
        unsafe {
            kissat_set_option(
                self.solver,
                CString::new("seed").unwrap().as_ptr() as *mut _,
                seed as i32,
            )
        };
    }

    fn get_terminate_ctrl(&mut self) -> Box<dyn TerminateCtrl> {
        Box::new(KissatTerminateCtrl {
            solver: self.solver,
        })
    }
}

impl Kissat {
    /// Run one non-incremental query on the calling thread. Kissat calls
    /// the cancellation predicate synchronously during this solve.
    pub fn solve_bounded<F: Fn() -> bool>(&mut self, limit: u32, stop: F) -> Option<bool> {
        unsafe extern "C" fn poll<F: Fn() -> bool>(data: *mut c_void) -> c_int {
            // SAFETY: the predicate lives through the call below and is
            // unregistered before solve_bounded returns.
            let stop = unsafe { &*data.cast::<F>() };
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(stop)).unwrap_or(true) as c_int
        }
        if stop() {
            return None;
        }
        // SAFETY: the solver is exclusively borrowed and the callback
        // cannot outlive its stack-allocated state.
        let code = unsafe {
            kissat_set_conflict_limit(self.solver, limit);
            kissat_set_terminate(
                self.solver,
                std::ptr::from_ref(&stop).cast_mut().cast(),
                Some(poll::<F>),
            );
            let result = kissat_solve(self.solver);
            kissat_set_terminate(self.solver, std::ptr::null_mut(), None);
            result
        };
        match code {
            10 => Some(true),
            20 => Some(false),
            _ => None,
        }
    }

    pub fn terminate(&mut self) {
        unsafe { kissat_terminate(self.solver) }
    }
}

impl Drop for Kissat {
    fn drop(&mut self) {
        unsafe { kissat_release(self.solver) }
    }
}

impl Default for Kissat {
    fn default() -> Self {
        Self::new()
    }
}

unsafe impl Sync for Kissat {}

unsafe impl Send for Kissat {}

struct KissatTerminateCtrl {
    solver: *mut c_void,
}

unsafe impl Send for KissatTerminateCtrl {}
unsafe impl Sync for KissatTerminateCtrl {}

impl TerminateCtrl for KissatTerminateCtrl {
    fn terminate(&self) {
        unsafe {
            kissat_terminate(self.solver);
        }
    }
}

#[test]
fn test() {
    use logicrs::LitVec;
    let mut solver = Kissat::new();
    let lit0: Lit = solver.new_var().into();
    let lit1: Lit = solver.new_var().into();
    let lit2: Lit = solver.new_var().into();
    solver.add_clause(&LitVec::from([lit0, !lit2]));
    solver.add_clause(&LitVec::from([lit1, !lit2]));
    solver.add_clause(&LitVec::from([!lit0, !lit1, lit2]));
    solver.add_clause(&LitVec::from([lit2]));
    if solver.solve(&[]) {
        assert!(solver.sat_value(lit0).unwrap());
        assert!(solver.sat_value(lit1).unwrap());
        assert!(solver.sat_value(lit2).unwrap());
    } else {
        panic!()
    }
}

#[test]
fn bounded_queries_distinguish_cancellation_and_inconsistency() {
    let mut solver = Kissat::new();
    let x = solver.new_var().lit();
    solver.add_clause(&[x]);
    assert_eq!(solver.solve_bounded(100, || true), None);
    assert_eq!(solver.solve_bounded(100, || false), Some(true));
    assert_eq!(solver.sat_value(x), Some(true));
    let mut solver = Kissat::new();
    let x = solver.new_var().lit();
    solver.add_clause(&[x]);
    solver.add_clause(&[!x]);
    assert_eq!(solver.solve_bounded(100, || false), Some(false));
}
