//! `fmb`: finite models of a first-order problem, size by size.
//!
//! The clauses are those of eres (`eres::input_clause_set`) over every
//! input formula, but the axioms of equality, which identity makes true;
//! there the epsilon terms of existential force are function symbols, as
//! Skolem functions would be. Each clause is flattened: a term `f(s)`
//! becomes a fresh variable `y` with the literal `f(y1..yk) != y`. For
//! the domain sizes 1, 2, ... in turn, the flat clauses are grounded on
//! the tuples that use the newest element, with a SAT variable per
//! predicate atom `p(d)` and per function value `f(d) = e`; a function
//! has at most one value at each tuple, and at least one under the
//! assumption that the size is the current one. An unsatisfiable answer
//! only means that no model has this size: the next size follows. A
//! satisfiable one gives the tables of the problem's symbols.
//!
//! The search proves nothing. Its only answer is a structure, which
//! `model::check` evaluates with epsilon semantics on the input formulas
//! and on the statements: a satisfiable answer rests on that check alone.
//!
//! The models of a size come in classes, whose members a renaming of the
//! elements turns into each other; symmetry breaking (as in Vampire)
//! looks at fewer of them. Any model can be renamed so that the values of
//! the constants, in the order of their first occurrence, appear first as
//! 0, 1, 2, ...: then the i-th constant (from 0) is at most i, and it is
//! d > 0 only if a constant before it is d - 1. For each new element d,
//! the search adds the clauses that the constants before the d-th are not
//! d, and that the d-th is d only if one before it is d - 1. They leave
//! out only models that have a renaming left in, and a model found is
//! checked as any other.
//!
//! The search stops (it gives up) past the largest size (`fmb:mN`), when
//! a size would ground over `fmb:iN` thousand clauses, and, when every
//! term of the clauses is a variable or a closed term, past the number of
//! closed terms: their values then form a model of the clauses if any
//! model does.
//!
//! With `fmb:sorts`, the clauses get the sorts of `crate::subsorts`, as
//! Vampire does by default. A bounded sort (no function of arity > 0 has
//! its values there, no positive equation has a variable side there) has
//! `min(n, b)` elements at size n, b the number of its constants: if a
//! model of size n exists, one exists where the sort has those elements
//! only, the values of its constants and copies of one of them. So its
//! variables, the arguments of that sort and the values of its
//! functions range over fewer elements, and the clauses are those of the
//! structure with a domain per sort. Its model has one domain again for
//! the check: an argument past the elements of its sort reads as 0
//! (`subsorts::map_back`), which keeps every clause true. When every sort
//! is bounded, the search stops past the largest bound: nothing new is
//! ground there. The structure per sort can be renamed in each sort on
//! its own, so the symmetries are broken in each: the clauses above are
//! those of the constants of a sort, in their order, for each sort that
//! gets the new element. (The clauses of all the constants together
//! still hold then: the i-th constant has at most as many constants of
//! its sort before it as i.)

use crate::eres;
use crate::model::{self, Checked, Structure};
use crate::problem::Problem;
use crate::refutation::{Config, Refutation, Solver, Terminate, new_solver};
use crate::sine::Selection;
use crate::store::{Store, SymId, SymKind, TermId, TermNode};
use crate::strategy::{Outcome, SLICE, Search, Step, setting};
use crate::subsorts::{self, Subsorts};
use rustc_hash::{FxHashMap, FxHashSet};
use std::time::Instant;

pub const SETTINGS: &str = "\
fmb:mN      largest domain tried (16)
fmb:iN      at most N thousand ground clauses per
            size (4000)
fmb:sorts   infer sorts; a sort where no function
            of arity > 0 takes its values and no
            positive equation has a variable side
            has at most as many elements as it has
            constants; symmetries are broken in each
            sort
";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Options {
    /// The largest domain tried.
    pub max_size: u32,
    /// The most ground clauses of one size, in thousands.
    pub max_instances: u32,
    /// Infer sorts, and bound those that only constants fill.
    pub sorts: bool,
}

impl Default for Options {
    fn default() -> Self {
        Options { max_size: 16, max_instances: 4000, sorts: false }
    }
}

impl Options {
    /// Reads a setting of the strategy string; false if it is not one of
    /// `fmb`.
    pub fn set(&mut self, s: &str) -> bool {
        match setting(s) {
            ("m", Some(n)) => self.max_size = n,
            ("i", Some(n)) => self.max_instances = n,
            ("sorts", None) => self.sorts = true,
            _ => return false,
        }
        true
    }

    /// The settings that differ from the default ones, as `set` reads them.
    pub fn settings(&self) -> Vec<String> {
        let d = Options::default();
        let mut out = Vec::new();
        if self.max_size != d.max_size {
            out.push(format!("m{}", self.max_size));
        }
        if self.max_instances != d.max_instances {
            out.push(format!("i{}", self.max_instances));
        }
        if self.sorts {
            out.push("sorts".to_string());
        }
        out
    }
}

/// A flat clause: its literals have no term but variables.
struct Flat {
    nvars: u32,
    /// The most elements of the sort of each variable (`u32::MAX`: any).
    caps: Box<[u32]>,
    /// `p(x1..xk)` or its negation.
    preds: Vec<(SymId, Box<[u32]>, bool)>,
    /// `f(x1..xk) != y`.
    funcs: Vec<(SymId, Box<[u32]>, u32)>,
    /// `x = y` or `x != y`.
    eqs: Vec<(u32, u32, bool)>,
}

#[derive(Debug, Default)]
struct Stats {
    /// The domain size tried last.
    size: u32,
    /// The ground clauses added.
    ground: usize,
    /// The calls of the SAT solver.
    calls: usize,
    /// The clauses that break symmetries.
    symmetry: usize,
}

pub struct Fmb<'a> {
    r: Refutation<'a>,
    problem: &'a Problem,
    clauses: Vec<Flat>,
    /// The function symbols of the clauses, with their arities.
    funcs: Vec<(SymId, u32)>,
    /// For each of them, the most elements of the sort of its value, then
    /// of each argument (`u32::MAX`: any).
    fcaps: Vec<Box<[u32]>>,
    /// The same for the arguments of the predicates of the clauses.
    pcaps: FxHashMap<SymId, Box<[u32]>>,
    /// With `fmb:sorts`: the sorts, and the largest bound if every sort
    /// has one.
    sorted: Option<(Subsorts, Option<u32>)>,
    /// The constants of the clauses, in the order of their first
    /// occurrence: that of the symmetry breaking. With sorts, a list per
    /// sort with the most elements of the sort (`u32::MAX`: any); else
    /// one list.
    constants: Vec<(Vec<SymId>, u32)>,
    /// With every term a variable or closed: the number of closed terms,
    /// the largest size worth trying.
    bound: Option<u32>,
    /// The size being tried, and whether its clauses are all in the SAT
    /// problem.
    n: u32,
    grounded: bool,
    /// Where the grounding of the size is: a flat clause, and a tuple
    /// among those that use the newest element.
    next: (usize, u64),
    sat: Solver,
    nvars: i32,
    /// The SAT variables of the atoms `p(d)`.
    pvars: FxHashMap<(SymId, Box<[u32]>), i32>,
    /// The SAT variables of the values `f(d) = e`, by `(f, d e)`.
    fvars: FxHashMap<(SymId, Box<[u32]>), i32>,
    /// The variable assumed for the size being tried: under it, the
    /// functions are total.
    assumed: i32,
    opts: Options,
    stats: Stats,
    model: Option<Checked>,
}

impl<'a> Fmb<'a> {
    /// The search, unless the problem is higher-order, has interpreted
    /// symbols or epsilon terms of its own (see `model::applies`), or a
    /// clause of it is empty or too large.
    pub fn new(st: &'a mut Store, problem: &'a Problem, config: &'a Config, opts: Options) -> Option<Self> {
        model::applies(problem, st).ok()?;
        let lifted = problem.lift(st)?;
        let using = problem.using(st, false, false, false, Selection::default());
        // the bound on the tree: the clauses are flattened as trees
        let set = eres::input_clause_set(st, &lifted, &using, 0, None, false);
        if set.refuted || set.dropped > 0 {
            return None;
        }
        let eq = st.find_sym("=", 2, true);
        let mut closed = FxHashSet::default();
        let mut epr = true;
        let mut clauses = Vec::new();
        let mut funcs = FxHashMap::default();
        let mut preds = FxHashMap::default();
        for (_, c) in &set.clauses {
            for &(a, _) in &c.lits {
                for &t in st.atoms[a as usize].args.iter() {
                    if st.is_ground(t) {
                        crate::rewrite::subterms(st, t, &mut Vec::new(), &mut closed);
                    } else if st.is_var(t).is_none() {
                        epr = false;
                    }
                }
            }
            clauses.push(flatten(st, &c.lits, c.nvars, eq, &mut funcs, &mut preds));
        }
        let bound = epr.then(|| closed.len().max(1).min(u32::MAX as usize) as u32);
        let mut seen = FxHashSet::default();
        let constants = clauses.iter().flat_map(|c: &Flat| &c.funcs).filter(|f| f.1.is_empty()).map(|f| f.0);
        let constants: Vec<SymId> = constants.filter(|&f| seen.insert(f)).collect();
        let mut funcs: Vec<(SymId, u32)> = funcs.into_iter().collect();
        funcs.sort_unstable();
        let sorted =
            opts.sorts.then(|| Subsorts::of_clauses(st, set.clauses.iter().map(|(_, c)| &c.lits[..])));
        // the most elements of each sort, and of each place
        let caps: Vec<u32> = sorted
            .as_ref()
            .map_or(Vec::new(), |s| (0..s.count() as u32).map(|k| s.bound(k).unwrap_or(u32::MAX)).collect());
        let cap = |sort: Option<u32>| sort.map_or(u32::MAX, |k| caps[k as usize]);
        let place = |f: SymId, i: u32| cap(sorted.as_ref().and_then(|s| s.place(f, i)));
        for (k, (c, (_, input))) in clauses.iter_mut().zip(&set.clauses).enumerate() {
            // a variable of the clause, or one for a term `f(..)`
            let mut of: Vec<u32> =
                (0..input.nvars).map(|v| cap(sorted.as_ref().and_then(|s| s.var(k as u32, v)))).collect();
            of.resize(c.nvars as usize, u32::MAX);
            for (f, _, y) in &c.funcs {
                of[*y as usize] = place(*f, 0);
            }
            c.caps = of.into();
        }
        let fcaps = funcs.iter().map(|&(f, arity)| (0..=arity).map(|i| place(f, i)).collect()).collect();
        let pcaps =
            preds.into_iter().map(|(p, arity)| (p, (1..=arity).map(|i| place(p, i)).collect())).collect();
        let largest = caps.iter().all(|&c| c < u32::MAX).then(|| caps.iter().copied().max().unwrap_or(1));
        let constants = match &sorted {
            Some(s) => {
                let mut lists: Vec<(Option<u32>, Vec<SymId>)> = Vec::new();
                for c in constants {
                    let sort = s.place(c, 0);
                    match lists.iter_mut().find(|l| l.0 == sort) {
                        Some(l) => l.1.push(c),
                        None => lists.push((sort, vec![c])),
                    }
                }
                lists.into_iter().map(|(sort, list)| (list, cap(sort))).collect()
            }
            None => vec![(constants, u32::MAX)],
        };
        let sorted = sorted.map(|s| (s, largest));
        let r = Refutation::new(st, problem, config);
        Some(Fmb {
            r,
            problem,
            clauses,
            funcs,
            fcaps,
            pcaps,
            sorted,
            constants,
            bound,
            n: 1,
            grounded: false,
            next: (0, 0),
            sat: new_solver(None),
            nvars: 0,
            pvars: FxHashMap::default(),
            fvars: FxHashMap::default(),
            assumed: 0,
            opts,
            stats: Stats::default(),
            model: None,
        })
    }

    fn fresh(&mut self) -> i32 {
        self.nvars += 1;
        self.nvars
    }

    /// The ground clauses of size `n` that are new, until `until`; true
    /// when all are in.
    fn ground(&mut self, until: Instant) -> bool {
        let n = self.n;
        while self.next.0 < self.clauses.len() {
            let (k, start) = self.next;
            let tuples = Tuples::new(n, &self.clauses[k].caps);
            let mut i = start;
            while i < tuples.total {
                let tuple = tuples.nth(i);
                self.instance(k, &tuple);
                i += 1;
                if i.is_multiple_of(4096) && Instant::now() >= until {
                    self.next = (k, i);
                    return false;
                }
            }
            self.next = (k + 1, 0);
        }
        // a function has at most one value, and one under the size, each
        // argument and the value in the range of its sort
        self.assumed = self.fresh();
        let size = self.assumed;
        for k in 0..self.funcs.len() {
            let f = self.funcs[k].0;
            let caps = self.fcaps[k].clone();
            let (values, grows) = (n.min(caps[0]), n.min(caps[0]) > (n - 1).min(caps[0]));
            let ranges: Vec<u64> = caps[1..].iter().map(|&c| n.min(c) as u64).collect();
            for i in 0..ranges.iter().product() {
                let mut rest = i;
                let d: Vec<u32> = ranges
                    .iter()
                    .map(|&r| {
                        let x = rest % r;
                        rest /= r;
                        x as u32
                    })
                    .collect();
                let vals: Vec<i32> = (0..values)
                    .map(|e| sat_var(&mut self.fvars, &mut self.nvars, (f, value_key(&d, e))))
                    .collect();
                let old = d.iter().zip(&caps[1..]).all(|(&x, &c)| x < (n - 1).min(c));
                for e2 in 0..values as usize {
                    for e1 in 0..e2 {
                        if !old || grows && e2 + 1 == values as usize {
                            self.sat.add_clause([-vals[e1], -vals[e2]]);
                        }
                    }
                }
                self.sat.add_clause(vals.iter().copied().chain([-size]));
            }
        }
        self.break_symmetries();
        true
    }

    /// The clauses that break symmetries (see the head of the module), for
    /// the newest element `d`, in each list of constants whose sort gets
    /// it: the constants before the d-th are not `d`, and the d-th is `d`
    /// only if one before it is `d - 1`.
    fn break_symmetries(&mut self) {
        let d = self.n - 1;
        for k in 0..self.constants.len() {
            if self.constants[k].1 < self.n {
                continue;
            }
            let list = self.constants[k].0.clone();
            for i in 0..list.len().min(d as usize + 1) {
                let x = self.value(list[i], d);
                if i < d as usize {
                    self.sat.add_clause([-x]);
                } else if d > 0 {
                    let before: Vec<i32> = (0..i).map(|j| self.value(list[j], d - 1)).collect();
                    self.sat.add_clause(before.into_iter().chain([-x]));
                } else {
                    continue;
                }
                self.stats.symmetry += 1;
            }
        }
    }

    /// The SAT variable of the value `c = e` of a constant.
    fn value(&mut self, c: SymId, e: u32) -> i32 {
        sat_var(&mut self.fvars, &mut self.nvars, (c, value_key(&[], e)))
    }

    /// The instance of flat clause `k` where its variables are `tuple`.
    fn instance(&mut self, k: usize, tuple: &[u32]) {
        let c = &self.clauses[k];
        if c.eqs.iter().any(|&(x, y, s)| (tuple[x as usize] == tuple[y as usize]) == s) {
            return; // true
        }
        let mut lits = Vec::with_capacity(c.preds.len() + c.funcs.len());
        for (p, args, s) in &c.preds {
            let key = (*p, args.iter().map(|&x| tuple[x as usize]).collect());
            let x = sat_var(&mut self.pvars, &mut self.nvars, key);
            lits.push(if *s { x } else { -x });
        }
        for (f, args, y) in &c.funcs {
            let key = (*f, args.iter().chain([y]).map(|&x| tuple[x as usize]).collect());
            lits.push(-sat_var(&mut self.fvars, &mut self.nvars, key));
        }
        self.sat.add_clause(lits);
        self.stats.ground += 1;
    }

    /// The structure of the last SAT model, on the symbols of the problem.
    fn structure(&self) -> Structure {
        let st = &*self.r.st;
        let n = self.n;
        let mut m = Structure { n, ..Structure::default() };
        let true_in = |v: i32| self.sat.value(v) == Some(true);
        for (&(p, ref args), &v) in &self.pvars {
            if st.syms[p as usize].kind != SymKind::Pred || !true_in(v) {
                continue;
            }
            let Some(size) = m.table_size(args.len() as u32) else { continue };
            let at = m.index(args);
            m.preds.entry(p).or_insert_with(|| vec![false; size])[at] = true;
        }
        for &(f, arity) in &self.funcs {
            if st.syms[f as usize].kind != SymKind::Func {
                continue;
            }
            let Some(size) = m.table_size(arity) else { continue };
            let mut table = vec![0; size];
            for (i, slot) in table.iter_mut().enumerate() {
                let d: Vec<u32> = (0..arity).map(|j| (i / (n as usize).pow(j) % n as usize) as u32).collect();
                let value =
                    (0..n).find(|&e| self.fvars.get(&(f, value_key(&d, e))).is_some_and(|&v| true_in(v)));
                *slot = value.unwrap_or(0);
            }
            m.funcs.insert(f, table);
        }
        m
    }

    /// The answer, if the structure passes the check.
    fn found(&mut self, m: Structure) -> Step {
        match model::check(self.r.st, self.problem, m) {
            Ok(checked) => {
                self.model = Some(checked);
                Step::Done(Outcome::Satisfiable)
            }
            Err(e) => {
                eprintln!("% fmb: {e}");
                Step::Stopped("its model fails the check")
            }
        }
    }

    /// The structure of the last SAT model with a domain per sort, on one
    /// domain: an argument past the elements of its sort reads as 0.
    fn structure_sorted(&self) -> Structure {
        let st = &*self.r.st;
        let n = self.n;
        let mut m = Structure { n, ..Structure::default() };
        let true_in = |v: i32| self.sat.value(v) == Some(true);
        let maps = |caps: &[u32]| -> Vec<Vec<u32>> {
            caps.iter().map(|&c| (0..n).map(|x| if x < n.min(c) { x } else { 0 }).collect()).collect()
        };
        let mut tables: FxHashMap<SymId, Vec<bool>> = FxHashMap::default();
        for (&(p, ref args), &v) in &self.pvars {
            if st.syms[p as usize].kind != SymKind::Pred || !true_in(v) {
                continue;
            }
            let Some(size) = m.table_size(args.len() as u32) else { continue };
            let at = m.index(args);
            tables.entry(p).or_insert_with(|| vec![false; size])[at] = true;
        }
        for (p, table) in tables {
            let Some(caps) = self.pcaps.get(&p) else { continue };
            m.preds.insert(p, subsorts::map_back(n, &table, &maps(caps)));
        }
        for (&(f, arity), caps) in self.funcs.iter().zip(&self.fcaps) {
            if st.syms[f as usize].kind != SymKind::Func {
                continue;
            }
            let Some(size) = m.table_size(arity) else { continue };
            let values = n.min(caps[0]);
            let mut table = vec![0; size];
            for (i, slot) in table.iter_mut().enumerate() {
                let d: Vec<u32> = (0..arity).map(|j| (i / (n as usize).pow(j) % n as usize) as u32).collect();
                let value = (0..values)
                    .find(|&e| self.fvars.get(&(f, value_key(&d, e))).is_some_and(|&v| true_in(v)));
                *slot = value.unwrap_or(0);
            }
            m.funcs.insert(f, subsorts::map_back(n, &table, &maps(&caps[1..])));
        }
        m
    }
}

impl<'a> Search<'a> for Fmb<'a> {
    fn step(&mut self) -> Step {
        if self.r.config.expired() {
            return Step::Done(Outcome::Timeout);
        }
        self.r.stats.rounds += 1;
        let until = self.r.config.until(SLICE);
        if !self.grounded {
            // past the largest bound, nothing new would be ground
            let largest = self.sorted.as_ref().and_then(|s| s.1);
            let past = |b: Option<u32>| b.is_some_and(|b| self.n > b);
            if self.n > self.opts.max_size || past(self.bound) || past(largest) {
                return Step::Stopped("no model up to the largest size");
            }
            if self.next == (0, 0) {
                // the size of the grounding, before anything is made: the
                // new instances, and about one clause per value of a function
                let n = self.n;
                let count =
                    self.clauses.iter().fold(0u64, |s, c| s.saturating_add(Tuples::new(n, &c.caps).total));
                let values = self.fcaps.iter().fold(0u64, |s, caps| {
                    s.saturating_add(caps.iter().fold(1u64, |p, &c| p.saturating_mul(n.min(c) as u64)))
                });
                if count.saturating_add(values) > self.opts.max_instances as u64 * 1000 {
                    return Step::Stopped("the grounding of the next size is too large");
                }
                self.stats.size = self.n;
            }
            if !self.ground(until) {
                return Step::Continue;
            }
            self.grounded = true;
        }
        self.sat.set_callbacks(Some(Terminate::new(Some(self.r.config.until(4 * SLICE)))));
        self.stats.calls += 1;
        let t0 = Instant::now();
        let answer = self.sat.solve_with([self.assumed]);
        self.r.stats.sat_ms += t0.elapsed().as_millis();
        match answer {
            None if self.r.config.expired() => Step::Done(Outcome::Timeout),
            None => Step::Continue,
            Some(false) => {
                self.n += 1;
                (self.grounded, self.next) = (false, (0, 0));
                Step::Continue
            }
            Some(true) => {
                let m = if self.sorted.is_some() { self.structure_sorted() } else { self.structure() };
                self.found(m)
            }
        }
    }

    fn refutation(&mut self) -> &mut Refutation<'a> {
        &mut self.r
    }

    fn statistics(&self) -> String {
        match &self.sorted {
            Some((s, _)) => {
                let capped = (0..s.count() as u32).filter(|&k| s.bound(k).is_some()).count();
                format!("{:?} sorts {} capped {capped}", self.stats, s.count())
            }
            None => format!("{:?}", self.stats),
        }
    }

    fn model(&mut self) -> Option<Checked> {
        self.model.take()
    }
}

/// The SAT variable of `key` in `vars`, made if new.
fn sat_var(vars: &mut FxHashMap<(SymId, Box<[u32]>), i32>, nvars: &mut i32, key: (SymId, Box<[u32]>)) -> i32 {
    *vars.entry(key).or_insert_with(|| {
        *nvars += 1;
        *nvars
    })
}

/// The key of the value `f(d) = e`: `d` then `e`.
fn value_key(d: &[u32], e: u32) -> Box<[u32]> {
    d.iter().copied().chain([e]).collect()
}

/// The clause `lits` (over the variables `0..nvars`), flattened; the
/// function and predicate symbols it has go to `funcs` and `preds`, with
/// their arities.
fn flatten(
    st: &Store,
    lits: &[(u32, bool)],
    nvars: u32,
    eq: Option<SymId>,
    funcs: &mut FxHashMap<SymId, u32>,
    preds: &mut FxHashMap<SymId, u32>,
) -> Flat {
    let mut c = Flat { nvars, caps: Box::default(), preds: Vec::new(), funcs: Vec::new(), eqs: Vec::new() };
    let mut named: FxHashMap<TermId, u32> = FxHashMap::default();
    for &(a, sign) in lits {
        let info = &st.atoms[a as usize];
        let args: Box<[u32]> =
            info.args.iter().map(|&t| flat_term(st, t, &mut c, &mut named, funcs)).collect();
        if Some(info.pred) == eq {
            c.eqs.push((args[0], args[1], sign));
        } else {
            preds.insert(info.pred, args.len() as u32);
            c.preds.push((info.pred, args, sign));
        }
    }
    c
}

/// The variable that stands for `t` in the flat clause `c`.
fn flat_term(
    st: &Store,
    t: TermId,
    c: &mut Flat,
    named: &mut FxHashMap<TermId, u32>,
    funcs: &mut FxHashMap<SymId, u32>,
) -> u32 {
    match &st.terms[t as usize].node {
        TermNode::Var(v) => *v,
        TermNode::App(f, args) => {
            if let Some(&y) = named.get(&t) {
                return y;
            }
            let xs: Box<[u32]> = args.iter().map(|&a| flat_term(st, a, c, named, funcs)).collect();
            let y = c.nvars;
            c.nvars += 1;
            funcs.insert(*f, args.len() as u32);
            c.funcs.push((*f, xs, y));
            named.insert(t, y);
            y
        }
    }
}

/// The tuples new at size `n` for variables whose sorts have at most
/// `caps` elements: place j ranges over `0..m[j]`, `m[j] = min(n,
/// caps[j])`, where it ranged over `0..old[j]` at size `n - 1` (one fewer,
/// or as many if the sort is full). A tuple is new if a place has its new
/// value `old[j]`. Without caps, these are the tuples that use `n - 1`.
struct Tuples {
    m: Vec<u64>,
    old: Vec<u64>,
    /// The number of new tuples whose first place at its new value is j.
    counts: Vec<u64>,
    total: u64,
}

impl Tuples {
    fn new(n: u32, caps: &[u32]) -> Tuples {
        let m: Vec<u64> = caps.iter().map(|&c| n.min(c) as u64).collect();
        let old: Vec<u64> = caps.iter().map(|&c| (n - 1).min(c) as u64).collect();
        let product = |xs: &[u64]| xs.iter().fold(1u64, |p, &x| p.saturating_mul(x));
        let counts: Vec<u64> = (0..m.len())
            .map(|j| if m[j] > old[j] { product(&old[..j]).saturating_mul(product(&m[j + 1..])) } else { 0 })
            .collect();
        // without variables, the clause is new at size 1 only
        let total = if m.is_empty() {
            (n == 1) as u64
        } else {
            counts.iter().fold(0, |s: u64, &c| s.saturating_add(c))
        };
        Tuples { m, old, counts, total }
    }

    /// The `i`-th new tuple: they are ordered by the first place at its new
    /// value, before which come older values, after which any.
    fn nth(&self, mut i: u64) -> Vec<u32> {
        let mut t = vec![0u32; self.m.len()];
        for j in 0..self.m.len() {
            if i < self.counts[j] {
                for (slot, &r) in t[j + 1..].iter_mut().zip(&self.m[j + 1..]).rev() {
                    *slot = (i % r) as u32;
                    i /= r;
                }
                for (slot, &r) in t[..j].iter_mut().zip(&self.old[..j]).rev() {
                    *slot = (i % r) as u32;
                    i /= r;
                }
                t[j] = self.old[j] as u32;
                return t;
            }
            i -= self.counts[j];
        }
        t
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The new tuples of a size are those that use its newest element,
    /// each once.
    #[test]
    fn new_tuples_are_enumerated_once() {
        for n in 1..5u32 {
            for v in 0..4u32 {
                let tuples = Tuples::new(n, &vec![u32::MAX; v as usize]);
                let count = tuples.total;
                let all: FxHashSet<Vec<u32>> = (0..count).map(|i| tuples.nth(i)).collect();
                assert_eq!(all.len() as u64, count, "{n} {v}");
                let want = (0..(n as u64).pow(v))
                    .filter(|&i| {
                        v == 0 && n == 1 || (0..v).any(|j| i / (n as u64).pow(j) % n as u64 == n as u64 - 1)
                    })
                    .count();
                assert_eq!(count, want as u64, "{n} {v}");
                assert!(all.iter().all(|t| t.iter().all(|&x| x < n) && (v == 0 || t.contains(&(n - 1)))));
            }
        }
    }

    /// With a cap per place, the new tuples of a size are those in the
    /// ranges of the size and not in those of the size before, each once,
    /// in the order of the tuples without caps when no cap is reached.
    #[test]
    fn new_tuples_in_ranges_are_enumerated_once() {
        for n in 1..5u32 {
            for v in 0..4usize {
                // every vector of caps of 1..4 entries
                for code in 0..4usize.pow(v as u32) {
                    let caps: Vec<u32> =
                        (0..v).map(|j| (code / 4usize.pow(j as u32) % 4) as u32 + 1).collect();
                    let tuples = Tuples::new(n, &caps);
                    let all: Vec<Vec<u32>> = (0..tuples.total).map(|i| tuples.nth(i)).collect();
                    let set: FxHashSet<&Vec<u32>> = all.iter().collect();
                    assert_eq!(set.len(), all.len(), "{n} {caps:?}");
                    let range = |size: u32, t: &[u32]| t.iter().zip(&caps).all(|(&x, &c)| x < size.min(c));
                    let want = (0..(n as usize).pow(v as u32))
                        .map(|i| {
                            (0..v).map(|j| (i / (n as usize).pow(j as u32) % n as usize) as u32).collect()
                        })
                        .filter(|t: &Vec<u32>| range(n, t) && (n == 1 || !range(n - 1, t)))
                        .filter(|t| !t.is_empty() || n == 1)
                        .count();
                    assert_eq!(all.len(), want, "{n} {caps:?}");
                    assert!(all.iter().all(|t| range(n, t) && (n == 1 || !range(n - 1, t))), "{n} {caps:?}");
                    if caps.iter().all(|&c| c >= n) {
                        let plain = Tuples::new(n, &vec![u32::MAX; v]);
                        assert_eq!(all, (0..plain.total).map(|i| plain.nth(i)).collect::<Vec<_>>());
                    }
                }
            }
        }
    }
}
