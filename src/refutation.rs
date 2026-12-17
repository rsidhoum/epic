//! The refutation under construction: the SAT problem made of the input
//! formulas and the critical formulas found so far, and the certified proof
//! once it is unsatisfiable. Every strategy ends here.

use crate::clausify::{Lit, clause_form};
use crate::cnf::Encoder;
use crate::euf;
use crate::formulas;
use crate::hol::{Lambda, Sorting, Sorts};
use crate::problem::Problem;
use crate::store::{AtomId, FId, Store, SymKind, TermId, TermNode};
use crate::tptp::{Role, Statement};
use crate::translate::{Input, translate};
use rustc_hash::{FxHashMap, FxHashSet};
use std::borrow::Cow;
use std::time::{Duration, Instant};

/// (epsilon term `e = eps x. A`, witness `t`): the critical formula
/// `A(t) => A(e)`.
pub type Pair = (TermId, TermId);

/// The most time spent on making a proof smaller.
const SHRINK_TIME: Duration = Duration::from_millis(1000);

/// The most conflicts spent on checking a propositional refutation.
pub(crate) const CHECK_CONFLICTS: usize = 2_000_000;

/// The most calls under soft assumptions before one without them (see
/// `Refutation::solve_soft`).
const SOFT_CALLS: usize = 4;

/// What every strategy needs to know.
#[derive(Clone)]
pub struct Config {
    pub deadline: Option<Instant>,
    /// Check the propositional refutation independently of the SAT solver.
    pub certify: bool,
    /// Reduce the critical formulas to a small core first, for a printed
    /// proof (else all of them are checked).
    pub minimize: bool,
    /// Print every critical formula as it is added (stderr).
    pub trace: bool,
    /// Look first for a core without the conjecture (`--cax`).
    pub cax: bool,
}

impl Config {
    pub fn expired(&self) -> bool {
        self.deadline.is_some_and(|d| Instant::now() >= d)
    }

    /// The end of a slice of `time`, at most the deadline.
    pub fn until(&self, time: Duration) -> Instant {
        let end = Instant::now() + time;
        self.deadline.map_or(end, |d| d.min(end))
    }
}

/// Stops a solver at the deadline.
pub struct Terminate {
    deadline: Option<Instant>,
}

impl Terminate {
    /// Stops the SAT solver at the deadline.
    pub(crate) fn new(deadline: Option<Instant>) -> Self {
        Terminate { deadline }
    }
}

impl cadical::Callbacks for Terminate {
    fn terminate(&mut self) -> bool {
        self.deadline.is_some_and(|d| Instant::now() >= d)
    }
}

pub(crate) type Solver = cadical::Solver<Terminate>;

/// A solver that stops at `deadline`.
pub(crate) fn new_solver(deadline: Option<Instant>) -> Solver {
    let mut sat: Solver = cadical::Solver::new();
    sat.set_callbacks(Some(Terminate::new(deadline)));
    sat
}

pub struct Proof {
    /// The input formulas used, by index: those of the problem, and then
    /// those of `defined`.
    pub inputs: Vec<usize>,
    /// The definitions of the lambda terms made in the search.
    pub defined: Vec<(Statement, Input)>,
    /// (epsilon term, witness, critical formula) of the instances used.
    pub core: Vec<(TermId, TermId, FId)>,
    /// The equality lemmas used: clauses valid in logic with equality.
    pub lemmas: Vec<(Vec<Lit>, FId)>,
    /// The number of critical formulas generated.
    pub generated: usize,
    /// The number of clauses of the propositional refutation.
    pub clauses: usize,
    /// `Some(n)`: refutation verified by the RUP checker with n lemmas.
    pub checked: Option<usize>,
}

#[derive(Default)]
pub struct Stats {
    /// The input formulas the search uses (some are left out by the axiom
    /// selection, or by native equality).
    pub kept: usize,
    /// The rounds of the axiom selection that reach an input.
    pub levels: u32,
    /// The input formulas that are goals: the conjecture, or those guessed.
    pub goals: usize,
    /// The order chosen for the problem, with `ord=auto`.
    pub order: Option<String>,
    /// With a setting that rewrites the input formulas (`crate::formulas`),
    /// what it did.
    pub formulas: Option<formulas::Counts>,
    pub rounds: usize,
    pub sat_ms: u128,
    pub certify_ms: u128,
}

pub struct Refutation<'a> {
    pub st: &'a mut Store,
    pub inputs: Vec<Input>,
    /// Per input formula, the formula that the search reads in its place:
    /// the input formula itself, or its rewriting (`crate::formulas`). The
    /// proof starts from the input formulas.
    search: Vec<FId>,
    /// (epsilon term, witness, critical formula): the critical formulas that
    /// give each formula of `search` from its input formula. They are part
    /// of every proof, never of the SAT problem of the search.
    links: Vec<(TermId, TermId, FId)>,
    /// The number of formulas of the problem, and the definitions of lambda
    /// terms made in the search: the last of `inputs`.
    statements: usize,
    defined: Vec<(Statement, Input)>,
    /// The types of the symbols of a higher-order problem.
    sorts: Option<Cow<'a, Sorts>>,
    pub config: &'a Config,
    /// The closed term that stands for "any value": the first constant of
    /// the problem, if there is one.
    pub bot: TermId,
    pub stats: Stats,
    enc: Encoder,
    sat: Solver,
    /// The model of the last satisfiable call, by SAT variable.
    model: Vec<bool>,
    added: FxHashSet<Pair>,
    instances: Vec<(TermId, TermId, FId)>,
    lemmas: Vec<(Vec<Lit>, FId)>,
    has_lemma: FxHashSet<FId>,
}

impl<'a> Refutation<'a> {
    pub fn new(st: &'a mut Store, problem: &'a Problem, config: &'a Config) -> Self {
        let constant = (0..st.terms.len() as TermId).find(|&t| match &st.terms[t as usize].node {
            TermNode::App(f, args) => args.is_empty() && st.syms[*f as usize].kind == SymKind::Func,
            _ => false,
        });
        let bot = constant.unwrap_or_else(|| {
            let c = st.sym("bot", 0, false);
            st.app(c, Vec::new())
        });
        Refutation {
            st,
            inputs: problem.inputs.clone(),
            search: problem.inputs.iter().map(|i| i.form).collect(),
            links: Vec::new(),
            statements: problem.statements.len(),
            defined: Vec::new(),
            sorts: problem.sorts.as_ref().map(Cow::Borrowed),
            config,
            bot,
            stats: Stats::default(),
            enc: Encoder::new(),
            sat: new_solver(config.deadline),
            model: Vec::new(),
            added: FxHashSet::default(),
            instances: Vec::new(),
            lemmas: Vec::new(),
            has_lemma: FxHashSet::default(),
        }
    }

    /// The search reads `search` in place of the input formulas, which
    /// the critical formulas `links` give (see `crate::formulas`). Before
    /// any input is added.
    pub fn set_search(&mut self, search: Vec<FId>, links: Vec<(TermId, TermId, FId)>) {
        debug_assert!(search.len() == self.inputs.len() && self.enc.nvars == 0);
        (self.search, self.links) = (search, links);
    }

    /// The formula that the search reads for input formula `i`.
    pub fn search_form(&self, i: usize) -> FId {
        self.search[i]
    }

    /// Add the input formulas; the atoms new to the SAT problem.
    pub fn add_inputs(&mut self) -> Vec<AtomId> {
        self.add_inputs_except(&[])
    }

    /// The same, without those that `left_out` marks. The schema of an
    /// epsilon term (`crate::raw`) is no assumption: it is added as the
    /// critical formula of its pair, which the search must read.
    pub fn add_inputs_except(&mut self, left_out: &[bool]) -> Vec<AtomId> {
        for i in 0..self.search.len() {
            if left_out.get(i) == Some(&true) {
                continue;
            }
            let form = self.search[i];
            match self.inputs[i].critical {
                Some(pair) => {
                    let critical = self.assert_critical(pair);
                    assert_eq!(critical, form, "the schema of an epsilon term is not critical");
                }
                None => self.enc.assert(self.st, form, true, None),
            }
        }
        self.flush()
    }

    /// Add the definition of a lambda term.
    pub fn define(&mut self, l: &Lambda) {
        let Some(sorts) = &mut self.sorts else { return };
        l.declare(sorts.to_mut());
        debug_assert!(l.definition.role == Role::Axiom);
        let statements = std::slice::from_ref(&l.definition);
        let Ok(mut inputs) = translate(self.st, statements, Some(sorts)) else { return };
        let Some(mut input) = inputs.pop() else { return };
        input.sources = vec![self.statements + self.defined.len()];
        self.enc.assert(self.st, input.form, true, None);
        self.defined.push((l.definition.clone(), input.clone()));
        self.search.push(input.form);
        self.inputs.push(input);
        self.flush();
    }

    /// Has the critical formula of `pair` been added?
    pub fn contains(&self, pair: Pair) -> bool {
        self.added.contains(&pair)
    }

    /// Add a critical formula; the atoms new to the SAT problem.
    pub fn add(&mut self, pair: Pair) -> Vec<AtomId> {
        if self.added.contains(&pair) {
            return Vec::new();
        }
        self.assert_critical(pair);
        self.flush()
    }

    /// The critical formula of the pair, which is in the SAT problem from
    /// now on.
    fn assert_critical(&mut self, (e, t): Pair) -> FId {
        let f = self.st.critical(e, t);
        if !self.added.insert((e, t)) {
            return f;
        }
        if self.config.trace {
            let st = &self.st;
            eprintln!(
                "% [{}] {} := {}   {}",
                self.stats.rounds,
                st.show_term(e),
                st.show_term(t),
                st.show_form(f)
            );
        }
        self.instances.push((e, t, f));
        self.enc.assert(self.st, f, true, None);
        f
    }

    /// Add a ground clause valid in logic with equality.
    pub fn add_lemma(&mut self, lits: Vec<Lit>) {
        let f = clause_form(self.st, &lits);
        if !self.has_lemma.insert(f) {
            return;
        }
        if self.config.trace {
            eprintln!("% [{}] equality   {}", self.stats.rounds, self.st.show_form(f));
        }
        self.lemmas.push((lits, f));
        self.enc.assert(self.st, f, true, None);
        self.flush();
    }

    fn flush(&mut self) -> Vec<AtomId> {
        for c in self.enc.out.drain(..) {
            self.sat.add_clause(c);
        }
        std::mem::take(&mut self.enc.new_atoms)
    }

    /// Is the SAT problem satisfiable? `None` at the deadline.
    pub fn solve(&mut self) -> Option<bool> {
        let t0 = Instant::now();
        let r = self.sat.solve();
        self.stats.sat_ms += t0.elapsed().as_millis();
        r
    }

    /// The same, but `None` also after `conflicts` conflicts: a check that
    /// must not hold up the search.
    pub fn solve_limited(&mut self, conflicts: i32) -> Option<bool> {
        // the limit holds for the next call only
        let set = self.sat.set_limit("conflicts", conflicts);
        debug_assert!(set.is_ok());
        self.solve()
    }

    /// The same, with a model that keeps the literals `soft` where it can:
    /// they are assumed, and those that the solver blames for an
    /// unsatisfiable answer are given up, in at most `SOFT_CALLS` calls.
    /// An unsatisfiable answer comes only from a call without assumptions:
    /// the problem alone is refuted. Also the number of literals given up.
    pub fn solve_soft(&mut self, soft: &[(AtomId, bool)]) -> (Option<bool>, usize) {
        let t0 = Instant::now();
        let mut assumed: Vec<i32> =
            soft.iter().filter_map(|&(a, v)| self.enc.atom_var(a).map(|x| if v { x } else { -x })).collect();
        assumed.sort_unstable();
        assumed.dedup();
        let n = assumed.len();
        let mut calls = 0;
        let r = loop {
            if assumed.is_empty() || calls == SOFT_CALLS {
                assumed.clear();
                break self.sat.solve();
            }
            calls += 1;
            match self.sat.solve_with(assumed.iter().copied()) {
                Some(false) => {
                    let before = assumed.len();
                    assumed.retain(|&x| !self.sat.failed(x));
                    if assumed.len() == before {
                        assumed.clear();
                    }
                }
                r => break r,
            }
        };
        self.stats.sat_ms += t0.elapsed().as_millis();
        (r, n - assumed.len())
    }

    /// Read the model off the solver, after a satisfiable call.
    pub fn read_model(&mut self) {
        self.model.clear();
        self.model.push(false);
        for v in 1..=self.enc.nvars {
            self.model.push(self.sat.value(v).unwrap_or(false));
        }
    }

    /// Is the atom in the SAT problem?
    pub fn has_atom(&self, a: AtomId) -> bool {
        self.enc.atom_var(a).is_some()
    }

    /// The value of an atom in the model: false if it is outside the SAT
    /// problem, or newer than the model.
    pub fn atom_value(&self, a: AtomId) -> bool {
        self.enc.atom_var(a).is_some_and(|v| self.model.get(v as usize).copied().unwrap_or(false))
    }

    pub fn instances(&self) -> usize {
        self.instances.len()
    }

    /// The critical formula added last.
    pub fn last_form(&self) -> Option<FId> {
        self.instances.last().map(|i| i.2)
    }

    pub fn lemmas(&self) -> usize {
        self.lemmas.len()
    }

    pub fn atoms(&self) -> usize {
        self.enc.natoms()
    }

    pub fn clauses(&self) -> usize {
        self.enc.nclauses
    }

    /// The certified proof, once the SAT problem is unsatisfiable.
    pub fn proof(&mut self) -> Proof {
        let t0 = Instant::now();
        let mut proof = if self.config.minimize { self.core() } else { None }.unwrap_or_else(|| Proof {
            inputs: (0..self.inputs.len()).filter(|&i| self.inputs[i].critical.is_none()).collect(),
            defined: self.defined.clone(),
            core: self.instances.iter().chain(self.own_links()).copied().collect(),
            lemmas: self.lemmas.clone(),
            generated: self.instances.len() + self.own_links().count(),
            clauses: 0,
            checked: None,
        });
        if self.config.certify {
            self.check(&mut proof);
        }
        self.stats.certify_ms = t0.elapsed().as_millis();
        proof
    }

    /// Once the SAT problem is unsatisfiable: is it still, in a higher-order
    /// problem, with the witnesses that respect the types? The search takes
    /// no notice of types: those that do not are replaced here, before the
    /// proof.
    pub fn well_sorted(&mut self) -> bool {
        let Some(sorts) = &self.sorts else { return true };
        let mut s = Sorting::new(self.st, sorts, self.bot);
        let mut instances = Vec::new();
        for &(e, t, _) in &self.instances {
            let (e, t) = s.pair(e, t);
            instances.push((e, t, s.st.critical(e, t)));
        }
        let lemmas: Vec<Vec<Lit>> =
            self.lemmas.iter().map(|(l, _)| l.iter().map(|&(a, v)| (s.atom(a), v)).collect()).collect();
        let eq = self.st.sym("=", 2, true);
        let mut out = Vec::new();
        for l in lemmas {
            if euf::valid(self.st, eq, &l) {
                let f = clause_form(self.st, &l);
                out.push((l, f));
            }
        }
        let same = instances == self.instances && out == self.lemmas;
        if !same {
            let mut enc = Encoder::new();
            let forms = self.search.iter().copied();
            for f in forms.chain(instances.iter().map(|i| i.2)).chain(out.iter().map(|l| l.1)) {
                enc.assert(self.st, f, true, None);
            }
            let mut sat = new_solver(self.config.deadline);
            for c in enc.out.drain(..) {
                sat.add_clause(c);
            }
            if sat.solve() != Some(false) {
                return false;
            }
            (self.instances, self.lemmas) = (instances, out);
        }
        true
    }

    /// The inputs and instances that a refutation uses, found by a fresh
    /// solver under assumptions, then reduced while time allows. The links
    /// count as instances: the inputs give the search's formulas through
    /// them. The schema of an epsilon term is no input here: it is among
    /// the instances, and its guard guards nothing.
    fn core(&self) -> Option<Proof> {
        let mut enc = Encoder::new();
        let mut guarded = |f: Option<FId>| {
            let g = enc.new_var();
            if let Some(f) = f {
                enc.assert(self.st, f, true, Some(g));
            }
            g
        };
        let assumed = |i: &Input| i.critical.is_none().then_some(i.form);
        let input_guards: Vec<i32> = self.inputs.iter().map(|i| guarded(assumed(i))).collect();
        let mut guarded = |f: FId| guarded(Some(f));
        let instance_guards: Vec<i32> = self.instances.iter().map(|i| guarded(i.2)).collect();
        let links: Vec<_> = self.own_links().copied().collect();
        let link_guards: Vec<i32> = links.iter().map(|l| guarded(l.2)).collect();
        let lemma_guards: Vec<i32> = self.lemmas.iter().map(|l| guarded(l.1)).collect();
        let all: Vec<i32> = input_guards
            .iter()
            .chain(&instance_guards)
            .chain(&link_guards)
            .chain(&lemma_guards)
            .copied()
            .collect();
        let quick =
            if self.config.cax { self.without_conjecture(&enc.out, &all, &input_guards) } else { None };
        let on = match quick {
            Some(on) => on,
            None => {
                let mut sat = new_solver(self.config.deadline);
                for c in enc.out.drain(..) {
                    sat.add_clause(c);
                }
                let on = failed(&mut sat, &all)?;
                shrink(&mut sat, on, self.config.until(SHRINK_TIME))
            }
        };
        let on: FxHashSet<i32> = on.into_iter().collect();
        Some(Proof {
            inputs: (0..self.inputs.len()).filter(|&i| on.contains(&input_guards[i])).collect(),
            defined: self.defined.clone(),
            core: (0..self.instances.len())
                .filter(|&i| on.contains(&instance_guards[i]))
                .map(|i| self.instances[i])
                .chain((0..links.len()).filter(|&i| on.contains(&link_guards[i])).map(|i| links[i]))
                .collect(),
            lemmas: (0..self.lemmas.len())
                .filter(|&i| on.contains(&lemma_guards[i]))
                .map(|i| self.lemmas[i].clone())
                .collect(),
            generated: self.instances.len() + links.len(),
            clauses: 0,
            checked: None,
        })
    }

    /// The links that the search did not add as instances too.
    fn own_links(&self) -> impl Iterator<Item = &(TermId, TermId, FId)> {
        self.links.iter().filter(|l| !self.added.contains(&(l.0, l.1)))
    }

    /// The guards of `all` that refute the clauses without the inputs of
    /// the conjecture, if a solver of its own finds them in `SHRINK_TIME`:
    /// when the axioms alone are contradictory (`--cax`). If they are not,
    /// that call is satisfiable, and may take all that time.
    fn without_conjecture(
        &self,
        clauses: &[Vec<i32>],
        all: &[i32],
        input_guards: &[i32],
    ) -> Option<Vec<i32>> {
        let goal: FxHashSet<i32> = self
            .inputs
            .iter()
            .zip(input_guards)
            .filter(|(i, _)| i.role != Role::Axiom)
            .map(|(_, &g)| g)
            .collect();
        if goal.is_empty() {
            return None;
        }
        let end = self.config.until(SHRINK_TIME);
        let mut sat = new_solver(Some(end));
        for c in clauses {
            sat.add_clause(c.iter().copied());
        }
        let axioms: Vec<i32> = all.iter().copied().filter(|g| !goal.contains(g)).collect();
        let on = failed(&mut sat, &axioms)?;
        Some(shrink(&mut sat, on, end))
    }

    /// Rebuild the proof's critical formulas, check its equality lemmas by
    /// congruence closure, encode them afresh, and refute
    /// them again, trusting only the unit-propagation checker. At the
    /// deadline the proof stays unchecked.
    fn check(&mut self, proof: &mut Proof) {
        let config = self.config;
        let mut enc = Encoder::new();
        for &i in &proof.inputs {
            enc.assert(self.st, self.inputs[i].form, true, None);
        }
        for &(e, t, f) in &proof.core {
            if config.expired() {
                return;
            }
            let again = self.st.critical(e, t);
            assert_eq!(again, f, "critical formula is not reproduced by the constructor");
            enc.assert(self.st, again, true, None);
        }
        for (lits, f) in &proof.lemmas {
            if config.expired() {
                return;
            }
            let eq = self.st.sym("=", 2, true);
            assert!(euf::valid(self.st, eq, lits), "an equality lemma is not valid");
            assert_eq!(clause_form(self.st, lits), *f, "an equality lemma is not its clause");
            enc.assert(self.st, *f, true, None);
        }
        let clauses = std::mem::take(&mut enc.out);
        proof.clauses = clauses.len();
        proof.checked = crate::check::refute(&clauses, CHECK_CONFLICTS, &|| config.expired());
    }
}

/// The critical formulas that take a formula from the epsilon terms of its
/// variables `own` (outer ones first, each with the outer variables free)
/// to the values `vals` (a variable without one keeps its epsilon term),
/// outer ones first.
pub fn chain(st: &mut Store, own: &[(u32, TermId)], vals: &FxHashMap<u32, TermId>) -> Vec<Pair> {
    let mut out = Vec::new();
    let mut cur: FxHashMap<u32, TermId> = FxHashMap::default();
    for &(v, e) in own {
        let e = st.subst_term(e, &|x| cur.get(&x).copied(), &mut FxHashMap::default());
        debug_assert!(st.is_ground(e), "outer variables come first");
        match vals.get(&v) {
            Some(&t) if t != e => {
                out.push((e, t));
                cur.insert(v, t);
            }
            _ => {
                cur.insert(v, e);
            }
        }
    }
    out
}

/// The assumptions that the solver used to refute `on`, if it is refuted.
pub(crate) fn failed(sat: &mut Solver, on: &[i32]) -> Option<Vec<i32>> {
    if sat.solve_with(on.iter().copied()) == Some(false) {
        Some(on.iter().copied().filter(|&g| sat.failed(g)).collect())
    } else {
        None
    }
}

/// A smaller refuted set of assumptions than `on`, until `until`: the core
/// of the core, then without each member in turn that is not needed.
fn shrink(sat: &mut Solver, mut on: Vec<i32>, until: Instant) -> Vec<i32> {
    while Instant::now() < until {
        match failed(sat, &on) {
            Some(f) if f.len() < on.len() => on = f,
            _ => break,
        }
    }
    let cands = on.clone();
    for x in cands {
        if Instant::now() >= until {
            break;
        }
        if !on.contains(&x) {
            continue;
        }
        let rest: Vec<i32> = on.iter().copied().filter(|&y| y != x).collect();
        if let Some(f) = failed(sat, &rest) {
            on = f;
        }
    }
    on
}

/// The epsilon terms of `! [y0..y(n-1)] : form`, outer variables first, each
/// with its variable. They stand for arbitrary elements, of which `form`
/// holds when a search has derived it, and their parameters are shared
/// (`Store::epsilon_shared`): with one parameter per occurrence, in a
/// problem with epsilon terms, those of a clause with six variables could
/// not be made.
pub fn own_terms(st: &mut Store, mut form: FId, n: u32) -> Vec<(u32, TermId)> {
    let mut gv = Vec::with_capacity(n as usize);
    for x in (0..n).rev() {
        let neg = st.f_not(form);
        let e = st.epsilon_shared(x, neg, true);
        form = st.subst1(form, x, e);
        gv.push((x, e));
    }
    gv.reverse();
    gv
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rewrite::closed_values;
    use crate::store::FNode;

    /// `p(y0,y0,..,y(n-1),y(n-1))`, and the constants `c0..c(n-1)`.
    fn clause(st: &mut Store, n: u32) -> (FId, Vec<TermId>) {
        let p = st.sym("p", 2 * n, true);
        let vars: Vec<TermId> = (0..n).map(|i| st.var(i)).collect();
        let atom = st.atom(p, vars.iter().flat_map(|&v| [v, v]).collect());
        let mut constants = Vec::new();
        for i in 0..n {
            let c = st.sym(&format!("c{i}"), 0, false);
            constants.push(st.app(c, Vec::new()));
        }
        (st.f_atom(atom), constants)
    }

    #[test]
    fn the_terms_of_a_clause_are_small_in_a_problem_with_epsilon_terms() {
        // six variables, twice each: with one parameter per occurrence the
        // term of the second one would have 3263442 parameters
        let n = 6;
        let mut st = Store::new();
        st.per_occurrence = true;
        let (form, constants) = clause(&mut st, n);
        let before = st.terms.len();
        let own = own_terms(&mut st, form, n);
        assert!(st.per_occurrence);
        assert!(st.terms.len() - before < 100, "{} terms", st.terms.len() - before);
        // each term has the outer variables as parameters
        for (i, &(x, e)) in own.iter().enumerate() {
            assert_eq!((x, st.args(e).len()), (i as u32, i));
        }
        // the chain of critical formulas takes the clause from its own
        // terms to the constants, one variable at a time
        let vals: FxHashMap<u32, TermId> = (0..n).zip(constants.iter().copied()).collect();
        let pairs = chain(&mut st, &own, &vals);
        assert_eq!(pairs.len(), n as usize);
        let mut steps: Vec<(FId, FId)> = Vec::new();
        for &(e, t) in &pairs {
            let f = st.critical(e, t);
            let FNode::Imp(a, b) = st.forms[f as usize] else { unreachable!() };
            steps.push((a, b));
        }
        let closed = closed_values(&mut st, &own);
        let at = |st: &mut Store, vals: &[TermId]| {
            let env = |v: u32| vals.get(v as usize).copied();
            let f = st.subst_form(form, &env, &mut FxHashMap::default(), &mut FxHashMap::default());
            st.f_not(f)
        };
        assert_eq!(steps[0].1, at(&mut st, &closed));
        for k in 1..steps.len() {
            assert_eq!(steps[k].1, steps[k - 1].0);
        }
        assert_eq!(steps[n as usize - 1].0, at(&mut st, &constants));
    }

    #[test]
    fn the_terms_of_a_clause_are_the_same_without_epsilon_terms() {
        // without epsilon terms in the input, parameters are shared anyway
        let (mut one, mut other) = (Store::new(), Store::new());
        let (form, _) = clause(&mut one, 4);
        let own = own_terms(&mut one, form, 4);
        let (mut f, _) = clause(&mut other, 4);
        for x in (0..4).rev() {
            let neg = other.f_not(f);
            let e = other.epsilon(x, neg, true);
            f = other.subst1(f, x, e);
            assert_eq!(e, own[x as usize].1);
        }
        assert_eq!((one.terms.len(), one.types.len()), (other.terms.len(), other.types.len()));
    }
}
