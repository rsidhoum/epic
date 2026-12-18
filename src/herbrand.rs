//! `herbrand`: every critical formula over the closed terms, for problems
//! without function symbols.
//!
//! It applies when the lifted input formulas (`Lifted`, the variables of
//! universal force free) have no term but variables and closed terms, and
//! no function symbol has arguments: their Skolemized form, where the
//! epsilon terms of existential force are Skolem constants, is then EPR.
//! Its Herbrand universe is the finite set HU of the closed terms of the
//! lifted inputs (constants, and epsilon terms of existential force over
//! them), or `bot` if they have none.
//!
//! The search adds the critical formula `A(d) => A(e)` for every closed
//! epsilon term `e = eps x. A` of universal force of the input formulas
//! and every `d` of HU, and so for the epsilon terms that those formulas
//! bring (nested ones, at the values of the outer variables): their
//! number is bounded by the nesting of quantifiers. With them, every input
//! holds at every tuple of HU. Then it asks the SAT solver: an
//! unsatisfiable answer is a refutation, checked as any other.
//!
//! A satisfiable answer once nothing is left to add gives a structure:
//! the domain is HU, each term its own element, and a predicate holds
//! where its atom is true in the SAT model. Since every input holds at
//! every tuple of HU, this is a Herbrand model of the Skolemized inputs:
//! the statements hold in it, and `model::check` accepts it. Then the
//! answer is satisfiable (or counter-satisfiable), on that check alone.

use crate::model::{self, Checked, Structure};
use crate::problem::Problem;
use crate::refutation::{Config, Refutation};
use crate::store::{AtomId, FId, FNode, Store, SymKind, TermId, TermNode};
use crate::strategy::{Outcome, SLICE, Search, Step, setting};
use crate::tptp;
use rustc_hash::{FxHashMap, FxHashSet};
use std::time::Instant;

pub const SETTINGS: &str = "\
herbrand:iN at most N thousand critical formulas
            (200)
";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Options {
    /// The most critical formulas, in thousands.
    pub max_instances: u32,
}

impl Default for Options {
    fn default() -> Self {
        Options { max_instances: 200 }
    }
}

impl Options {
    /// Reads a setting of the strategy string; false if it is not one of
    /// `herbrand`.
    pub fn set(&mut self, s: &str) -> bool {
        match setting(s) {
            ("i", Some(n)) => self.max_instances = n,
            _ => return false,
        }
        true
    }

    /// The settings that differ from the default ones, as `set` reads them.
    pub fn settings(&self) -> Vec<String> {
        let d = Options::default();
        let mut out = Vec::new();
        if self.max_instances != d.max_instances {
            out.push(format!("i{}", self.max_instances));
        }
        out
    }
}

#[derive(Debug, Default)]
struct Stats {
    /// The closed epsilon terms of universal force met.
    universal: usize,
    /// The critical formulas added.
    pairs: usize,
    /// The calls of the SAT solver.
    calls: usize,
}

pub struct Herbrand<'a> {
    r: Refutation<'a>,
    problem: &'a Problem,
    /// HU: the closed terms of the lifted inputs.
    hu: Vec<TermId>,
    /// The closed epsilon terms of universal force met so far, in order.
    gamma: Vec<TermId>,
    seen: FxHashSet<TermId>,
    /// The next critical formula to add: an index of `gamma` and one of
    /// `hu`.
    next: (usize, usize),
    opts: Options,
    stats: Stats,
    /// The model, once checked.
    model: Option<Checked>,
}

impl<'a> Herbrand<'a> {
    /// The search, if it applies to the problem (see `universe`).
    pub fn new(st: &'a mut Store, problem: &'a Problem, config: &'a Config, opts: Options) -> Option<Self> {
        let mut hu = universe(st, problem)?;
        let mut r = Refutation::new(st, problem, config);
        if hu.is_empty() {
            hu.push(r.bot);
        }
        let atoms = r.add_inputs();
        let mut me = Herbrand {
            r,
            problem,
            hu,
            gamma: Vec::new(),
            seen: FxHashSet::default(),
            next: (0, 0),
            opts,
            stats: Stats::default(),
            model: None,
        };
        me.note(&atoms);
        Some(me)
    }

    /// Once nothing is left to add and the SAT problem is satisfiable: the
    /// answer, if its model passes the check.
    fn found(&mut self) -> Step {
        if model::applies(self.problem, self.r.st).is_err() {
            return Step::Stopped("no refutation, and no model can be checked for this problem");
        }
        self.r.read_model();
        let Some(m) = structure(&self.r, &self.hu) else {
            return Step::Stopped("no refutation, and no model: a table is too large");
        };
        match model::check(self.r.st, self.problem, m) {
            Ok(checked) => {
                self.model = Some(checked);
                Step::Done(Outcome::Satisfiable)
            }
            Err(e) => {
                eprintln!("% herbrand: {e}");
                Step::Stopped("its model fails the check")
            }
        }
    }

    /// Take note of the closed epsilon terms of universal force in the
    /// atoms.
    fn note(&mut self, atoms: &[AtomId]) {
        let st = &*self.r.st;
        let mut terms = Vec::new();
        for &a in atoms {
            for &t in st.atoms[a as usize].args.iter() {
                crate::rewrite::subterms(st, t, &mut terms, &mut self.seen);
            }
        }
        let new = terms.into_iter().filter(|&t| st.is_ground(t) && st.needs_instances(t));
        self.gamma.extend(new);
        self.stats.universal = self.gamma.len();
    }
}

impl<'a> Search<'a> for Herbrand<'a> {
    fn step(&mut self) -> Step {
        if self.r.config.expired() {
            return Step::Done(Outcome::Timeout);
        }
        self.r.stats.rounds += 1;
        let until = self.r.config.until(SLICE);
        let most = (self.opts.max_instances as usize).saturating_mul(1000);
        let mut full = false;
        while self.next.0 < self.gamma.len() {
            if self.r.instances() >= most {
                full = true;
                break;
            }
            let (g, h) = self.next;
            self.next = if h + 1 < self.hu.len() { (g, h + 1) } else { (g + 1, 0) };
            let (e, d) = (self.gamma[g], self.hu[h]);
            if e == d || self.r.contains((e, d)) {
                continue;
            }
            let atoms = self.r.add((e, d));
            self.stats.pairs += 1;
            self.note(&atoms);
            if self.stats.pairs.is_multiple_of(64) && Instant::now() >= until {
                break;
            }
        }
        self.stats.calls += 1;
        match self.r.solve() {
            None => Step::Done(Outcome::Timeout),
            Some(false) => Step::Done(Outcome::Proved),
            // the budget is spent: no model, no refutation
            Some(true) if full => Step::Stopped("its budget of instances is spent"),
            Some(true) if self.next.0 < self.gamma.len() => Step::Continue,
            Some(true) => self.found(),
        }
    }

    fn model(&mut self) -> Option<Checked> {
        self.model.take()
    }

    fn refutation(&mut self) -> &mut Refutation<'a> {
        &mut self.r
    }

    fn statistics(&self) -> String {
        format!("{:?} domain {}", self.stats, self.hu.len())
    }
}

/// HU, the closed terms of the lifted inputs (subterms included; none if
/// they have no closed term), if the search applies to the problem: it is
/// first-order, without equality, without epsilon terms of its own,
/// without function symbols with arguments, and its lifted inputs have no
/// term but variables and closed terms.
pub fn universe(st: &mut Store, problem: &Problem) -> Option<Vec<TermId>> {
    if problem.sorts.is_some() || st.per_occurrence || tptp::uses_equality(&problem.statements) {
        return None;
    }
    if st.syms.iter().any(|s| s.kind == SymKind::Func && s.arity > 0) {
        return None;
    }
    let lifted = problem.lift(st)?;
    let mut hu = Vec::new();
    let mut seen = FxHashSet::default();
    for l in &lifted {
        for a in atoms_of(st, l.lifted) {
            for &t in st.atoms[a as usize].args.iter() {
                if st.is_var(t).is_some() {
                    continue;
                }
                if !st.is_ground(t) {
                    return None;
                }
                crate::rewrite::subterms(st, t, &mut hu, &mut seen);
            }
        }
    }
    Some(hu)
}

/// The largest table of a structure.
pub(crate) const MAX_TABLE: usize = 10_000_000;

/// The structure that the last SAT model gives on the domain `hu`: each
/// term is its own element (`terms`), a constant is its element, and a
/// predicate holds where its atom is true; `None` if a table would be too
/// large.
pub fn structure(r: &Refutation, hu: &[TermId]) -> Option<Structure> {
    let st = &*r.st;
    let index: FxHashMap<TermId, u32> = hu.iter().enumerate().map(|(i, &t)| (t, i as u32)).collect();
    let mut m = Structure { n: hu.len() as u32, terms: hu.to_vec(), ..Structure::default() };
    for (i, &t) in hu.iter().enumerate() {
        if let TermNode::App(f, args) = &st.terms[t as usize].node
            && args.is_empty()
            && st.syms[*f as usize].kind == SymKind::Func
        {
            m.funcs.insert(*f, vec![i as u32]);
        }
    }
    for (a, info) in st.atoms.iter().enumerate() {
        if st.syms[info.pred as usize].name == "=" || !r.atom_value(a as AtomId) {
            continue;
        }
        let Some(args) = info.args.iter().map(|t| index.get(t).copied()).collect::<Option<Vec<u32>>>() else {
            continue;
        };
        let size = m.table_size(st.syms[info.pred as usize].arity).filter(|&s| s <= MAX_TABLE)?;
        let at = m.index(&args);
        m.preds.entry(info.pred).or_insert_with(|| vec![false; size])[at] = true;
    }
    Some(m)
}

/// The atoms of a formula, each once.
fn atoms_of(st: &Store, f: FId) -> Vec<AtomId> {
    fn walk(st: &Store, f: FId, seen: &mut FxHashSet<FId>, out: &mut Vec<AtomId>) {
        if !seen.insert(f) {
            return;
        }
        match &st.forms[f as usize] {
            FNode::True | FNode::False => {}
            FNode::Atom(a) => out.push(*a),
            FNode::Not(a) => walk(st, *a, seen, out),
            FNode::And(xs) | FNode::Or(xs) => xs.iter().for_each(|&x| walk(st, x, seen, out)),
            FNode::Imp(a, b) | FNode::Iff(a, b) => {
                walk(st, *a, seen, out);
                walk(st, *b, seen, out);
            }
        }
    }
    let mut out = Vec::new();
    walk(st, f, &mut FxHashSet::default(), &mut out);
    out
}
