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
//! unsatisfiable answer is a refutation, checked as any other. A
//! satisfiable one once nothing is left to add proves nothing here: the
//! search stops.

use crate::problem::Problem;
use crate::refutation::{Config, Refutation};
use crate::store::{AtomId, FId, FNode, Store, SymKind, TermId};
use crate::strategy::{Outcome, SLICE, Search, Step, setting};
use crate::tptp;
use rustc_hash::FxHashSet;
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
}

impl<'a> Herbrand<'a> {
    /// The search, if the problem is first-order, without equality, without
    /// epsilon terms of its own, without function symbols with arguments,
    /// and its lifted inputs have no term but variables and closed terms.
    pub fn new(st: &'a mut Store, problem: &'a Problem, config: &'a Config, opts: Options) -> Option<Self> {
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
        let mut r = Refutation::new(st, problem, config);
        if hu.is_empty() {
            hu.push(r.bot);
        }
        let atoms = r.add_inputs();
        let mut me = Herbrand {
            r,
            hu,
            gamma: Vec::new(),
            seen: FxHashSet::default(),
            next: (0, 0),
            opts,
            stats: Stats::default(),
        };
        me.note(&atoms);
        Some(me)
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
            Some(true) if full => Step::Stopped,
            Some(true) if self.next.0 < self.gamma.len() => Step::Continue,
            Some(true) => Step::Stopped,
        }
    }

    fn refutation(&mut self) -> &mut Refutation<'a> {
        &mut self.r
    }

    fn statistics(&self) -> String {
        format!("{:?} domain {}", self.stats, self.hu.len())
    }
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
