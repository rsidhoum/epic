//! Simplification of new instances (`subs`, as iProver's --inst_subs_new):
//! an instance that is a tautology, or that an instance with fewer
//! literals subsumes, is not added.
//!
//! This only applies to blocks whose matrix is a clause (a disjunction of
//! literals, as the blocks of input clauses are); the clause of an
//! instance is that matrix with every variable kept. Nothing is derived:
//! an instance left out only takes nothing to the SAT problem, so a proof
//! stays a proof. The strict subsumption (by fewer literals) keeps the
//! instances of a block from being subsumed by the more general ones they
//! are made from.

use super::InstGen;
use crate::index::dtree::DTree;
use crate::store::{AtomId, Store, SymId, TermId};
use crate::subsume::{match_atom, undo};
use rustc_hash::FxHashMap;
use std::cmp::Reverse;

/// The most literal matches tried for one new instance.
const STEPS: usize = 5000;

/// The instances, by their clauses, for the subsumption of new ones.
#[derive(Default)]
pub(super) struct Subsumers {
    /// Per instance (by number): its literals and its number of variables;
    /// no literals if its block is not a clause.
    clauses: Vec<(Vec<(AtomId, bool)>, u32)>,
    /// The instances by one of their literals (the largest, so that few
    /// queries meet it), by predicate and sign.
    index: FxHashMap<(SymId, bool), DTree>,
    found: Vec<u32>,
    /// The instance each candidate was last tried for.
    tried: Vec<u32>,
    bind: Vec<Option<TermId>>,
    trail: Vec<u32>,
}

impl Subsumers {
    pub(super) fn clear(&mut self) {
        *self = Subsumers::default();
    }

    /// Record the next instance with its clause, if any.
    pub(super) fn add(&mut self, st: &Store, clause: Option<Vec<(AtomId, bool)>>) {
        let i = self.clauses.len() as u32;
        let clause = clause.unwrap_or_default();
        let size = |a: AtomId| {
            st.atoms[a as usize].args.iter().fold(0u32, |n, &t| n.saturating_add(st.terms[t as usize].size))
        };
        if let Some(&(a, s)) = clause.iter().max_by_key(|&&(a, _)| (size(a), Reverse(a))) {
            let info = &st.atoms[a as usize];
            self.index.entry((info.pred, s)).or_insert_with(DTree::new).insert(st, &info.args, i);
        }
        let mut nvars = 0;
        for &(a, _) in &clause {
            st.atoms[a as usize].args.iter().for_each(|&t| st.max_var(t, &mut nvars));
        }
        self.clauses.push((clause, nvars));
        self.tried.push(u32::MAX);
    }

    /// Does the clause of a recorded instance with fewer literals subsume
    /// `c` (sorted, without repeats)?
    pub(super) fn subsumed(&mut self, st: &Store, c: &[(AtomId, bool)]) -> bool {
        let me = self.clauses.len() as u32;
        let mut steps = 0;
        for &(a, s) in c {
            let Some(tree) = self.index.get_mut(&(st.atoms[a as usize].pred, s)) else { continue };
            self.found.clear();
            tree.generalizations(st, &st.atoms[a as usize].args, &mut self.found);
            for k in 0..self.found.len() {
                let d = self.found[k] as usize;
                if self.tried[d] == me || self.clauses[d].0.len() >= c.len() {
                    continue;
                }
                self.tried[d] = me;
                let (lits, nvars) = &self.clauses[d];
                self.bind.clear();
                self.bind.resize(*nvars as usize, None);
                self.trail.clear();
                if subsumes(st, lits, c, &mut self.bind, &mut self.trail, &mut steps) {
                    return true;
                }
                if steps > STEPS {
                    return false;
                }
            }
        }
        false
    }
}

/// Does some substitution map every literal of `d` to a literal of `c`?
fn subsumes(
    st: &Store,
    d: &[(AtomId, bool)],
    c: &[(AtomId, bool)],
    bind: &mut [Option<TermId>],
    trail: &mut Vec<u32>,
    steps: &mut usize,
) -> bool {
    let Some((&(da, ds), rest)) = d.split_first() else { return true };
    for &(ca, cs) in c {
        if cs != ds || *steps > STEPS {
            continue;
        }
        *steps += 1;
        let mark = trail.len();
        if match_atom(st, da, ca, bind, trail) && subsumes(st, rest, c, bind, trail, steps) {
            return true;
        }
        undo(bind, trail, mark);
    }
    false
}

impl InstGen<'_> {
    /// The clause of an instance of block `si` whose atoms are `pats`, if
    /// the matrix of the block is one: its literals sorted, without
    /// repeats.
    pub(super) fn clause_of(&self, si: u32, pats: &[AtomId]) -> Option<Vec<(AtomId, bool)>> {
        let shape = &self.type_info[&self.schemas[si as usize].ty].shape;
        let mut occ = Vec::new();
        // the instances are of the negation of the body
        if !shape.clause(false, &mut occ) {
            return None;
        }
        let mut c: Vec<(AtomId, bool)> = occ.into_iter().map(|(o, s)| (pats[o as usize], s)).collect();
        c.sort_unstable();
        c.dedup();
        Some(c)
    }

    /// Is the clause `c` (sorted, without repeats) true in every model: does
    /// it have an atom and its negation, or, with native equality, an
    /// equation `s = s`?
    pub(super) fn tautology(&self, c: &[(AtomId, bool)]) -> bool {
        let reflexive = |&(a, s): &(AtomId, bool)| {
            s && self.eq.as_ref().and_then(|eq| eq.sides(self.r.st, a)).is_some_and(|[x, y]| x == y)
        };
        c.windows(2).any(|w| w[0].0 == w[1].0) || c.iter().any(reflexive)
    }
}
