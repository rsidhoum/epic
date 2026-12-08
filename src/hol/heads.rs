//! The translation of applications, in the store.

use super::sorts::Sorts;
use crate::store::{AtomId, Store, SymId, TermId, TermNode};
use rustc_hash::FxHashSet;

/// What a term applies, and to how many arguments.
pub type Applied = (SymId, u32);

pub struct Heads {
    /// The predicate that makes a formula of a term.
    pub holds: SymId,
    /// The functions that apply one to an argument.
    aps: FxHashSet<SymId>,
}

impl Heads {
    pub fn new(st: &mut Store, sorts: &Sorts) -> Self {
        Heads {
            holds: st.sym(&sorts.holds, 1, true),
            aps: sorts.aps.iter().map(|f| st.sym(f, 2, false)).collect(),
        }
    }

    /// What is applied in the term; `None` for a variable.
    pub fn term(&self, st: &Store, mut t: TermId) -> Option<Applied> {
        let mut n = 0;
        loop {
            match &st.terms[t as usize].node {
                TermNode::Var(_) => return None,
                TermNode::App(f, args) if self.aps.contains(f) => {
                    n += 1;
                    t = args[0];
                }
                TermNode::App(f, _) => return Some((*f, n)),
            }
        }
    }

    /// What is applied in the atom, if it is a term as a formula.
    pub fn atom(&self, st: &Store, a: AtomId) -> Option<Applied> {
        let info = &st.atoms[a as usize];
        if info.pred == self.holds { self.term(st, info.args[0]) } else { None }
    }

    /// Is the atom a variable applied to arguments?
    pub fn flexible(&self, st: &Store, a: AtomId) -> bool {
        let info = &st.atoms[a as usize];
        info.pred == self.holds && self.term(st, info.args[0]).is_none()
    }

    /// If the term is a variable applied to arguments, the functions that
    /// apply it, the innermost first.
    pub fn variable_applied(&self, st: &Store, mut t: TermId) -> Option<Vec<SymId>> {
        let mut aps = Vec::new();
        loop {
            match &st.terms[t as usize].node {
                TermNode::App(f, args) if self.aps.contains(f) => {
                    aps.push(*f);
                    t = args[0];
                }
                TermNode::Var(_) if !aps.is_empty() => {
                    aps.reverse();
                    return Some(aps);
                }
                _ => return None,
            }
        }
    }

    /// The arguments of the symbol that the atom applies, and then those it
    /// is applied to.
    pub fn arguments(&self, st: &Store, a: AtomId) -> Vec<TermId> {
        let mut applied = Vec::new();
        let mut t = st.atoms[a as usize].args[0];
        while let TermNode::App(f, args) = &st.terms[t as usize].node {
            if !self.aps.contains(f) {
                let mut all = args.to_vec();
                all.extend(applied.iter().rev());
                return all;
            }
            applied.push(args[1]);
            t = args[0];
        }
        applied.reverse();
        applied
    }
}
