//! Definitions in `eres`, in higher-order problems.
//!
//! The translation defines lambda terms, `holds(ap(lamK(y),x)) <=> B`, and
//! the connectives inside terms, `holds(and(x,y)) <=> holds(x) & holds(y)`
//! (`crate::hol`). A clause with a literal so defined is replaced by the
//! clauses with its meaning, as in a beta reduction; the equations
//! `ap(lamK(y),x) = t` rewrite from left to right. What is left to infer
//! from a definition, by resolution on the literal it defines and by
//! superposition from the term it defines, is that a variable applied to
//! arguments may be that lambda term: a primitive substitution.

use super::*;
use crate::hol::{Applied, Head, Heads, Sorts};
use crate::rewrite::Premise;

/// The steps that definitions may rewrite a term.
pub(super) const FUEL: usize = 1000;

/// The literals of a clause that may be unfolded.
const MAX_UNFOLD: usize = 64;

/// The defining clauses, with the literal they define.
type Clauses = Vec<(u32, u32)>;

pub(super) struct Beta {
    pub heads: Heads,
    /// The active literals that are a variable applied to arguments.
    pub variables: Vec<(u32, u32)>,
    /// The clauses that define an application, by the sign of the literal
    /// they define.
    defined: FxHashMap<Applied, [Clauses; 2]>,
}

impl Beta {
    pub fn new(st: &mut Store, sorts: &Sorts) -> Self {
        Beta { heads: Heads::new(st, sorts), variables: Vec::new(), defined: FxHashMap::default() }
    }

    /// The clauses to unfold a literal with.
    fn clauses(&self, st: &Store, (a, s): Lit) -> Option<&Clauses> {
        self.defined.get(&self.heads.atom(st, a)?).map(|d| &d[!s as usize])
    }
}

impl Eres {
    /// Is the literal a variable applied to arguments?
    pub(super) fn flexible(&self, st: &Store, a: AtomId) -> bool {
        self.beta.as_ref().is_some_and(|b| b.heads.flexible(st, a))
    }

    /// Queue the primitive substitutions by the defining clause `g`, which
    /// is given.
    pub(super) fn given_definition(&mut self, st: &Store, g: u32) {
        let x = &self.clauses[g as usize];
        let Some(&sel) = x.sel.first() else { return };
        let Some(b) = self.beta.as_ref() else { return };
        let sign = x.lits[sel as usize].1;
        for &(c, i) in &b.variables {
            let y = &self.clauses[c as usize];
            if !y.dead && y.lits[i as usize].1 != sign {
                self.tasks.push_back(Task::Resolve(g, sel, c, i));
            }
        }
        let a = self.clauses[g as usize].lits[sel as usize].0;
        self.index_lit(st, g, sel, a, sign);
    }

    /// Does clause `c` define a literal or a term?
    pub(super) fn definition(&self, c: u32) -> bool {
        self.clauses[c as usize].definition
    }

    /// Clause `c` is of the definition of `head`.
    pub(super) fn define(&mut self, st: &mut Store, c: u32, head: &Head) {
        let f = st.sym(&head.symbol, head.arity as u32, false);
        let eq = self.eq_pred();
        let Some(b) = &mut self.beta else { return };
        let lits = self.clauses[c as usize].lits.clone();
        let key = (f, head.applied);
        for (i, &(a, s)) in lits.iter().enumerate() {
            let info = &st.atoms[a as usize];
            if b.heads.atom(st, a) == Some(key) {
                b.defined.entry(key).or_default()[s as usize].push((c, i as u32));
                self.clauses[c as usize].sel = Box::new([i as u32]);
            } else if !(Some(info.pred) == eq
                && s
                && lits.len() == 1
                && b.heads.term(st, info.args[0]) == Some(key))
            {
                continue;
            }
            self.clauses[c as usize].definition = true;
            return;
        }
    }

    /// Can the literal be unfolded?
    fn unfolds(&self, st: &Store, l: Lit) -> bool {
        self.beta.as_ref().is_some_and(|b| b.clauses(st, l).is_some())
    }

    /// The clause with its defined literals unfolded, as clauses with their
    /// premises; `None` if it has none.
    pub(super) fn unfold(
        &mut self,
        st: &mut Store,
        lits: &[Lit],
        pv: &[Premise],
    ) -> Option<Vec<(Vec<Lit>, Vec<Premise>)>> {
        if !lits.iter().any(|&l| self.unfolds(st, l)) {
            return None;
        }
        let mut next = 0;
        let mut seen: Vec<u32> = Vec::new();
        for &(a, _) in lits {
            st.atoms[a as usize].args.iter().for_each(|&t| vars_of(st, t, &mut seen));
        }
        pv.iter().flat_map(|p| p.1.iter()).for_each(|&t| vars_of(st, t, &mut seen));
        for v in seen {
            next = next.max(v + 1);
        }
        let mut out = Vec::new();
        let mut todo = vec![(lits.to_vec(), pv.to_vec())];
        let mut steps = 0;
        while let Some((lits, pv)) = todo.pop() {
            let b = self.beta.as_ref()?;
            let found = lits.iter().enumerate().find_map(|(i, &l)| Some((i, b.clauses(st, l)?.clone())));
            let Some((i, clauses)) = found else {
                out.push((lits, pv));
                continue;
            };
            steps += 1;
            if steps > MAX_UNFOLD {
                return None;
            }
            for (d, j) in clauses {
                let x = &self.clauses[d as usize];
                let mut bind = vec![None; x.nvars as usize];
                if !match_atom(st, x.lits[j as usize].0, lits[i].0, &mut bind, &mut Vec::new()) {
                    return None; // not a literal as the definition has it
                }
                let vals: Box<[TermId]> = bind
                    .into_iter()
                    .map(|t| {
                        t.unwrap_or_else(|| {
                            next += 1;
                            st.var(next - 1)
                        })
                    })
                    .collect();
                let mut new: Vec<Lit> = lits.clone();
                new.remove(i);
                let mut memo = FxHashMap::default();
                for (k, &(a, s)) in self.clauses[d as usize].lits.iter().enumerate() {
                    if k != j as usize {
                        new.push((st.subst_atom(a, &|v| Some(vals[v as usize]), &mut memo), s));
                    }
                }
                if tidy(&mut new) {
                    continue;
                }
                let mut pv = pv.clone();
                pv.push((d, vals));
                todo.push((new, pv));
            }
        }
        self.stats.unfolded += 1;
        Some(out)
    }
}
