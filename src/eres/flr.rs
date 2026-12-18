//! Forward literal rewriting (`flr`), as Vampire's ForwardLiteralRewriting:
//! two active clauses `L | M` and `~L | ~M` (up to the names of their
//! variables) say that `L` holds exactly when `~M` does, and a literal of a
//! new clause that is an instance `~L s` is rewritten to `M s` when that is
//! smaller in the order; an instance `L s`, to `~M s`. A clause `L | M`
//! that is such a variant of itself, as `~p(X, Y) | p(Y, X)`, is an
//! equivalence alone.
//!
//! The rewritten clause follows from the new clause and `L | M` (or
//! `~L | ~M`) at the values of the match by one resolution step on the
//! literal, so that clause is a premise, as the units of unit deletion are.
//! The other clause of the pair only makes the old clause follow from the
//! new one, so that replacing it loses nothing. `M` must have no variable
//! that `L` has not, so that `M s` is fixed by the match.
//!
//! The rules are the literals `L` of the active clauses of two literals
//! with a partner, in a discrimination tree by predicate and sign; they
//! rewrite the derived clauses, before unit deletion, and the clauses
//! given (`rewrite_given`).
//!
//! As in Vampire, this is not complete: the clause rewritten need not
//! follow from clauses smaller than it, and a search may then saturate
//! (give up) or wander where it found a proof (pelletier p39, p40, where
//! the rules of `f(Z, eps(X))` and `~f(Z, X)` peel epsilon terms off one
//! by one). Equations are never rules: with `axioms`, the symmetry axiom
//! would turn equations around, which threw the search of
//! `prep-equality.p` off (24 clauses given, 6649 with `flr`). Nothing is
//! done in a higher-order problem, where every atom is `holds(..)`.

use super::*;
use crate::prune::equality;
use crate::rewrite::Premise;

/// The most rewrite steps on one new clause; each one makes a literal
/// smaller in the order, so this is only a safeguard.
const FLR_STEPS: usize = 64;

impl Eres {
    /// With `flr`, clause `g` of two literals becomes active: if it has a
    /// partner among the active clauses, a variant with both literals
    /// complemented, or is its own, both become rewrite rules.
    pub(super) fn literal_rules(&mut self, st: &mut Store, g: u32) {
        let lits = self.clauses[g as usize].lits.clone();
        let key = variant_key(st, &lits, false);
        let anti = variant_key(st, &lits, true);
        if key == anti {
            self.add_literal_rules(st, g);
        } else {
            let clauses = &self.clauses;
            let partner = self
                .flr_keys
                .get(&anti)
                .and_then(|ds| ds.iter().copied().find(|&d| !clauses[d as usize].dead));
            if let Some(d) = partner {
                self.add_literal_rules(st, g);
                self.add_literal_rules(st, d);
            }
        }
        self.flr_keys.entry(key).or_default().push(g);
    }

    /// Index the literals of clause `p` (two literals) as left sides of
    /// rewrite rules, each whose other literal has no variable of its own
    /// and is not greater than its complement: such a rule never applies.
    fn add_literal_rules(&mut self, st: &Store, p: u32) {
        if !self.flr_ruled.insert(p) {
            return;
        }
        let lits = self.clauses[p as usize].lits.clone();
        let eq = self.eq_pred();
        if lits.iter().any(|&(a, _)| equality(st, st.atoms[a as usize].pred)) {
            return;
        }
        for i in 0..2 {
            let ((a, s), rhs) = (lits[i], lits[1 - i]);
            let (mut lv, mut rv) = (Vec::new(), Vec::new());
            st.atoms[a as usize].args.iter().for_each(|&t| vars_of(st, t, &mut lv));
            st.atoms[rhs.0 as usize].args.iter().for_each(|&t| vars_of(st, t, &mut rv));
            if !rv.iter().all(|v| lv.contains(v)) || lit_gt(st, eq, rhs, (a, !s)) {
                continue;
            }
            let r = self.flr_rules.len() as u32;
            self.flr_rules.push((p, i as u8));
            let tree = self
                .flr_index
                .entry((st.atoms[a as usize].pred, s))
                .or_insert_with(|| DTree::with_large(crate::under::index_large(st)));
            tree.insert(st, &st.atoms[a as usize].args, r);
        }
    }

    /// With `flr`, before clause `g` is given: if a rule rewrites one of
    /// its literals, it is replaced by the rewritten clause, which waits as
    /// a new one. The input clauses never went through `derive`, and the
    /// rules may be newer than the clause: left as they are, a goal
    /// `~e(a, b)` never meets the clause `e(a, b) | t` that the rule of
    /// `~e(X, Y) | e(Y, X)` turned into `e(b, a) | t`.
    pub(super) fn rewrite_given(&mut self, st: &mut Store, g: u32) -> bool {
        let lits = self.clauses[g as usize].lits.to_vec();
        if self.flr_index.is_empty() || self.rewritten_literal(st, &lits).is_none() {
            return false;
        }
        let n = self.clauses[g as usize].nvars;
        // over the same variables as the clause
        let pv: Vec<Premise> = match &self.clauses[g as usize].origin {
            Origin::Derived { prem } => prem.to_vec(),
            Origin::Input | Origin::Component => vec![(g, (0..n).map(|j| st.var(j)).collect())],
        };
        self.kill(g);
        self.derive(st, lits, pv, n);
        true
    }

    /// Rewrite the literals of a new clause `lits` by the rules, as long
    /// as one applies (at most `FLR_STEPS` times); each rule used is a
    /// premise, in `pv`. Did one apply?
    pub(super) fn rewrite_literals(
        &mut self,
        st: &mut Store,
        lits: &mut [Lit],
        pv: &mut Vec<Premise>,
    ) -> bool {
        let mut changed = false;
        for _ in 0..FLR_STEPS {
            let Some((k, l, m)) = self.rewritten_literal(st, lits) else { break };
            lits[k] = l;
            pv.push(m);
            changed = true;
            self.stats.flr += 1;
        }
        changed
    }

    /// A literal of `lits` that a rule rewrites: its index, what it
    /// becomes, and the rule's clause at the values of the match.
    fn rewritten_literal(&mut self, st: &mut Store, lits: &[Lit]) -> Option<(usize, Lit, Premise)> {
        let eq = self.eq_pred();
        for (k, &(b, t)) in lits.iter().enumerate() {
            let Some(tree) = self.flr_index.get_mut(&(st.atoms[b as usize].pred, !t)) else { continue };
            self.cand.clear();
            tree.generalizations(st, &st.atoms[b as usize].args, &mut self.cand);
            self.cand.sort_unstable();
            for r in std::mem::take(&mut self.cand) {
                let (p, i) = self.flr_rules[r as usize];
                let x = &self.clauses[p as usize];
                if x.dead {
                    continue;
                }
                let (lhs, (m, ms)) = (x.lits[i as usize].0, x.lits[1 - i as usize]);
                self.mbind.clear();
                self.mbind.resize(x.nvars as usize, None);
                self.mtrail.clear();
                if !match_atom(st, lhs, b, &mut self.mbind, &mut self.mtrail) {
                    continue;
                }
                let bind = &self.mbind;
                let env = |v: u32| bind.get(v as usize).copied().flatten();
                let new = (st.subst_atom(m, &env, &mut FxHashMap::default()), ms);
                if !lit_gt(st, eq, (b, t), new) {
                    continue;
                }
                let bot = self.bot;
                return Some((k, new, (p, self.mbind.iter().map(|v| v.unwrap_or(bot)).collect())));
            }
        }
        None
    }
}

/// The literals of a clause of two literals with their variables named in
/// order of occurrence, in the order that gives the least key, so that
/// variants have the same key; with `flip`, every sign complemented.
fn variant_key(st: &mut Store, lits: &[Lit], flip: bool) -> [Lit; 2] {
    let mut best: Option<[Lit; 2]> = None;
    for order in [[0, 1], [1, 0]] {
        let mut vars = Vec::new();
        for &k in &order {
            for &t in st.atoms[lits[k].0 as usize].args.clone().iter() {
                vars_of(st, t, &mut vars);
            }
        }
        let map: FxHashMap<u32, TermId> =
            vars.iter().enumerate().map(|(j, &v)| (v, st.var(j as u32))).collect();
        let env = |v: u32| map.get(&v).copied();
        let mut memo = FxHashMap::default();
        let key = order.map(|k| (st.subst_atom(lits[k].0, &env, &mut memo), lits[k].1 ^ flip));
        if best.is_none_or(|b| key < b) {
            best = Some(key);
        }
    }
    best.expect("two orders")
}
