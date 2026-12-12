//! Predicate elimination (`pe`) before the search, as Vampire does it
//! (Khasidashvili and Korovin, "Predicate Elimination for Preprocessing in
//! First-Order Theorem Proving", SAT 2016): the clauses with a predicate
//! `P` are replaced by their resolvents on `P`, when these are no more
//! than they (`peN`: at most N more).
//!
//! `P` must occur at most once in each clause, so that no resolvent has
//! `P`, and not in a clause that stays (εpic's own axioms, the definitions
//! of a higher-order problem). Equality is never eliminated, and nothing is
//! with native equality: two atoms that do not unify may still resolve
//! modulo equality, which Vampire handles by flattening. The clauses
//! replaced are left out, which needs no justification; nor does it lose
//! the refutation (epsilon terms read as other terms): a model of the
//! clauses left gives `P` a meaning that makes the clauses replaced true,
//! as the paper builds it.
//!
//! The resolvents are derived clauses, their premises at the values of
//! their variables, but those premises are always input clauses: a
//! resolvent whose premise is an earlier resolvent takes the premises of
//! that one instead, at their values under its own (`flatten`). Each
//! resolvent follows from those instances as it follows from its two
//! parents, which follow from them. So the resolvents replaced in turn are
//! never made (their own epsilon terms, their justification): eliminating
//! predicate after predicate replaces the same clauses many times, and
//! making each version cost more than the search it saved. The resolvents
//! left join the input clauses, given first.
//!
//! The predicates are taken by the number of clauses their elimination
//! would leave, estimated with every pair resolving, fewest first, as
//! Vampire takes them; one whose resolvents are too many waits until its
//! clauses change. Those of the goal too, as in Vampire and iProver: the
//! resolvents of a goal clause descend from the goal. With `nmN`, the
//! atoms `$defN` that name subformulas stay: eliminating them would undo
//! the naming.

use super::*;
use crate::prune::equality;
use crate::rewrite::Premise;

/// The most pairs of clauses that predicate elimination tries to resolve,
/// in all.
const PE_PAIRS: usize = 100_000;

/// The most premises (input clauses at values) of a resolvent: a predicate
/// whose elimination would need more waits.
const PE_PREMISES: usize = 256;

/// A resolvent: its literals, its premises at the values of its variables,
/// the number of its variables (those of the literals).
type Resolvent = (Vec<Lit>, Vec<Premise>, u32);

/// The clauses of a predicate, for its elimination.
#[derive(Default)]
struct Occurs {
    /// The clauses with it once, positive and negative. Those left out
    /// stay in the lists, and are skipped.
    pos: Vec<u32>,
    neg: Vec<u32>,
    /// How many of them are left.
    npos: usize,
    nneg: usize,
    /// The clauses left with it more than once, or that stay: while there
    /// is one, it is not eliminated.
    blockers: usize,
    /// Tried, and not eliminated, since its clauses last changed.
    tried: bool,
}

impl Eres {
    /// Predicate elimination (`pe`), before the first pick: the clauses so
    /// far are the input clauses, some of them left out already (dead);
    /// `fixed[c]`: clause `c` stays (an axiom of εpic's own), as the
    /// definitions do.
    pub(super) fn eliminate_predicates(&mut self, st: &mut Store, fixed: &[bool]) {
        let Some(more) = self.opts.pe else { return };
        if self.eq.is_some() || self.beta.is_some() || self.abstraction.is_some() || self.refuted.is_some() {
            return;
        }
        let t0 = Instant::now();
        let mut occ: FxHashMap<SymId, Occurs> = FxHashMap::default();
        for c in 0..self.clauses.len() {
            if !self.clauses[c].dead {
                let stays = fixed[c] || self.clauses[c].definition;
                self.occurs(st, &mut occ, c as u32, stays, true);
            }
        }
        let named: FxHashSet<SymId> = if self.opts.naming.is_some() {
            self.defs.keys().copied().collect()
        } else {
            FxHashSet::default()
        };
        let mut budget = PE_PAIRS;
        self.preprocessing = true;
        while self.refuted.is_none() {
            let estimate = |o: &Occurs| (o.npos * o.nneg) as i64 - (o.npos + o.nneg) as i64;
            let next = occ
                .iter()
                .filter(|&(&p, o)| {
                    o.blockers == 0
                        && !o.tried
                        && o.npos + o.nneg > 0
                        && !equality(st, p)
                        && !named.contains(&p)
                })
                .min_by_key(|&(&p, o)| (estimate(o), p))
                .map(|(&p, _)| p);
            let Some(p) = next else { break };
            let o = occ.get_mut(&p).expect("a candidate");
            o.tried = true;
            let clauses = &self.clauses;
            let left = |cs: &[u32]| -> Vec<u32> {
                cs.iter().copied().filter(|&c| !clauses[c as usize].dead).collect()
            };
            let (pos, neg) = (left(&o.pos), left(&o.neg));
            let pairs = pos.len() * neg.len();
            if pairs > budget {
                continue;
            }
            budget -= pairs;
            let bound = pos.len() + neg.len() + more as usize;
            let Some(resolvents) = self.resolvents_on(st, p, &pos, &neg, bound) else { continue };
            for &c in pos.iter().chain(&neg) {
                self.clauses[c as usize].dead = true;
                self.clauses[c as usize].active = true; // not to be picked
                self.occurs(st, &mut occ, c, false, false);
            }
            self.stats.elim_preds += 1;
            self.stats.elim_clauses += pos.len() + neg.len();
            for (lits, pv, n) in resolvents {
                let first = self.clauses.len();
                self.derive(st, lits, pv, n);
                for c in first as u32..self.clauses.len() as u32 {
                    self.occurs(st, &mut occ, c, false, true);
                    self.stats.elim_resolvents += 1;
                }
            }
        }
        self.preprocessing = false;
        let clauses = &self.clauses;
        self.inputs_left.retain(|&c| !clauses[c as usize].dead);
        self.stats.us_prune += t0.elapsed().as_micros() as u64;
    }

    /// Count clause `c` in (with `add`) or out of the clauses of each of
    /// its predicates; `stays`: it is never left out.
    fn occurs(&self, st: &Store, occ: &mut FxHashMap<SymId, Occurs>, c: u32, stays: bool, add: bool) {
        // each predicate with its positive and negative literals
        let mut count: Vec<(SymId, usize, usize)> = Vec::new();
        for &(a, s) in self.clauses[c as usize].lits.iter() {
            let p = st.atoms[a as usize].pred;
            let k = count.iter().position(|x| x.0 == p).unwrap_or_else(|| {
                count.push((p, 0, 0));
                count.len() - 1
            });
            if s {
                count[k].1 += 1;
            } else {
                count[k].2 += 1;
            }
        }
        for (p, np, nn) in count {
            let o = occ.entry(p).or_default();
            o.tried = false;
            let n = match (stays || np + nn > 1, np == 1) {
                (true, _) => &mut o.blockers,
                (false, true) => &mut o.npos,
                (false, false) => &mut o.nneg,
            };
            if add {
                *n += 1;
            } else {
                *n -= 1;
            }
            if add && !stays && np + nn == 1 {
                if np == 1 { &mut o.pos } else { &mut o.neg }.push(c);
            }
        }
    }

    /// The resolvents on predicate `p` of the clauses `pos` (with `p` once,
    /// positive) with the clauses `neg` (once, negative), but the
    /// tautologies; `None` if they are more than `bound`, or one is too
    /// heavy to keep or has too many premises.
    fn resolvents_on(
        &mut self,
        st: &mut Store,
        p: SymId,
        pos: &[u32],
        neg: &[u32],
        bound: usize,
    ) -> Option<Vec<Resolvent>> {
        // the literal with `p` of each clause
        let at = |cs: &[u32]| -> Vec<usize> {
            let lit = |c: u32| {
                self.clauses[c as usize].lits.iter().position(|&(a, _)| st.atoms[a as usize].pred == p)
            };
            cs.iter().map(|&c| lit(c).expect("a clause with p")).collect()
        };
        let (is, js) = (at(pos), at(neg));
        let mut out = Vec::new();
        for (&a, &i) in pos.iter().zip(&is) {
            for (&b, &j) in neg.iter().zip(&js) {
                let Some(r) = self.resolvent(st, a, i, b, j) else { continue };
                let heavy = clause_weight(st, &r.0) > self.opts.max_weight || tree_size(st, &r.0) > MAX_SIZE;
                if heavy || r.1.len() > PE_PREMISES {
                    return None;
                }
                out.push(r);
                if out.len() > bound {
                    return None;
                }
            }
        }
        Some(out)
    }

    /// The resolvent of clauses `a` and `b` on their literals `i` and `j`,
    /// as `resolve` and `add` make it, its premises flattened: `None` if
    /// the atoms do not unify, or it is a tautology.
    fn resolvent(&mut self, st: &mut Store, a: u32, i: usize, b: u32, j: usize) -> Option<Resolvent> {
        let (la, lb) = (self.clauses[a as usize].lits.clone(), self.clauses[b as usize].lits.clone());
        self.u.reset(self.clauses[a as usize].nvars as usize, self.clauses[b as usize].nvars as usize);
        if !unify_atoms(st, &mut self.u, la[i].0, 0, lb[j].0, 1) {
            return None;
        }
        let (mut names, mut memo) = (FxHashMap::default(), FxHashMap::default());
        let mut lits = Vec::new();
        for (bank, ls, skip) in [(0u8, &la, i), (1, &lb, j)] {
            for (k, &(x, s)) in ls.iter().enumerate() {
                if k != skip {
                    lits.push((resolve_atom(st, &self.u, x, bank, &mut names, &mut memo), s));
                }
            }
        }
        if tidy(&mut lits) {
            return None;
        }
        let n = names.len() as u32;
        // over the names of its variables, and further ones for `bot`
        let mut pv = Vec::new();
        for (bank, c) in [(0u8, a), (1, b)] {
            let mut vals = Vec::new();
            for v in 0..self.clauses[c as usize].nvars {
                let v = st.var(v);
                vals.push(self.u.resolve_memo(st, v, bank, &mut names, &mut memo));
            }
            pv.push((c, vals.into_boxed_slice()));
        }
        Some((lits, self.flatten(st, pv), n))
    }

    /// The premises `pv` with each derived clause among them (an earlier
    /// resolvent) replaced by its own premises, input clauses, at their
    /// values under its values (`bot` for its further variables); each
    /// premise once.
    fn flatten(&self, st: &mut Store, pv: Vec<Premise>) -> Vec<Premise> {
        let mut out: Vec<Premise> = Vec::new();
        let bot = self.bot;
        for (c, vals) in pv {
            let Origin::Derived { prem } = &self.clauses[c as usize].origin else {
                if !out.contains(&(c, vals.clone())) {
                    out.push((c, vals));
                }
                continue;
            };
            let env = |v: u32| Some(vals.get(v as usize).copied().unwrap_or(bot));
            let mut memo = FxHashMap::default();
            for (d, dv) in prem.iter() {
                let x: Box<[TermId]> = dv.iter().map(|&t| st.subst_term(t, &env, &mut memo)).collect();
                if !out.contains(&(*d, x.clone())) {
                    out.push((*d, x));
                }
            }
        }
        out
    }
}
