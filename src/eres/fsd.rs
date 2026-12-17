//! Forward subsumption demodulation (`fsd`), as Vampire's: rewriting by
//! conditional equations. An active clause `l = r | C` rewrites a new
//! clause that contains `C s` for some values `s` of its variables: an
//! instance `l s` in another literal of the new clause becomes `r s`, when
//! `l s` is greater than `r s`. Rewriting by unit equations is the case of
//! an empty `C`, which the rewriter does.
//!
//! The rewritten clause follows from the new clause and `(l = r | C) s` in
//! logic with equality: it contains `C s`, and with `l s = r s` the two
//! clauses agree. So the active clause at the values `s` is a premise, as
//! the units of unit deletion are, and the lemma
//! `l s != r s | ~L[l s] | L[r s]` is found with the others of the
//! refutation. A literal of `C s` is never rewritten: the rewritten clause
//! must still contain `C s`.
//!
//! As in Vampire, the step is made only if `l s = r s` is smaller than
//! some literal of the new clause outside `C s`: the new clause is then
//! above `(l = r | C) s` and above the rewritten clause, from which it
//! follows, so replacing it loses nothing.
//!
//! The clauses that rewrite are the active clauses of two literals or more
//! with a positive equation, in a discrimination tree under their heaviest
//! other literal, once per such equation. The clauses rewritten are the
//! new ones, after forward subsumption and subsumption resolution, and the
//! given ones (`demodulate_given`). Nothing is done in a higher-order
//! problem.

use super::*;
use crate::order::term_gt;
use crate::rewrite::{Premise, head, replace, subterms};
use crate::subsume::undo;
use std::cmp::Reverse;

/// The most matches of a literal or of a side of an equation that the
/// search for a subsumption demodulation of one clause tries: a clause
/// may lie in another in many ways.
const FSD_STEPS: u32 = 2000;

/// The most subsumption demodulations of one new clause, one after the
/// other; each one makes the clause smaller in the order, so this is only
/// a safeguard.
pub(super) const FSD_CHAIN: u32 = 64;

/// A subterm of a clause that may be rewritten: its literal, and itself.
type Target = (usize, TermId);

/// A side of an equation to rewrite from, with the other side: is it the
/// greater one at all values?
type Rule = (TermId, TermId, bool);

/// What `each_match` offers a match to: the literals taken, the bindings
/// with their trail, and the matches left to try.
type Found<'a> = dyn FnMut(&mut Store, u64, &mut [Option<TermId>], &mut Vec<u32>, &mut u32) -> bool + 'a;

impl Eres {
    /// With `fsd`, clause `c` becomes active: with two literals or more,
    /// it is indexed once per positive equation `l = r` it has (but one
    /// between variables: only a side that is not a variable rewrites),
    /// under its heaviest other literal (the first of them), which every
    /// clause it may rewrite has an instance of.
    pub(super) fn index_demodulator(&mut self, st: &Store, c: u32) {
        let lits = self.clauses[c as usize].lits.clone();
        if lits.len() < 2 || self.beta.is_some() {
            return;
        }
        for (e, &(a, s)) in lits.iter().enumerate() {
            // not an equation, or one between variables
            if !s || self.sides(st, a).is_none_or(|x| x.iter().all(|&t| st.is_var(t).is_some())) {
                continue;
            }
            let others = lits.iter().enumerate().filter(|&(k, _)| k != e);
            let Some((_, &(b, t))) = others.max_by_key(|&(k, &(b, _))| (lit_weight(st, b), Reverse(k)))
            else {
                continue;
            };
            let slot = self.fsd_slots.len() as u32;
            self.fsd_slots.push((c, e as u32));
            let info = &st.atoms[b as usize];
            self.fsd_by.entry((info.pred, t)).or_insert_with(DTree::new).insert(st, &info.args, slot);
        }
    }

    /// With `fsd`, before clause `g` is given: if an active clause
    /// rewrites it (`subsumption_demodulated`), it is replaced by the
    /// rewritten clause, which waits as a new one. The input clauses never
    /// went through `derive`, and the active clauses may be newer than the
    /// clause.
    pub(super) fn demodulate_given(&mut self, st: &mut Store, g: u32) -> bool {
        let c = &self.clauses[g as usize];
        let (n, lits, deps) = (c.nvars, c.lits.to_vec(), c.deps.clone());
        let under = self.avatar.is_some().then_some(&deps[..]);
        let Some((new, m)) = self.subsumption_demodulated(st, &lits, under) else { return false };
        // over the same variables as the clause
        let mut pv: Vec<Premise> = match &self.clauses[g as usize].origin {
            Origin::Derived { prem } => prem.to_vec(),
            Origin::Input | Origin::Component => vec![(g, (0..n).map(|j| st.var(j)).collect())],
        };
        pv.push(m);
        self.stats.fsd += 1;
        self.kill(g);
        self.derive(st, new, pv, n);
        true
    }

    /// A subsumption demodulation of the clause `lits` (at most 64
    /// literals) by an indexed clause `l = r | C`: `lits` with one literal
    /// rewritten, and that clause at the values of its variables, a
    /// premise. The candidates are the clauses indexed under a literal
    /// more general than one of `lits`, the oldest first; each way to put
    /// `C` in `lits` is tried (`each_match`), and then each instance of
    /// `l` in the literals left (`rewritten`), within `FSD_STEPS`. With
    /// `avatar`, only clauses that may simplify a clause that depends on
    /// the parts `under` (`usable`).
    pub(super) fn subsumption_demodulated(
        &mut self,
        st: &mut Store,
        lits: &[Lit],
        under: Option<&[u32]>,
    ) -> Option<(Vec<Lit>, Premise)> {
        let n = lits.len();
        if self.fsd_by.is_empty() || !(2..=64).contains(&n) {
            return None;
        }
        let eq = self.eq_pred()?;
        let mut slots: Vec<u32> = Vec::new();
        for &(a, s) in lits {
            let info = &st.atoms[a as usize];
            if let Some(idx) = self.fsd_by.get_mut(&(info.pred, s)) {
                idx.generalizations(st, &info.args, &mut slots);
            }
        }
        if slots.is_empty() {
            return None;
        }
        // a clause may be there under several literals of `lits`
        slots.sort_unstable();
        slots.dedup();
        // the subterms that may be rewritten, by their symbol; not those
        // of an atom that stands for a formula
        let mut targets: FxHashMap<SymId, Vec<Target>> = FxHashMap::default();
        for (i, &(a, _)) in lits.iter().enumerate() {
            let info = &st.atoms[a as usize];
            if self.defs.contains_key(&info.pred) {
                continue;
            }
            let (mut terms, mut seen) = (Vec::new(), FxHashSet::default());
            info.args.iter().for_each(|&t| subterms(st, t, &mut terms, &mut seen));
            for t in terms {
                if let Some(f) = head(st, t) {
                    targets.entry(f).or_default().push((i, t));
                }
            }
        }
        let bot = self.bot;
        let mut budget = FSD_STEPS;
        for slot in slots {
            let (c, e) = self.fsd_slots[slot as usize];
            let x = &self.clauses[c as usize];
            if x.dead || x.lits.len() > n || !usable(x, under) {
                continue;
            }
            // the sides with an instance to look for, but one smaller
            // than the other side
            let info = &st.atoms[x.lits[e as usize].0 as usize];
            let mut rules: Vec<Rule> = Vec::new();
            for (l, r) in [(info.args[0], info.args[1]), (info.args[1], info.args[0])] {
                if head(st, l).is_some_and(|f| targets.contains_key(&f)) && !term_gt(st, r, l) {
                    rules.push((l, r, term_gt(st, l, r)));
                }
            }
            if rules.is_empty() {
                continue;
            }
            // per literal of `C`, the literals of `lits` it matches alone
            let (bind, trail, cands) = (&mut self.mbind, &mut self.mtrail, &mut self.mcands);
            bind.clear();
            bind.resize(x.nvars as usize, None);
            trail.clear();
            cands.clear();
            for (j, &(da, ds)) in x.lits.iter().enumerate() {
                if j == e as usize {
                    continue;
                }
                let mut m = 0u64;
                for (i, &(ca, cs)) in lits.iter().enumerate() {
                    if cs == ds && match_atom(st, da, ca, bind, trail) {
                        m |= 1 << i;
                    }
                    undo(bind, trail, 0);
                }
                cands.push((m, j as u8));
            }
            if cands.iter().any(|&(m, _)| m == 0) {
                continue;
            }
            cands.sort_unstable_by_key(|&(m, _)| m.count_ones());
            let mut step = None;
            let mut found = |st: &mut Store,
                             used: u64,
                             bind: &mut [Option<TermId>],
                             trail: &mut Vec<u32>,
                             budget: &mut u32| {
                step = rewritten(st, eq, lits, &targets, &rules, used, bind, trail, budget);
                step.is_some()
            };
            if each_match(st, &x.lits, lits, cands, 0, 0, bind, trail, &mut budget, &mut found)
                && let Some((i, a)) = step
            {
                let mut new = lits.to_vec();
                new[i].0 = a;
                return Some((new, (c, bind.iter().map(|b| b.unwrap_or(bot)).collect())));
            }
            if budget == 0 {
                break;
            }
        }
        None
    }
}

/// The search of `subsumes_lits`, from its `k`-th literal on, but every
/// way to put the literals `cands` of `d` in `c` is offered to `found`,
/// with the literals of `c` taken, until it accepts one (the bindings are
/// then left) or `budget` matches are tried.
#[allow(clippy::too_many_arguments)]
fn each_match(
    st: &mut Store,
    d: &[Lit],
    c: &[Lit],
    cands: &[(u64, u8)],
    k: usize,
    used: u64,
    bind: &mut [Option<TermId>],
    trail: &mut Vec<u32>,
    budget: &mut u32,
    found: &mut Found,
) -> bool {
    let Some(&(m, j)) = cands.get(k) else { return found(st, used, bind, trail, budget) };
    let da = d[j as usize].0;
    let mut free = m & !used;
    while free != 0 && *budget > 0 {
        let i = free.trailing_zeros() as usize;
        free &= free - 1;
        *budget -= 1;
        let mark = trail.len();
        if match_atom(st, da, c[i].0, bind, trail)
            && each_match(st, d, c, cands, k + 1, used | 1 << i, bind, trail, budget, found)
        {
            return true;
        }
        undo(bind, trail, mark);
    }
    false
}

/// With `C s` the literals `used` of `lits`: a literal of the others
/// rewritten by a rule `(l, r)`, with its index. `l` matches one of its
/// subterms (among `targets`) at values that extend `s` and bind every
/// variable of `r`; `l` is greater than `r` there; and the equation of the
/// two, there, is smaller than one of those other literals. The bindings
/// of the match are then left.
#[allow(clippy::too_many_arguments)]
fn rewritten(
    st: &mut Store,
    eq: SymId,
    lits: &[Lit],
    targets: &FxHashMap<SymId, Vec<Target>>,
    rules: &[Rule],
    used: u64,
    bind: &mut [Option<TermId>],
    trail: &mut Vec<u32>,
    budget: &mut u32,
) -> Option<(usize, AtomId)> {
    let left = |i: usize| used >> i & 1 == 0;
    for &(l, r, oriented) in rules {
        let Some(terms) = head(st, l).and_then(|f| targets.get(&f)) else { continue };
        let mut vars = Vec::new();
        vars_of(st, r, &mut vars);
        for &(i, t) in terms.iter().filter(|x| left(x.0)) {
            if *budget == 0 {
                return None;
            }
            *budget -= 1;
            let mark = trail.len();
            if match_term(st, l, t, bind, trail) && vars.iter().all(|&v| bind[v as usize].is_some()) {
                let to = st.subst_term(r, &|v| bind[v as usize], &mut FxHashMap::default());
                if oriented || term_gt(st, t, to) {
                    let step = (st.atom(eq, vec![t, to]), true);
                    if (0..lits.len()).any(|m| left(m) && lit_gt(st, Some(eq), lits[m], step)) {
                        let info = st.atoms[lits[i].0 as usize].clone();
                        let mut memo = FxHashMap::default();
                        let args = info.args.iter().map(|&x| replace(st, x, t, to, &mut memo)).collect();
                        return Some((i, st.atom(info.pred, args)));
                    }
                }
            }
            undo(bind, trail, mark);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    /// With the rule `g(X) -> a` and the clause `p(g(b)) | r(g(b))`: only a
    /// literal outside `C s` is rewritten, and the step is not made when
    /// its equation `g(b) = a` is not below a literal outside `C s`.
    #[test]
    fn only_literals_outside_the_condition_are_rewritten() {
        let mut st = Store::new();
        let eq = st.sym("=", 2, true);
        let (p, r, g) = (st.sym("p", 1, true), st.sym("r", 1, true), st.sym("g", 1, false));
        let [a, b] = ["a", "b"].map(|n| {
            let s = st.sym(n, 0, false);
            st.app(s, vec![])
        });
        let (x, gb) = (st.var(0), st.app(g, vec![b]));
        let gx = st.app(g, vec![x]);
        let rules = [(gx, a, true)];
        let lits = [(st.atom(p, vec![gb]), true), (st.atom(r, vec![gb]), true)];
        let targets: FxHashMap<SymId, Vec<Target>> = [(g, vec![(0, gb), (1, gb)])].into_iter().collect();
        let step = |st: &mut Store, lits: &[Lit], used: u64| {
            let (mut bind, mut trail) = (vec![None], Vec::new());
            rewritten(st, eq, lits, &targets, &rules, used, &mut bind, &mut trail, &mut 100)
        };
        let (pa, ra) = (st.atom(p, vec![a]), st.atom(r, vec![a]));
        assert_eq!(step(&mut st, &lits, 0b01), Some((1, ra)));
        assert_eq!(step(&mut st, &lits, 0b10), Some((0, pa)));
        assert_eq!(step(&mut st, &lits, 0b11), None);
        // `g(b) = a` itself is the only literal left: the clause is subsumed
        let lits = [(st.atom(p, vec![gb]), true), (st.atom(eq, vec![gb, a]), true)];
        assert_eq!(step(&mut st, &lits, 0b01), None);
    }
}
