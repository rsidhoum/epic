//! Native equality in `eres`: superposition and rewriting instead of the
//! equality axioms.
//!
//! - Superposition, from a maximal positive equation into the subterms of
//!   the literals that inferences use (every occurrence of the subterm in
//!   the clause is replaced at once); equality resolution; equality
//!   factoring.
//! - Rewriting by the active unit equations, of new clauses, of given ones,
//!   and of active ones when a new equation applies to them.
//! - `x != t | C` becomes `C` at `x := t`; `t != t` goes; a clause with
//!   `t = t` is dropped.
//!
//! A clause still records only its premises at the values of their
//! variables: at its epsilon terms it follows from them in logic with
//! equality, and the lemmas that make it follow propositionally are found
//! once there is a refutation (`crate::euf`).

use super::*;
use crate::euf;
use crate::order::term_gt;
use crate::store::TermNode;
use crate::subsume::match_term;

type Premise = (u32, Box<[TermId]>);

/// An active unit equation as a rewrite rule.
struct Rule {
    clause: u32,
    /// The side it rewrites.
    side: usize,
    /// Is that side the larger one, at all instances?
    oriented: bool,
}

pub(super) struct Equality {
    pub pred: SymId,
    /// The subterms to rewrite by superposition, by symbol and then their
    /// arguments: slots (clause, literal, subterm).
    into: FxHashMap<SymId, Index>,
    into_slots: Vec<(u32, u32, TermId)>,
    /// The sides of equations to rewrite with: slots (clause, literal,
    /// side); those that are variables apart.
    from: FxHashMap<SymId, Index>,
    from_slots: Vec<(u32, u32, u32)>,
    from_vars: Vec<(u32, u32, u32)>,
    rules: Vec<Rule>,
    rule_index: FxHashMap<SymId, PDTree>,
    /// Per term, the number of rules for which it is known to be
    /// irreducible, plus one.
    irreducible: Vec<u32>,
}

impl Equality {
    pub fn new(pred: SymId) -> Self {
        Equality {
            pred,
            into: FxHashMap::default(),
            into_slots: Vec::new(),
            from: FxHashMap::default(),
            from_slots: Vec::new(),
            from_vars: Vec::new(),
            rules: Vec::new(),
            rule_index: FxHashMap::default(),
            irreducible: Vec::new(),
        }
    }
}

pub(super) enum Simplified {
    /// Nothing, or only the order of the sides of equations.
    Same,
    Changed,
    Tautology,
}

fn head(st: &Store, t: TermId) -> Option<SymId> {
    match &st.terms[t as usize].node {
        TermNode::Var(_) => None,
        TermNode::App(f, _) => Some(*f),
    }
}

/// The subterms of `t` that are not variables, into `out`.
fn subterms(st: &Store, t: TermId, out: &mut Vec<TermId>, seen: &mut FxHashSet<TermId>) {
    if st.is_var(t).is_some() || !seen.insert(t) {
        return;
    }
    out.push(t);
    for &a in st.args(t) {
        subterms(st, a, out, seen);
    }
}

/// `t` with `from` replaced by `to` everywhere.
fn replace(
    st: &mut Store,
    t: TermId,
    from: TermId,
    to: TermId,
    memo: &mut FxHashMap<TermId, TermId>,
) -> TermId {
    if t == from {
        return to;
    }
    if st.terms[t as usize].size <= st.terms[from as usize].size {
        return t;
    }
    if let Some(&r) = memo.get(&t) {
        return r;
    }
    let TermNode::App(f, args) = st.terms[t as usize].node.clone() else { return t };
    let new: Vec<TermId> = args.iter().map(|&a| replace(st, a, from, to, memo)).collect();
    let r = if new[..] == args[..] { t } else { st.app(f, new) };
    memo.insert(t, r);
    r
}

/// Remove duplicate literals; is the clause a tautology?
pub(super) fn tidy(lits: &mut Vec<Lit>) -> bool {
    let mut i = 0;
    while i < lits.len() {
        if lits[..i].contains(&lits[i]) {
            lits.remove(i);
            continue;
        }
        if lits[..i].contains(&(lits[i].0, !lits[i].1)) {
            return true;
        }
        i += 1;
    }
    false
}

impl Eres {
    pub(super) fn eq_pred(&self) -> Option<SymId> {
        self.eq.as_ref().map(|e| e.pred)
    }

    /// The sides of the atom, if it is an equation (with native equality).
    pub(super) fn sides(&self, st: &Store, a: AtomId) -> Option<[TermId; 2]> {
        let info = &st.atoms[a as usize];
        (Some(info.pred) == self.eq_pred()).then(|| [info.args[0], info.args[1]])
    }

    // ---- rewriting

    /// The rule that rewrites `t` at its root: the result, and the equation
    /// at the values of its variables.
    fn rewrite(&mut self, st: &mut Store, t: TermId) -> Option<(TermId, Premise)> {
        let f = head(st, t)?;
        let eq = self.eq.as_mut()?;
        let tree = eq.rule_index.get_mut(&f)?;
        let rules = &eq.rules;
        let mut found = Vec::new();
        let args: Vec<TermId> = st.args(t).to_vec();
        tree.any_generalization(st, &args, &mut |k| {
            if rules[k as usize].oriented {
                found.clear();
            }
            found.push(k);
            rules[k as usize].oriented
        });
        for k in found {
            let Rule { clause, side, oriented } = self.eq.as_ref()?.rules[k as usize];
            let c = &self.clauses[clause as usize];
            let args = &st.atoms[c.lits[0].0 as usize].args;
            let (l, r) = (args[side], args[1 - side]);
            self.mbind.clear();
            self.mbind.resize(c.nvars as usize, None);
            self.mtrail.clear();
            if !match_term(st, l, t, &mut self.mbind, &mut self.mtrail) {
                continue;
            }
            let bind = &self.mbind;
            let to = st.subst_term(r, &|v| bind[v as usize], &mut FxHashMap::default());
            if oriented || term_gt(st, t, to) {
                let bot = self.bot;
                let vals = self.mbind.iter().map(|b| b.unwrap_or(bot)).collect();
                return Some((to, (clause, vals)));
            }
        }
        None
    }

    /// The normal form of `t`, with the equations used in `used`.
    fn normal(
        &mut self,
        st: &mut Store,
        t: TermId,
        memo: &mut FxHashMap<TermId, TermId>,
        used: &mut Vec<Premise>,
    ) -> TermId {
        if st.is_var(t).is_some() {
            return t;
        }
        let Some(eq) = &self.eq else { return t };
        let mark = eq.rules.len() as u32 + 1;
        if mark == 1 || eq.irreducible.get(t as usize) == Some(&mark) {
            return t;
        }
        if let Some(&r) = memo.get(&t) {
            return r;
        }
        let TermNode::App(f, args) = st.terms[t as usize].node.clone() else { return t };
        let new: Vec<TermId> = args.iter().map(|&a| self.normal(st, a, memo, used)).collect();
        let s = if new[..] == args[..] { t } else { st.app(f, new) };
        let r = match self.rewrite(st, s) {
            Some((to, premise)) => {
                self.stats.rewritten += 1;
                if !used.contains(&premise) {
                    used.push(premise);
                }
                self.normal(st, to, memo, used)
            }
            None => s,
        };
        if r == t
            && let Some(eq) = &mut self.eq
        {
            if eq.irreducible.len() <= t as usize {
                eq.irreducible.resize(st.terms.len(), 0);
            }
            eq.irreducible[t as usize] = mark;
        }
        memo.insert(t, r);
        r
    }

    /// Simplify a clause: rewrite it, solve `x != t`, delete `t != t`, put
    /// the larger sides of equations first. `pv` are its premises, over the
    /// same variables; they get the equations used.
    pub(super) fn simplify(
        &mut self,
        st: &mut Store,
        lits: &mut Vec<Lit>,
        pv: &mut Vec<Premise>,
    ) -> Simplified {
        let Some(pred) = self.eq_pred() else { return Simplified::Same };
        let mut changed = false;
        // x != t
        let mut i = 0;
        while i < lits.len() {
            let Some([s, t]) = self.sides(st, lits[i].0).filter(|_| !lits[i].1) else {
                i += 1;
                continue;
            };
            let solved = [(s, t), (t, s)].into_iter().find_map(|(x, t)| {
                let v = st.is_var(x)?;
                (x == t || !st.has_var(t, v)).then_some((v, t))
            });
            let Some((v, t)) = solved else {
                i += 1;
                continue;
            };
            lits.remove(i);
            i = 0;
            changed = true;
            let env = |w: u32| (w == v).then_some(t);
            let mut memo = FxHashMap::default();
            for l in lits.iter_mut() {
                l.0 = st.subst_atom(l.0, &env, &mut memo);
            }
            for x in pv.iter_mut().flat_map(|(_, vals)| vals.iter_mut()) {
                *x = st.subst_term(*x, &env, &mut memo);
            }
        }
        let mut memo = FxHashMap::default();
        let mut used = Vec::new();
        let mut i = 0;
        while i < lits.len() {
            let (a, s) = lits[i];
            let info = st.atoms[a as usize].clone();
            if self.defs.contains_key(&info.pred) {
                i += 1;
                continue; // it stands for a formula
            }
            let mut args: Vec<TermId> =
                info.args.iter().map(|&t| self.normal(st, t, &mut memo, &mut used)).collect();
            changed |= args[..] != info.args[..];
            if info.pred == pred {
                if args[0] == args[1] {
                    if s {
                        return Simplified::Tautology;
                    }
                    lits.remove(i);
                    changed = true;
                    continue;
                }
                let key = |t: TermId| (st.terms[t as usize].size, t);
                if term_gt(st, args[1], args[0])
                    || !term_gt(st, args[0], args[1]) && key(args[1]) > key(args[0])
                {
                    args.swap(0, 1);
                }
            }
            lits[i].0 = st.atom(info.pred, args);
            i += 1;
        }
        pv.append(&mut used);
        if tidy(lits) {
            Simplified::Tautology
        } else if changed {
            Simplified::Changed
        } else {
            Simplified::Same
        }
    }

    /// Simplify clause `g` before it is given: if something changes, the
    /// result is a new clause in its place.
    pub(super) fn resimplify(&mut self, st: &mut Store, g: u32) -> bool {
        let c = &self.clauses[g as usize];
        let (n, mut lits) = (c.nvars, c.lits.to_vec());
        // over the same variables as the clause
        let mut pv: Vec<Premise> = match &c.origin {
            Origin::Derived { prem } => prem.to_vec(),
            Origin::Input => vec![(g, (0..n).map(|j| st.var(j)).collect())],
        };
        match self.simplify(st, &mut lits, &mut pv) {
            Simplified::Same => {
                if !lits.iter().any(|&(a, s)| self.unit_match(st, a, !s).is_some()) {
                    return false;
                }
            }
            Simplified::Changed => {}
            Simplified::Tautology => {
                self.kill(g);
                return true;
            }
        }
        self.kill(g);
        self.derive(st, lits, pv, n);
        true
    }

    fn kill(&mut self, c: u32) {
        self.clauses[c as usize].dead = true;
        self.clauses[c as usize].active = true; // not to be picked
    }

    // ---- inferences

    /// Queue the equality inferences of the given clause `g` on its literals
    /// `elig`, index it, and rewrite the active clauses with it.
    pub(super) fn given_equality(&mut self, st: &mut Store, g: u32, elig: &[usize]) {
        let lits = self.clauses[g as usize].lits.clone();
        let selected = self.clauses[g as usize].sel != NONE;
        let mut froms: Vec<(u32, u32)> = Vec::new();
        let mut intos: Vec<(u32, TermId)> = Vec::new();
        for &i in elig {
            let (a, s) = lits[i];
            let mut terms = Vec::new();
            let mut seen = FxHashSet::default();
            match self.sides(st, a) {
                Some(sides) => {
                    for k in 0..2 {
                        if term_gt(st, sides[1 - k], sides[k]) {
                            continue;
                        }
                        subterms(st, sides[k], &mut terms, &mut seen);
                        if s && !selected {
                            froms.push((i as u32, k as u32));
                        }
                    }
                    if !s {
                        self.tasks.push_back(Task::Reflect(g, i as u32));
                    } else if !selected {
                        for (j, &(b, t)) in lits.iter().enumerate() {
                            if j != i && t && self.sides(st, b).is_some() {
                                self.tasks.push_back(Task::EqFactor(g, i as u32, j as u32));
                            }
                        }
                    }
                }
                None if self.defs.contains_key(&st.atoms[a as usize].pred) => {}
                None => {
                    for &t in st.atoms[a as usize].args.iter() {
                        subterms(st, t, &mut terms, &mut seen);
                    }
                }
            }
            intos.extend(terms.into_iter().map(|t| (i as u32, t)));
        }
        let Some(eq) = &mut self.eq else { return };
        // into `g` from the active clauses
        for &(j, t) in &intos {
            if let Some(idx) = head(st, t).and_then(|f| eq.from.get(&f)) {
                self.cand.clear();
                idx.unifiable(&fingerprint(st, st.args(t)), &mut self.cand);
                for &s in &self.cand {
                    let (c, i, k) = eq.from_slots[s as usize];
                    if !self.clauses[c as usize].dead {
                        self.tasks.push_back(Task::Superpose(c, i, k, g, j, t));
                    }
                }
            }
            for &(c, i, k) in &eq.from_vars {
                if !self.clauses[c as usize].dead {
                    self.tasks.push_back(Task::Superpose(c, i, k, g, j, t));
                }
            }
        }
        for &(j, t) in &intos {
            let slot = eq.into_slots.len() as u32;
            eq.into_slots.push((g, j, t));
            if let Some(f) = head(st, t) {
                let fp = fingerprint(st, st.args(t));
                eq.into.entry(f).or_insert_with(Index::new).insert(&fp, slot);
            }
        }
        // from `g` into the active clauses, `g` included
        for &(i, k) in &froms {
            let l = st.atoms[lits[i as usize].0 as usize].args[k as usize];
            let slots: Vec<u32> = match head(st, l) {
                Some(f) => {
                    let fp = fingerprint(st, st.args(l));
                    let slot = eq.from_slots.len() as u32;
                    eq.from_slots.push((g, i, k));
                    eq.from.entry(f).or_insert_with(Index::new).insert(&fp, slot);
                    self.cand.clear();
                    if let Some(idx) = eq.into.get(&f) {
                        idx.unifiable(&fp, &mut self.cand);
                    }
                    self.cand.clone()
                }
                None => {
                    eq.from_vars.push((g, i, k));
                    (0..eq.into_slots.len() as u32).collect()
                }
            };
            for s in slots {
                let (c, j, t) = eq.into_slots[s as usize];
                if !self.clauses[c as usize].dead {
                    self.tasks.push_back(Task::Superpose(g, i, k, c, j, t));
                }
            }
        }
        if lits.len() == 1 && lits[0].1 && self.sides(st, lits[0].0).is_some() {
            self.new_rule(st, g);
        }
    }

    /// Rewrite with the unit equation `g` from now on, the active clauses
    /// first.
    fn new_rule(&mut self, st: &mut Store, g: u32) {
        let Some(sides) = self.sides(st, self.clauses[g as usize].lits[0].0) else { return };
        let Some(eq) = &mut self.eq else { return };
        let mut rewritten: Vec<u32> = Vec::new();
        for k in 0..2 {
            let (l, r) = (sides[k], sides[1 - k]);
            let Some(f) = head(st, l) else { continue };
            let oriented = term_gt(st, l, r);
            if !oriented {
                let (mut vl, mut vr) = (Vec::new(), Vec::new());
                vars_of(st, l, &mut vl);
                vars_of(st, r, &mut vr);
                if term_gt(st, r, l) || vr.iter().any(|v| !vl.contains(v)) {
                    continue;
                }
            }
            let id = eq.rules.len() as u32;
            eq.rules.push(Rule { clause: g, side: k, oriented });
            eq.rule_index.entry(f).or_insert_with(PDTree::new).insert(st, st.args(l), id);
            if !oriented {
                continue;
            }
            self.cand.clear();
            if let Some(idx) = eq.into.get(&f) {
                idx.unifiable(&fingerprint(st, st.args(l)), &mut self.cand);
            }
            for &s in &self.cand {
                let (c, _, t) = eq.into_slots[s as usize];
                if c == g || self.clauses[c as usize].dead {
                    continue;
                }
                self.mbind.clear();
                self.mbind.resize(self.clauses[g as usize].nvars as usize, None);
                self.mtrail.clear();
                if match_term(st, l, t, &mut self.mbind, &mut self.mtrail) {
                    self.clauses[c as usize].dead = true;
                    rewritten.push(c);
                }
            }
        }
        for c in rewritten {
            self.stats.back_rewritten += 1;
            let (n, lits) = (self.clauses[c as usize].nvars, self.clauses[c as usize].lits.to_vec());
            let vals = (0..n).map(|j| st.var(j)).collect();
            self.derive(st, lits, vec![(c, vals)], n);
        }
    }

    /// Superposition from side `k` of literal `i` of clause `f` into the
    /// subterm `t` of literal `j` of clause `c`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn superpose(
        &mut self,
        st: &mut Store,
        f: u32,
        i: usize,
        k: usize,
        c: u32,
        j: usize,
        t: TermId,
    ) {
        let (nf, nc) = (self.clauses[f as usize].nvars as usize, self.clauses[c as usize].nvars as usize);
        let (lf, lc) = (self.clauses[f as usize].lits.clone(), self.clauses[c as usize].lits.clone());
        let Some(sides) = self.sides(st, lf[i].0) else { return };
        self.u.reset(nf, nc);
        self.stats.sup_tries += 1;
        if !self.u.unify(st, sides[k], 0, t, 1) {
            return;
        }
        let mut names = FxHashMap::default();
        let mut memo = FxHashMap::default();
        let l = self.u.resolve_memo(st, sides[k], 0, &mut names, &mut memo);
        let r = self.u.resolve_memo(st, sides[1 - k], 0, &mut names, &mut memo);
        if l == r || term_gt(st, r, l) {
            return;
        }
        let mut rep = FxHashMap::default();
        let mut lits = Vec::with_capacity(lf.len() + lc.len() - 1);
        for (m, &(x, s)) in lc.iter().enumerate() {
            let y = resolve_atom(st, &self.u, x, 1, &mut names, &mut memo);
            let info = st.atoms[y as usize].clone();
            if self.defs.contains_key(&info.pred) {
                lits.push((y, s));
                continue;
            }
            let args: Vec<TermId> = info.args.iter().map(|&t| replace(st, t, l, r, &mut rep)).collect();
            if m == j && Some(info.pred) == self.eq_pred() {
                // not into the smaller side alone
                let only = |p: usize| args[1 - p] == info.args[1 - p];
                if (0..2).any(|p| only(p) && term_gt(st, info.args[1 - p], info.args[p])) {
                    return;
                }
            }
            lits.push((st.atom(info.pred, args), s));
        }
        for (m, &(x, s)) in lf.iter().enumerate() {
            if m != i {
                lits.push((resolve_atom(st, &self.u, x, 0, &mut names, &mut memo), s));
            }
        }
        self.stats.superpositions += 1;
        self.add(st, lits, names, memo, &[(f, 0), (c, 1)]);
    }

    /// Equality resolution on literal `i`, `s != t`.
    pub(super) fn reflect(&mut self, st: &mut Store, c: u32, i: usize) {
        let lits = self.clauses[c as usize].lits.clone();
        let Some([s, t]) = self.sides(st, lits[i].0) else { return };
        self.u.reset(self.clauses[c as usize].nvars as usize, 0);
        if !self.u.unify(st, s, 0, t, 0) {
            return;
        }
        let mut names = FxHashMap::default();
        let mut memo = FxHashMap::default();
        let mut out = Vec::new();
        for (k, &(x, s)) in lits.iter().enumerate() {
            if k != i {
                out.push((resolve_atom(st, &self.u, x, 0, &mut names, &mut memo), s));
            }
        }
        self.add(st, out, names, memo, &[(c, 0)]);
    }

    /// Equality factoring: from `s = t | s' = t' | C`, with `s` and `s'`
    /// unified, `t != t' | s' = t' | C`.
    pub(super) fn eq_factor(&mut self, st: &mut Store, c: u32, i: usize, j: usize) {
        let lits = self.clauses[c as usize].lits.clone();
        let (Some(a), Some(b)) = (self.sides(st, lits[i].0), self.sides(st, lits[j].0)) else { return };
        let Some(pred) = self.eq_pred() else { return };
        for (p, q) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
            self.u.reset(self.clauses[c as usize].nvars as usize, 0);
            if !self.u.unify(st, a[p], 0, b[q], 0) {
                continue;
            }
            let mut names = FxHashMap::default();
            let mut memo = FxHashMap::default();
            let s = self.u.resolve_memo(st, a[p], 0, &mut names, &mut memo);
            let t = self.u.resolve_memo(st, a[1 - p], 0, &mut names, &mut memo);
            if term_gt(st, t, s) {
                continue;
            }
            let t2 = self.u.resolve_memo(st, b[1 - q], 0, &mut names, &mut memo);
            let mut out = vec![(st.atom(pred, vec![t, t2]), false)];
            for (k, &(x, s)) in lits.iter().enumerate() {
                if k != i {
                    out.push((resolve_atom(st, &self.u, x, 0, &mut names, &mut memo), s));
                }
            }
            self.add(st, out, names, memo, &[(c, 0)]);
        }
    }

    // ---- the refutation

    /// The equality lemmas with which a clause `lits` follows from its
    /// premises at the values `env` of its variables.
    pub(super) fn step_lemmas(
        &self,
        st: &mut Store,
        lits: &[Lit],
        prem: &[Premise],
        env: &dyn Fn(u32) -> Option<TermId>,
    ) -> Vec<Vec<Lit>> {
        let Some(pred) = self.eq_pred() else { return Vec::new() };
        let premises: Vec<Vec<Lit>> = prem
            .iter()
            .map(|(p, vals)| {
                let mut memo = FxHashMap::default();
                let x = &self.clauses[*p as usize];
                x.lits
                    .iter()
                    .map(|&(a, s)| (st.subst_atom(a, &|v| Some(vals[v as usize]), &mut memo), s))
                    .collect()
            })
            .collect();
        let Some(lemmas) = euf::lemmas(st, pred, lits, premises) else {
            eprintln!("% a clause does not follow from its premises (a bug)");
            return Vec::new();
        };
        let mut memo = FxHashMap::default();
        lemmas
            .into_iter()
            .map(|l| l.into_iter().map(|(a, s)| (st.subst_atom(a, env, &mut memo), s)).collect())
            .collect()
    }
}
