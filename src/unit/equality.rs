//! Native equality in `unit`: superposition and rewriting instead of the
//! equality axioms.
//!
//! - Superposition, from the larger side of an equation among the facts
//!   into the other facts, and into the literals of rules that facts
//!   contradict, which makes new rules. A new rule keeps the rule of the
//!   input it comes from and the equations used, so that a step with it is
//!   one with those, and it needs no epsilon terms.
//! - An equation in a rule or a negative fact is also contradicted by
//!   `t = t`, and facts that are equations match either way round.
//! - Rewriting by the equations among the active facts, of new facts and
//!   rules, of given facts, and of active ones when a new equation applies.
//!
//! As in `eres`, the equality lemmas of a step are found once there is a
//! refutation.

use super::*;
use crate::euf;
use crate::order::term_gt;
use crate::rewrite::{Rewriter, head, orient, replace, subterms, tidy};

/// Where an equation can apply.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Target {
    Fact(u32),
    Rule(u32, u32),
}

pub(super) struct Equality {
    pred: SymId,
    /// The subterms to rewrite by superposition.
    into: FxHashMap<SymId, Index>,
    into_slots: Vec<(Target, TermId)>,
    /// The sides of equations to rewrite with: (fact, side); those that are
    /// variables apart.
    from: FxHashMap<SymId, Index>,
    from_slots: Vec<(u32, u32)>,
    from_vars: Vec<(u32, u32)>,
    /// Until there is an equation, what to index in `into`.
    waiting: Option<Vec<Target>>,
    rewriter: Rewriter,
    /// The rules made, against duplicates.
    known: FxHashSet<Box<[Lit]>>,
    /// The deadline of the search: the search for the lemmas of a step
    /// stops there too.
    pub end: Option<Instant>,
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
            waiting: Some(Vec::new()),
            rewriter: Rewriter::default(),
            known: FxHashSet::default(),
            end: None,
        }
    }
}

impl Units {
    /// The sides of the atom, if it is an equation (with native equality).
    pub(super) fn sides(&self, st: &Store, a: AtomId) -> Option<[TermId; 2]> {
        let info = &st.atoms[a as usize];
        (Some(info.pred) == self.eq.as_ref().map(|e| e.pred)).then(|| [info.args[0], info.args[1]])
    }

    // ---- simplification

    /// Rewrite the literals, delete `t != t`, put the larger sides of
    /// equations first; `prem` gets the equations used. Is the clause a
    /// tautology?
    pub(super) fn simplify(&mut self, st: &mut Store, lits: &mut Vec<Lit>, prem: &mut Vec<Premise>) -> bool {
        let Some(eq) = &mut self.eq else { return false };
        let mut memo = FxHashMap::default();
        let mut i = 0;
        while i < lits.len() {
            let (a, s) = lits[i];
            let info = st.atoms[a as usize].clone();
            let mut args: Vec<TermId> =
                info.args.iter().map(|&t| eq.rewriter.normal(st, t, self.bot, &mut memo, prem)).collect();
            if info.pred == eq.pred {
                if args[0] == args[1] {
                    if s {
                        return true;
                    }
                    lits.remove(i);
                    continue;
                }
                orient(st, &mut args);
            }
            lits[i].0 = st.atom(info.pred, args);
            i += 1;
        }
        self.stats.rewritten = eq.rewriter.steps;
        tidy(lits)
    }

    /// Number the variables of a fact in order of occurrence, as `0..n`;
    /// the others of its premises stand for `bot`.
    pub(super) fn renumber(
        &self,
        st: &mut Store,
        (a, s): Lit,
        n: &mut u32,
        rule: &mut Option<Premise>,
        prem: &mut [Premise],
    ) -> Lit {
        let mut order: Vec<u32> = Vec::new();
        for &t in st.atoms[a as usize].args.clone().iter() {
            vars_of(st, t, &mut order);
        }
        *n = order.len() as u32;
        let rho: FxHashMap<u32, TermId> =
            order.iter().enumerate().map(|(i, &v)| (v, st.var(i as u32))).collect();
        let extra = st.var(*n);
        let env = |v: u32| Some(rho.get(&v).copied().unwrap_or(extra));
        let mut memo = FxHashMap::default();
        for (_, vals) in rule.iter_mut().chain(prem) {
            for t in vals.iter_mut() {
                *t = st.subst_term(*t, &env, &mut memo);
            }
        }
        (st.subst_atom(a, &env, &mut memo), s)
    }

    /// Simplify fact `g` before it is taken: if something changes, the
    /// result is a new fact, taken in its place.
    pub(super) fn resimplify(&mut self, st: &mut Store, g: u32) -> bool {
        let x = &self.facts[g as usize];
        let (lit, n, size) = ((x.atom, x.val), x.nvars, x.size);
        let mut lits = vec![lit];
        let vals: Box<[TermId]> = (0..n).map(|j| st.var(j)).collect();
        let mut prem = vec![(g, vals)];
        let known = self.simplify(st, &mut lits, &mut prem);
        let same = |m: Lit| match self.sides(st, m.0).zip(self.sides(st, lit.0)) {
            Some(([a, b], [c, d])) => (a, b) == (c, d) || (a, b) == (d, c),
            None => m == lit,
        };
        if !known && lits.first().is_some_and(|&l| same(l)) {
            // s != t, with s and t unifiable
            if !lit.1 && self.sides(st, lit.0).is_some() {
                self.u.reset_banks(&[n as usize]);
                if self.unify_fact(st, lit.0, REFLEXIVITY, 0) {
                    let (mut names, mut memo) = Default::default();
                    let vals = (0..n)
                        .map(|j| {
                            let v = st.var(j);
                            self.u.resolve_memo(st, v, 0, &mut names, &mut memo)
                        })
                        .collect();
                    self.refute(st, None, vec![(g, vals)]);
                    return true;
                }
            }
            return false;
        }
        self.facts[g as usize].dead = true;
        if !known {
            match lits.first() {
                Some(&l) => {
                    if let Some(f) = self.settle(st, l, n, None, prem, size) {
                        self.inputs_left.push_front(f);
                    }
                }
                None => self.refute(st, None, prem),
            }
        }
        true
    }

    // ---- inequations

    /// A clause of an equality axiom that equality replaces: congruence
    /// still derives `a != b` from `p(a)` and `~p(b)`, for case splits such
    /// as `x = a | x = b`.
    pub(super) fn disagreement(&mut self, st: &mut Store, input: u32, lits: Vec<Lit>) {
        let variables = |l: &Lit| st.atoms[l.0 as usize].args.iter().all(|&t| st.is_var(t).is_some());
        let equation = |l: &Lit| self.sides(st, l.0).is_some() && variables(l);
        let (eqs, others): (Vec<usize>, Vec<usize>) = (0..lits.len()).partition(|&i| equation(&lits[i]));
        // not symmetry or transitivity
        if let [i] = eqs[..]
            && !lits[i].1
            && !others.is_empty()
        {
            let r = self.rules.len();
            self.add_rule(st, input, lits);
            self.rules[r].only = Some(i as u32);
        }
    }

    /// Without rules that have an equation as one of several positive
    /// literals, no inequations are needed.
    pub(super) fn drop_disagreement(&mut self, st: &Store) {
        let split = |r: &Rule| {
            r.only.is_none()
                && r.lits.iter().filter(|l| l.1).count() > 1
                && r.lits.iter().any(|l| l.1 && self.sides(st, l.0).is_some())
        };
        if !self.rules.iter().any(split) {
            self.rules.iter_mut().filter(|r| r.only.is_some()).for_each(|r| r.dead = true);
        }
    }

    // ---- superposition

    fn dead(&self, t: Target) -> bool {
        match t {
            Target::Fact(f) => self.facts[f as usize].dead,
            Target::Rule(r, _) => self.rules[r as usize].dead,
        }
    }

    /// The subterms of a fact, or of a literal of a rule, to superpose into.
    fn places(&self, st: &Store, t: Target) -> Vec<TermId> {
        let a = match t {
            Target::Fact(f) => self.facts[f as usize].atom,
            Target::Rule(r, i) => self.rules[r as usize].lits[i as usize].0,
        };
        let (mut out, mut seen) = (Vec::new(), FxHashSet::default());
        match self.sides(st, a) {
            Some([x, y]) => {
                for (s, t) in [(x, y), (y, x)] {
                    if !term_gt(st, t, s) {
                        subterms(st, s, &mut out, &mut seen);
                    }
                }
            }
            None => st.atoms[a as usize].args.iter().for_each(|&t| subterms(st, t, &mut out, &mut seen)),
        }
        out
    }

    /// Superpose the equations taken so far into `t`, and index it for the
    /// later ones.
    fn add_target(&mut self, st: &mut Store, t: Target) {
        let places = match &mut self.eq {
            None => return,
            Some(Equality { waiting: Some(w), .. }) => {
                w.push(t);
                return;
            }
            Some(_) => self.places(st, t),
        };
        let mut todo = Vec::new();
        let Some(eq) = &mut self.eq else { return };
        for p in places {
            let Some(f) = head(st, p) else { continue };
            let fp = fingerprint::fingerprint(st, st.args(p));
            let mut cand = Vec::new();
            if let Some(ix) = eq.from.get(&f) {
                ix.unifiable(&fp, &mut cand);
            }
            todo.extend(cand.iter().map(|&s| (eq.from_slots[s as usize], p)));
            todo.extend(eq.from_vars.iter().map(|&s| (s, p)));
            let slot = eq.into_slots.len() as u32;
            eq.into_slots.push((t, p));
            eq.into.entry(f).or_insert_with(Index::new).insert(&fp, slot);
        }
        for ((f, k), p) in todo {
            self.superpose(st, f, k as usize, t, p);
        }
    }

    /// The equality inferences of the given fact `g`.
    pub(super) fn given_equality(&mut self, st: &mut Store, g: u32) {
        let (a, v, n) =
            (self.facts[g as usize].atom, self.facts[g as usize].val, self.facts[g as usize].nvars);
        let sides = self.sides(st, a).filter(|_| v);
        if sides.is_some()
            && let Some(w) = self.eq.as_mut().and_then(|eq| eq.waiting.take())
        {
            for t in w {
                if !self.dead(t) {
                    self.add_target(st, t);
                }
            }
        }
        self.add_target(st, Target::Fact(g));
        let Some(sides) = sides else { return };
        let mut todo = Vec::new();
        let mut rewritten: Vec<Target> = Vec::new();
        for k in 0..2 {
            let (l, r) = (sides[k], sides[1 - k]);
            if term_gt(st, r, l) {
                continue;
            }
            let Some(eq) = &mut self.eq else { return };
            let Some(f) = head(st, l) else {
                eq.from_vars.push((g, k as u32));
                todo.extend(eq.into_slots.iter().map(|&(t, p)| (k, t, p)));
                continue;
            };
            let fp = fingerprint::fingerprint(st, st.args(l));
            let slot = eq.from_slots.len() as u32;
            eq.from_slots.push((g, k as u32));
            eq.from.entry(f).or_insert_with(Index::new).insert(&fp, slot);
            let mut cand = Vec::new();
            if let Some(ix) = eq.into.get(&f) {
                ix.unifiable(&fp, &mut cand);
            }
            let oriented = eq.rewriter.add(st, g, n, l, r) == Some(true);
            for s in cand {
                let (t, p) = eq.into_slots[s as usize];
                if oriented && t != Target::Fact(g) && eq.rewriter.matches(st, l, n, p) {
                    rewritten.push(t);
                } else {
                    todo.push((k, t, p));
                }
            }
        }
        for t in rewritten {
            if self.dead(t) {
                continue;
            }
            self.stats.back_rewritten += 1;
            match t {
                Target::Fact(f) => {
                    let x = &mut self.facts[f as usize];
                    x.dead = true;
                    let (lit, n, size) = ((x.atom, x.val), x.nvars, x.size);
                    let vals: Box<[TermId]> = (0..n).map(|j| st.var(j)).collect();
                    if let Some(f) = self.settle(st, lit, n, None, vec![(f, vals)], size) {
                        self.inputs_left.push_back(f);
                    }
                }
                Target::Rule(r, _) => {
                    let x = &mut self.rules[r as usize];
                    x.dead = true;
                    let (lits, n, base, eqs) = (x.lits.to_vec(), x.nvars, x.base.clone(), x.eqs.to_vec());
                    if let Some(r) = self.new_rule(st, lits, n, base, eqs, 0) {
                        self.rules_left.push_back(r);
                    }
                }
            }
        }
        for (k, t, p) in todo {
            self.superpose(st, g, k, t, p);
        }
    }

    /// Superposition from side `k` of the equation `f` into the subterm `p`
    /// of `t`.
    fn superpose(&mut self, st: &mut Store, f: u32, k: usize, t: Target, p: TermId) {
        if self.refuted.is_some() || self.facts[f as usize].dead || self.dead(t) {
            return;
        }
        let Some(sides) = self.sides(st, self.facts[f as usize].atom) else { return };
        let (tl, tn, ts) = match t {
            Target::Fact(g) => {
                let x = &self.facts[g as usize];
                (vec![(x.atom, x.val)], x.nvars, x.size)
            }
            Target::Rule(r, _) => (self.rules[r as usize].lits.to_vec(), self.rules[r as usize].nvars, 0),
        };
        let fn_ = self.facts[f as usize].nvars;
        self.u.reset_banks(&[tn as usize, fn_ as usize]);
        if !self.u.unify(st, sides[k], 1, p, 0) {
            return;
        }
        let (mut names, mut memo) = Default::default();
        let l = self.u.resolve_memo(st, sides[k], 1, &mut names, &mut memo);
        let r = self.u.resolve_memo(st, sides[1 - k], 1, &mut names, &mut memo);
        if l == r || term_gt(st, r, l) {
            return;
        }
        let place = if let Target::Rule(_, i) = t { i as usize } else { 0 };
        let mut rep = FxHashMap::default();
        let mut lits = Vec::with_capacity(tl.len());
        for (m, &(x, s)) in tl.iter().enumerate() {
            let y = resolve_atom(st, &self.u, x, 0, &mut names, &mut memo);
            let info = st.atoms[y as usize].clone();
            let args: Vec<TermId> = info.args.iter().map(|&t| replace(st, t, l, r, &mut rep)).collect();
            if m == place && self.sides(st, y).is_some() {
                // not into the smaller side alone
                let only = |p: usize| args[1 - p] == info.args[1 - p];
                if (0..2).any(|p| only(p) && term_gt(st, info.args[1 - p], info.args[p])) {
                    return;
                }
            }
            lits.push((st.atom(info.pred, args), s));
        }
        self.stats.superpositions += 1;
        let mut at = |st: &mut Store, n: u32, b: u8| -> Box<[TermId]> {
            (0..n)
                .map(|j| {
                    let v = st.var(j);
                    self.u.resolve_memo(st, v, b, &mut names, &mut memo)
                })
                .collect()
        };
        let equation = (f, at(st, fn_, 1));
        match t {
            Target::Fact(g) => {
                let prem = vec![(g, at(st, tn, 0)), equation];
                let n = names.len() as u32;
                let size = 1 + ts + self.facts[f as usize].size;
                self.new_fact(st, lits[0], n, None, prem, size);
            }
            Target::Rule(q, _) => {
                let (base, mut eqs) = self.premises(st, q, &[], &mut names, &mut memo);
                eqs.push(equation);
                let n = names.len() as u32;
                let size = self.facts[f as usize].size;
                if let Some(r) = self.new_rule(st, lits, n, base, eqs, size) {
                    let ws = self.rules[r as usize].lits.iter().map(|l| atom_weight(st, l.0));
                    self.enqueue(st, Recipe::Rule(r), ws.fold(0, u32::saturating_add));
                }
            }
        }
    }

    /// A fact by superposition, to wait its turn.
    fn new_fact(
        &mut self,
        st: &mut Store,
        lit: Lit,
        n: u32,
        rule: Option<Premise>,
        prem: Vec<Premise>,
        size: u32,
    ) {
        self.stats.generated += 1;
        let before = self.facts.len();
        let Some(f) = self.settle(st, lit, n, rule, prem, size) else { return };
        let x = &self.facts[f as usize];
        let w = atom_weight(st, x.atom);
        if w > self.opts.max_weight || x.nvars > self.opts.max_vars {
            self.stats.heavy += 1;
            self.forget(before);
        } else if self.subsumed(st, f) {
            self.stats.subsumed += 1;
            self.forget(before);
        } else {
            self.enqueue(st, Recipe::Fact(f), w);
            self.stats.kept += 1;
        }
    }

    /// Forget the fact just stored, the `n`-th.
    fn forget(&mut self, n: usize) {
        if let Some(x) = self.facts.drain(n..).next() {
            self.fact_of.remove(&(x.atom, x.val));
        }
    }

    /// A rule over the variables `0..n`, rewritten from the rule `base` of
    /// the input by `eqs`, unless it is known or is a fact.
    fn new_rule(
        &mut self,
        st: &mut Store,
        mut lits: Vec<Lit>,
        n: u32,
        base: Premise,
        mut eqs: Vec<Premise>,
        size: u32,
    ) -> Option<u32> {
        if self.simplify(st, &mut lits, &mut eqs) {
            return None;
        }
        if too_large(st, &lits, self.dag) {
            self.stats.large += 1;
            return None;
        }
        match lits.len() {
            0 => {
                self.refute(st, Some(base), eqs);
                return None;
            }
            1 => {
                self.new_fact(st, lits[0], n, Some(base), eqs, size + 1);
                return None;
            }
            _ => {}
        }
        let lits = lits.into_boxed_slice();
        if lits.iter().any(|l| atom_weight(st, l.0) > self.opts.max_weight) {
            self.stats.heavy += 1;
            return None;
        }
        if !self.eq.as_mut()?.known.insert(lits.clone()) {
            return None;
        }
        let r = self.rules.len() as u32;
        let input = self.rules[base.0 as usize].input;
        let goal = self.rules[base.0 as usize].goal || eqs.iter().any(|e| self.facts[e.0 as usize].goal);
        let levels = eqs.iter().map(|e| self.facts[e.0 as usize].level);
        let level = levels.fold(self.rules[base.0 as usize].level, u32::min);
        self.count_large(st, &lits);
        self.rules.push(Rule {
            input,
            lits,
            nvars: n,
            base,
            eqs: eqs.into_boxed_slice(),
            only: None,
            goal,
            level,
            dead: false,
        });
        self.stats.new_rules += 1;
        Some(r)
    }

    /// Take rule `r`: the steps with the active facts, and superposition
    /// into it.
    pub(super) fn given_rule(&mut self, st: &mut Store, r: u32) {
        if self.rules[r as usize].dead {
            return;
        }
        self.index_rule(st, r);
        self.u.reset_banks(&[self.rules[r as usize].nvars as usize]);
        if self.rules[r as usize].only.is_some() {
            return; // an axiom, for what follows from facts
        }
        if self.dfs(st, r, usize::MAX, REFLEXIVITY, 0, None, &mut Vec::new(), 1) {
            return;
        }
        let lits = self.rules[r as usize].lits.clone();
        let positive = lits.iter().filter(|l| l.1).count();
        for (i, &(_, s)) in lits.iter().enumerate() {
            if !s || self.opts.negative || positive > 1 {
                self.add_target(st, Target::Rule(r, i as u32));
            }
        }
    }

    // ---- the refutation

    /// The equality lemmas with which `lits` follows from a rule and
    /// premises at the values `env` of the variables; else why their
    /// search stopped: the step must not be used.
    pub(super) fn step_lemmas(
        &self,
        st: &mut Store,
        lits: &[Lit],
        rule: Option<&Premise>,
        prem: &[Premise],
        env: &dyn Fn(u32) -> Option<TermId>,
    ) -> Result<Vec<Vec<Lit>>, euf::NoLemmas> {
        let Some(eq) = &self.eq else { return Ok(Vec::new()) };
        let mut premises: Vec<Vec<Lit>> = Vec::new();
        for (p, vals) in prem {
            let x = &self.facts[*p as usize];
            let a = st.subst_atom(x.atom, &|v| Some(vals[v as usize]), &mut FxHashMap::default());
            premises.push(vec![(a, x.val)]);
        }
        if let Some((r, vals)) = rule {
            let mut memo = FxHashMap::default();
            let at = |v: u32| Some(vals[v as usize]);
            let lits = self.rules[*r as usize].lits.iter();
            premises.push(lits.map(|&(a, s)| (st.subst_atom(a, &at, &mut memo), s)).collect());
        }
        let lemmas = match euf::lemmas(st, eq.pred, lits, premises, eq.end) {
            Ok(lemmas) => lemmas,
            Err(euf::NoLemmas::NotImplied) => {
                eprintln!("% a fact does not follow from its premises (a bug)");
                return Ok(Vec::new());
            }
            Err(stop) => return Err(stop),
        };
        let mut memo = FxHashMap::default();
        Ok(lemmas
            .into_iter()
            .map(|l| l.into_iter().map(|(a, s)| (st.subst_atom(a, env, &mut memo), s)).collect())
            .collect())
    }
}

/// The weight of an atom, as `canon_under` gives it.
pub(super) fn atom_weight(st: &Store, a: AtomId) -> u32 {
    st.atoms[a as usize].args.iter().fold(1u32, |w, &t| w.saturating_add(st.terms[t as usize].weight))
}
