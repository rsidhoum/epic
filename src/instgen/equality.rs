//! Native equality in `fifo` and `cost`, instead of the equality axioms,
//! after H. Ganzinger and K. Korovin, "Integrating Equational Reasoning into
//! Instantiation-Based Theorem Proving" (CSL 2004).
//!
//! - The selected literals, grounded, must be consistent with equality:
//!   congruence closure refutes the model otherwise, by equality lemmas
//!   for the next round.
//! - Unit superposition derives *facts* from the selected literals. A fact
//!   *needs* the literals it comes from: while the model does not select
//!   them all it is off, and takes part in nothing. (It is kept, since the
//!   model may come back to them.) Literals of unit input formulas are
//!   always selected, so that a fact needs none of those; equations that
//!   need nothing rewrite other facts for good.
//! - A *clash* is a contradiction among facts. Its derivation instantiates
//!   the selected literals it starts from: these are the instances to add,
//!   and an equality lemma says that they contradict each other.
//!
//! With `nofacts`, there are no facts and no clashes: congruence closure
//! alone refutes the models. On a ground problem that is enough, since
//! selected literals consistent with equality have a model, which
//! satisfies every clause; on others, the instances that clashes would
//! ask for are missing, and the search may stop without an answer.

use super::InstGen;
use super::conflict::Lit as Selected;
use crate::clausify::Lit;
use crate::euf;
use crate::index::fingerprint::{self, Index};
use crate::index::pdtree::PDTree;
use crate::order::term_gt;
use crate::rewrite::{Premise, Rewriter, head, orient, replace, subterms};
use crate::store::{AtomId, FId, FNode, Store, SymId, TermId};
use crate::under::{MAX_SIZE, resolve_atom, tree_size, vars_of};
use crate::unify::Unifier;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};
use std::rc::Rc;

/// A premise with this bit is a selected literal, else a fact.
const SELECTED: u32 = 1 << 31;

/// The most facts kept.
const MAX_FACTS: usize = 300_000;

/// The most literals a fact may need.
const MAX_NEEDS: usize = 24;

/// Unifications tried per round.
const WORK: usize = 2000;

/// Clashes turned into instances per round.
const CLASHES: usize = 256;

/// Other instances per clash.
const PER_CLASH: usize = 8;

/// Lightest facts taken per oldest one.
const RATIO: usize = 4;

/// The most premises traced back from a clash.
const MAX_TRACE: usize = 10_000;

struct Fact {
    /// `None`: a contradiction.
    lit: Option<Lit>,
    nvars: u32,
    /// The selected literals that it depends on, in order.
    needs: Box<[u32]>,
    prem: Box<[Premise]>,
    /// How many of `needs` the model does not select.
    missing: u32,
    queued: bool,
    /// Taken since it was last off.
    taken: bool,
    indexed: bool,
    /// Replaced by its normal form.
    dead: bool,
}

/// The selected literals that a clash starts from, at their values.
type Trace = Rc<[(u32, Box<[TermId]>)]>;

pub(super) struct Equality {
    pred: SymId,
    /// The unit input formulas that are literals.
    units: FxHashSet<Lit>,
    max_weight: u32,
    /// The grounded literals of this round.
    pub(super) ground: Vec<Lit>,
    /// The model is refuted by equality lemmas.
    refuted: bool,
    /// The search for those, with its tables.
    conflicts: euf::Conflicts,

    facts: Vec<Fact>,
    known: FxHashMap<Lit, Vec<u32>>,
    /// Per selected literal: is it selected now, does it have a fact, and
    /// the facts that need it.
    on: Vec<bool>,
    has_fact: Vec<bool>,
    dependents: Vec<Vec<u32>>,
    by_weight: BinaryHeap<Reverse<(u32, u32)>>,
    by_age: VecDeque<u32>,
    picks: usize,

    /// The facts taken, by literal; the subterms to superpose into; the
    /// sides of equations to superpose with.
    atoms: FxHashMap<(SymId, bool), Index>,
    into: FxHashMap<SymId, Index>,
    into_slots: Vec<(u32, TermId)>,
    from: FxHashMap<SymId, Index>,
    from_slots: Vec<(u32, u32)>,
    /// Inferences made: equation and side, fact, subterm.
    done: FxHashSet<(u32, u32, TermId)>,
    done_clashes: FxHashSet<(u32, u32)>,
    /// The facts that need nothing.
    rewriter: Rewriter,
    general: FxHashMap<(SymId, bool), PDTree>,

    clashes: BinaryHeap<Reverse<(u32, u32)>>,
    traces: FxHashMap<u32, Trace>,
    clashes_of: FxHashMap<u32, Vec<u32>>,
    u: Unifier,
    work: usize,
    /// Statistics.
    pub(super) nclashes: usize,
    pub(super) nlemmas: usize,
    /// New facts left out: heavier than the weight bound or larger than
    /// `MAX_SIZE`; needing more than `MAX_NEEDS` literals; made once the
    /// facts were at their limit, `MAX_FACTS`. Clashes left unused: their
    /// trace has more than `MAX_TRACE` premises.
    pub(super) heavy: usize,
    pub(super) needy: usize,
    pub(super) refused: usize,
    pub(super) untraced: usize,
}

/// The literals that `f` being `val` asserts.
fn units(st: &Store, f: FId, val: bool, out: &mut FxHashSet<Lit>) {
    match (&st.forms[f as usize], val) {
        (FNode::Atom(a), _) => {
            out.insert((*a, val));
        }
        (FNode::Not(a), _) => units(st, *a, !val, out),
        (FNode::And(xs), true) | (FNode::Or(xs), false) => {
            xs.iter().for_each(|&x| units(st, x, val, out));
        }
        (FNode::Imp(a, b), false) => {
            units(st, *a, true, out);
            units(st, *b, false, out);
        }
        _ => {}
    }
}

fn weight(st: &Store, a: AtomId) -> u32 {
    st.atoms[a as usize].args.iter().fold(1u32, |w, &t| w.saturating_add(st.terms[t as usize].weight))
}

/// The union of two sorted sets.
fn union(xs: &[u32], ys: &[u32]) -> Vec<u32> {
    let mut out = [xs, ys].concat();
    out.sort_unstable();
    out.dedup();
    out
}

impl Equality {
    pub(super) fn new(st: &mut Store, inputs: impl Iterator<Item = FId>, max_weight: u32) -> Self {
        let mut us = FxHashSet::default();
        inputs.for_each(|f| units(st, f, true, &mut us));
        Equality {
            pred: st.sym("=", 2, true),
            units: us,
            max_weight,
            ground: Vec::new(),
            refuted: false,
            conflicts: euf::Conflicts::default(),
            facts: Vec::new(),
            known: FxHashMap::default(),
            on: Vec::new(),
            has_fact: Vec::new(),
            dependents: Vec::new(),
            by_weight: BinaryHeap::new(),
            by_age: VecDeque::new(),
            picks: 0,
            atoms: FxHashMap::default(),
            into: FxHashMap::default(),
            into_slots: Vec::new(),
            from: FxHashMap::default(),
            from_slots: Vec::new(),
            done: FxHashSet::default(),
            done_clashes: FxHashSet::default(),
            rewriter: Rewriter::default(),
            general: FxHashMap::default(),
            clashes: BinaryHeap::new(),
            traces: FxHashMap::default(),
            clashes_of: FxHashMap::default(),
            u: Unifier::default(),
            work: 0,
            nclashes: 0,
            nlemmas: 0,
            heavy: 0,
            needy: 0,
            refused: 0,
            untraced: 0,
        }
    }

    pub(super) fn statistics(&self) -> String {
        format!(
            " facts {} rewritten {} clashes {} model lemmas {} heavy facts {} needy facts {} refused facts {} \
             untraced clashes {}",
            self.facts.len(),
            self.rewriter.steps,
            self.nclashes,
            self.nlemmas,
            self.heavy,
            self.needy,
            self.refused,
            self.untraced
        )
    }

    /// Are the facts at their limit? No new one is then made.
    pub(super) fn full(&self) -> bool {
        self.facts.len() >= MAX_FACTS
    }

    /// The new facts and the clashes left out by a limit.
    pub(super) fn left_out(&self) -> usize {
        self.heavy + self.needy + self.refused + self.untraced
    }

    /// Is the literal a unit input formula?
    pub(super) fn is_unit(&self, l: Lit) -> bool {
        self.units.contains(&l)
    }

    /// The sides of the atom, if it is an equation.
    pub(super) fn sides(&self, st: &Store, a: AtomId) -> Option<[TermId; 2]> {
        let info = &st.atoms[a as usize];
        (info.pred == self.pred).then(|| [info.args[0], info.args[1]])
    }

    /// Switch the facts on and off as the literals selected in `round` ask.
    fn update(&mut self, st: &mut Store, bot: TermId, lits: &[Selected], round: usize) {
        self.on.resize(lits.len(), false);
        self.has_fact.resize(lits.len(), false);
        self.dependents.resize_with(lits.len(), Vec::new);
        let mut fresh = Vec::new();
        let mut back = Vec::new();
        for (i, l) in lits.iter().enumerate() {
            let now = l.stamp == round;
            if now && l.fresh {
                fresh.push(i as u32);
            }
            if now == self.on[i] {
                continue;
            }
            self.on[i] = now;
            for x in 0..self.dependents[i].len() {
                let f = self.dependents[i][x];
                let fact = &mut self.facts[f as usize];
                if now {
                    fact.missing -= 1;
                    if fact.missing == 0 {
                        back.push(f);
                    }
                } else {
                    fact.missing += 1;
                    fact.taken = false;
                }
            }
        }
        for f in back {
            self.enqueue(st, f);
        }
        for i in fresh {
            // again, for the instances that select the literal now
            for c in self.clashes_of.get(&i).cloned().unwrap_or_default() {
                self.enqueue(st, c);
            }
        }
        for (i, l) in lits.iter().enumerate() {
            if l.stamp == round && !std::mem::replace(&mut self.has_fact[i], true) {
                let vals = (0..l.nvars).map(|v| st.var(v)).collect();
                let needs = if l.always { Vec::new() } else { vec![i as u32] };
                self.add(st, bot, (l.atom, l.val), vec![(SELECTED | i as u32, vals)], needs);
            }
        }
    }

    /// Let a fact that is on wait its turn.
    fn enqueue(&mut self, st: &Store, f: u32) {
        let x = &mut self.facts[f as usize];
        if x.missing > 0 || x.queued || x.taken || x.dead {
            return;
        }
        x.queued = true;
        match x.lit {
            Some((a, _)) => {
                self.by_weight.push(Reverse((weight(st, a), f)));
                self.by_age.push_back(f);
            }
            None => {
                let w = self.clash_weight(st, f);
                self.clashes.push(Reverse((w, f)));
            }
        }
    }

    /// The weight of clash `c`, for the lightest first.
    fn clash_weight(&self, st: &Store, c: u32) -> u32 {
        let x = &self.facts[c as usize];
        let mut w = 4 * x.needs.len() as u32;
        for (p, vals) in &x.prem {
            if p & SELECTED == 0
                && let Some((a, _)) = self.facts[*p as usize].lit
            {
                w = w.saturating_add(weight(st, a));
            }
            for &t in vals {
                w = w.saturating_add(st.terms[t as usize].weight);
            }
        }
        w
    }

    fn push(&mut self, st: &Store, lit: Option<Lit>, nvars: u32, prem: Vec<Premise>, needs: Vec<u32>) {
        let f = self.facts.len() as u32;
        for &l in &needs {
            self.dependents[l as usize].push(f);
        }
        let missing = needs.iter().filter(|&&l| !self.on[l as usize]).count() as u32;
        self.facts.push(Fact {
            lit,
            nvars,
            needs: needs.into_boxed_slice(),
            prem: prem.into_boxed_slice(),
            missing,
            queued: false,
            taken: false,
            indexed: false,
            dead: false,
        });
        self.enqueue(st, f);
    }

    fn clash(&mut self, st: &Store, prem: Vec<Premise>, needs: Vec<u32>) {
        self.nclashes += 1;
        self.push(st, None, 0, prem, needs);
    }

    /// Add a fact, simplified, unless it is known.
    fn add(&mut self, st: &mut Store, bot: TermId, (a, s): Lit, mut prem: Vec<Premise>, needs: Vec<u32>) {
        if needs.len() > MAX_NEEDS {
            self.needy += 1;
            return;
        }
        if self.facts.len() >= MAX_FACTS {
            self.refused += 1;
            return;
        }
        let info = st.atoms[a as usize].clone();
        let mut memo = FxHashMap::default();
        let mut args: Vec<TermId> =
            info.args.iter().map(|&t| self.rewriter.normal(st, t, bot, &mut memo, &mut prem)).collect();
        let equation = info.pred == self.pred;
        if equation {
            if args[0] == args[1] {
                if !s {
                    self.clash(st, prem, needs);
                }
                return;
            }
            orient(st, &mut args);
        }
        // number the variables in order; those that are gone stand for `bot`
        let mut order: Vec<u32> = Vec::new();
        args.iter().for_each(|&t| vars_of(st, t, &mut order));
        let n = order.len() as u32;
        let rho: FxHashMap<u32, TermId> =
            order.iter().enumerate().map(|(i, &v)| (v, st.var(i as u32))).collect();
        let env = |v: u32| Some(rho.get(&v).copied().unwrap_or(bot));
        let mut memo = FxHashMap::default();
        let args: Vec<TermId> = args.iter().map(|&t| st.subst_term(t, &env, &mut memo)).collect();
        for t in prem.iter_mut().flat_map(|p| p.1.iter_mut()) {
            *t = st.subst_term(*t, &env, &mut memo);
        }
        let lit = (st.atom(info.pred, args.clone()), s);
        if weight(st, lit.0) > self.max_weight || tree_size(st, &[lit]) > MAX_SIZE {
            self.heavy += 1;
            return;
        }
        let included = |f: &u32| self.facts[*f as usize].needs.iter().all(|l| needs.contains(l));
        if self.known.get(&lit).is_some_and(|fs| fs.iter().any(included)) {
            return;
        }
        if let Some(tree) = self.general.get_mut(&(info.pred, s)) {
            let mut found = tree.any_generalization(st, &args, &mut |_| true);
            if equation && !found {
                found = tree.any_generalization(st, &[args[1], args[0]], &mut |_| true);
            }
            if found {
                return;
            }
        }
        if equation && !s {
            self.u.reset_banks(&[n as usize]);
            if self.u.unify(st, args[0], 0, args[1], 0) {
                let (mut names, mut memo) = Default::default();
                let at = |(p, vals): &Premise| {
                    let vals = vals.iter().map(|&t| self.u.resolve_memo(st, t, 0, &mut names, &mut memo));
                    (*p, vals.collect())
                };
                let prem = prem.iter().map(at).collect();
                self.clash(st, prem, needs.clone());
            }
        }
        self.known.entry(lit).or_default().push(self.facts.len() as u32);
        self.push(st, Some(lit), n, prem, needs);
    }

    /// The next fact to take: lightest first, sometimes the oldest.
    fn next(&mut self) -> Option<u32> {
        self.picks += 1;
        let aged = self.picks.is_multiple_of(RATIO + 1);
        loop {
            let old = if aged { self.by_age.pop_front() } else { None };
            let f = old.or_else(|| self.by_weight.pop().map(|Reverse((_, f))| f));
            let f = f.or_else(|| self.by_age.pop_front())?;
            let x = &mut self.facts[f as usize];
            if std::mem::take(&mut x.queued) && x.missing == 0 && !x.dead {
                return Some(f);
            }
        }
    }

    /// Derive facts for the work of a round.
    fn saturate(&mut self, st: &mut Store, bot: TermId, expired: &dyn Fn() -> bool) {
        self.work = 0;
        while self.work < WORK {
            let Some(g) = self.next() else { break };
            self.work += 1;
            if self.picks.is_multiple_of(16) && expired() {
                break;
            }
            self.take(st, bot, g);
        }
        // what left one queue by the other
        if self.by_age.len() > 2 * self.by_weight.len() + 1024 {
            let facts = &self.facts;
            self.by_age.retain(|&f| facts[f as usize].queued);
        }
    }

    fn waiting(&self) -> bool {
        self.facts.len() < MAX_FACTS && !(self.by_weight.is_empty() && self.by_age.is_empty())
    }

    fn usable(&self, f: u32) -> bool {
        let x = &self.facts[f as usize];
        x.missing == 0 && x.taken && !x.dead
    }

    /// Is the fact a selected literal as it stands?
    fn plain(&self, f: u32) -> bool {
        matches!(&self.facts[f as usize].prem[..], [(p, _)] if p & SELECTED != 0)
    }

    /// All inferences of fact `g` with the facts taken so far.
    fn take(&mut self, st: &mut Store, bot: TermId, g: u32) {
        let x = &self.facts[g as usize];
        let (Some(lit), n) = (x.lit, x.nvars) else { return };
        let identity: Box<[TermId]> = (0..n).map(|v| st.var(v)).collect();
        // rewritten by equations found since
        let args = st.atoms[lit.0 as usize].args.clone();
        let (mut memo, mut used) = (FxHashMap::default(), Vec::new());
        let changed = args.iter().any(|&t| self.rewriter.normal(st, t, bot, &mut memo, &mut used) != t);
        if changed && !used.iter().any(|p| p.0 == g) {
            self.facts[g as usize].dead = true;
            let needs = self.facts[g as usize].needs.to_vec();
            self.add(st, bot, lit, vec![(g, identity)], needs);
            return;
        }
        self.facts[g as usize].taken = true;
        let first = !std::mem::replace(&mut self.facts[g as usize].indexed, true);
        let always = self.facts[g as usize].needs.is_empty();
        let pred = st.atoms[lit.0 as usize].pred;
        let sides = self.sides(st, lit.0);
        if first && always {
            self.general.entry((pred, lit.1)).or_insert_with(PDTree::new).insert(st, &args, g);
        }
        if sides.is_none() {
            self.contradictions(st, g, lit, first);
        }
        // superposition into it
        let mut places = Vec::new();
        let mut seen = FxHashSet::default();
        match sides {
            Some([x, y]) => {
                for (s, t) in [(x, y), (y, x)] {
                    if !term_gt(st, t, s) {
                        subterms(st, s, &mut places, &mut seen);
                    }
                }
            }
            None => args.iter().for_each(|&t| subterms(st, t, &mut places, &mut seen)),
        }
        let mut todo: Vec<(u32, u32, u32, TermId)> = Vec::new();
        for p in places {
            let Some(f) = head(st, p) else { continue };
            let fp = fingerprint::fingerprint(st, st.args(p));
            let mut cand = Vec::new();
            if let Some(ix) = self.from.get(&f) {
                ix.unifiable(&fp, &mut cand);
            }
            let equations = cand.iter().map(|&s| self.from_slots[s as usize]);
            todo.extend(equations.map(|(e, k)| (e, k, g, p)));
            if first {
                let slot = self.into_slots.len() as u32;
                self.into_slots.push((g, p));
                self.into.entry(f).or_insert_with(Index::new).insert(&fp, slot);
            }
        }
        // superposition with it
        for k in 0..2 {
            let Some(sides) = sides.filter(|_| lit.1) else { break };
            let (l, r) = (sides[k], sides[1 - k]);
            if term_gt(st, r, l) {
                continue;
            }
            if first && always {
                self.rewriter.add(st, g, n, l, r);
            }
            let Some(f) = head(st, l) else {
                continue; // a variable unifies with every subterm: too many
            };
            let fp = fingerprint::fingerprint(st, st.args(l));
            let mut cand = Vec::new();
            if let Some(ix) = self.into.get(&f) {
                ix.unifiable(&fp, &mut cand);
            }
            let into = cand.iter().map(|&s| self.into_slots[s as usize]);
            todo.extend(into.map(|(t, p)| (g, k as u32, t, p)));
            if first {
                let slot = self.from_slots.len() as u32;
                self.from_slots.push((g, k as u32));
                self.from.entry(f).or_insert_with(Index::new).insert(&fp, slot);
            }
        }
        for (e, k, t, p) in todo {
            self.superpose(st, bot, e, k as usize, t, p);
        }
    }

    /// The facts that contradict `g`, which is not an equation.
    fn contradictions(&mut self, st: &mut Store, g: u32, (a, s): Lit, first: bool) {
        let pred = st.atoms[a as usize].pred;
        let args = st.atoms[a as usize].args.clone();
        let fp = fingerprint::fingerprint(st, &args);
        let mut cand = Vec::new();
        if let Some(ix) = self.atoms.get(&(pred, !s)) {
            ix.unifiable(&fp, &mut cand);
        }
        for f in cand {
            // two selected literals are a conflict, which needs no equality
            if !self.usable(f) || self.plain(f) && self.plain(g) {
                continue;
            }
            self.work += 1;
            let (n, m) = (self.facts[g as usize].nvars, self.facts[f as usize].nvars);
            let Some((b, _)) = self.facts[f as usize].lit else { continue };
            self.u.reset_banks(&[n as usize, m as usize]);
            let bargs = &st.atoms[b as usize].args;
            if !args.iter().zip(bargs.iter()).all(|(&x, &y)| self.u.unify(st, x, 0, y, 1))
                || !self.done_clashes.insert((f.min(g), f.max(g)))
            {
                continue;
            }
            let (mut names, mut memo) = Default::default();
            let prem = vec![
                (g, self.values(st, n, 0, &mut names, &mut memo)),
                (f, self.values(st, m, 1, &mut names, &mut memo)),
            ];
            let needs = union(&self.facts[g as usize].needs, &self.facts[f as usize].needs);
            self.clash(st, prem, needs);
        }
        if first {
            self.atoms.entry((pred, s)).or_insert_with(Index::new).insert(&fp, g);
        }
    }

    /// The variables `0..n` of bank `b` under the unifier.
    fn values(
        &self,
        st: &mut Store,
        n: u32,
        b: u8,
        names: &mut FxHashMap<(u32, u8), u32>,
        memo: &mut FxHashMap<(TermId, u8), TermId>,
    ) -> Box<[TermId]> {
        (0..n)
            .map(|v| {
                let v = st.var(v);
                self.u.resolve_memo(st, v, b, names, memo)
            })
            .collect()
    }

    /// Superposition from side `k` of the equation `e` into the subterm `p`
    /// of fact `t`.
    fn superpose(&mut self, st: &mut Store, bot: TermId, e: u32, k: usize, t: u32, p: TermId) {
        if !self.usable(e) || !self.usable(t) {
            return;
        }
        let (Some((ea, _)), Some((ta, ts))) = (self.facts[e as usize].lit, self.facts[t as usize].lit) else {
            return;
        };
        let Some(sides) = self.sides(st, ea) else { return };
        self.work += 1;
        let (en, tn) = (self.facts[e as usize].nvars, self.facts[t as usize].nvars);
        self.u.reset_banks(&[tn as usize, en as usize]);
        let key = (e << 1 | k as u32, t, p);
        if self.done.contains(&key) || !self.u.unify(st, sides[k], 1, p, 0) {
            return;
        }
        self.done.insert(key);
        let (mut names, mut memo) = Default::default();
        let l = self.u.resolve_memo(st, sides[k], 1, &mut names, &mut memo);
        let r = self.u.resolve_memo(st, sides[1 - k], 1, &mut names, &mut memo);
        if l == r || term_gt(st, r, l) {
            return;
        }
        let y = resolve_atom(st, &self.u, ta, 0, &mut names, &mut memo);
        let info = st.atoms[y as usize].clone();
        let mut rep = FxHashMap::default();
        let args: Vec<TermId> = info.args.iter().map(|&t| replace(st, t, l, r, &mut rep)).collect();
        if info.pred == self.pred {
            // not into the smaller side alone
            let only = |p: usize| args[1 - p] == info.args[1 - p];
            if (0..2).any(|p| only(p) && term_gt(st, info.args[1 - p], info.args[p])) {
                return;
            }
        }
        let prem = vec![
            (t, self.values(st, tn, 0, &mut names, &mut memo)),
            (e, self.values(st, en, 1, &mut names, &mut memo)),
        ];
        let needs = union(&self.facts[t as usize].needs, &self.facts[e as usize].needs);
        let lit = (st.atom(info.pred, args), ts);
        self.add(st, bot, lit, prem, needs);
    }

    /// The selected literals, at their values, that clash `c` starts from.
    fn trace(&mut self, st: &mut Store, bot: TermId, c: u32) -> Option<Trace> {
        if let Some(t) = self.traces.get(&c) {
            return Some(t.clone());
        }
        let mut out = Vec::new();
        let mut seen: FxHashSet<Premise> = FxHashSet::default();
        let mut todo: Vec<Premise> = self.facts[c as usize].prem.to_vec();
        while let Some(p) = todo.pop() {
            if !seen.insert(p.clone()) {
                continue;
            }
            if seen.len() > MAX_TRACE {
                return None;
            }
            let (id, vals) = p;
            if id & SELECTED != 0 {
                out.push((id & !SELECTED, vals));
                continue;
            }
            let env = |v: u32| Some(vals.get(v as usize).copied().unwrap_or(bot));
            let mut memo = FxHashMap::default();
            for (q, pvals) in self.facts[id as usize].prem.iter() {
                todo.push((*q, pvals.iter().map(|&t| st.subst_term(t, &env, &mut memo)).collect()));
            }
        }
        let trace: Trace = out.into();
        for (l, _) in trace.iter() {
            let cs = self.clashes_of.entry(*l).or_default();
            if cs.last() != Some(&c) {
                cs.push(c);
            }
        }
        self.traces.insert(c, trace.clone());
        Some(trace)
    }
}

impl InstGen<'_> {
    /// Look at the literals just selected: switch facts on and off, and
    /// refute the model by equality lemmas, if its literals contradict each
    /// other in logic with equality. With `nofacts`, no fact is ever made.
    pub(super) fn close_model(&mut self) {
        let Some(eq) = &mut self.eq else { return };
        if !self.opts.nofacts {
            eq.update(self.r.st, self.r.bot, &self.lits, self.r.stats.rounds);
        }
        let mut ground = std::mem::take(&mut eq.ground);
        ground.sort_unstable();
        ground.dedup();
        let cores = eq.conflicts.find(self.r.st, eq.pred, &ground);
        eq.nlemmas += cores.len();
        eq.refuted = !cores.is_empty();
        for core in cores {
            self.r.add_lemma(core.into_iter().map(|(a, s)| (a, !s)).collect());
        }
    }

    /// Superposition among the selected literals: is there something new,
    /// or more to do? With `nofacts` there is none: only a model refuted
    /// by equality lemmas asks for another round.
    pub(super) fn superposition(&mut self, batch: usize) -> bool {
        if self.opts.nofacts {
            return self.eq.as_ref().is_some_and(|eq| eq.refuted);
        }
        let limit = CLASHES.min(1 + batch / PER_CLASH);
        let Some(mut eq) = self.eq.take() else { return false };
        let (bot, config) = (self.r.bot, self.r.config);
        eq.saturate(self.r.st, bot, &|| config.expired());
        let mut new = false;
        let mut n = 0;
        while n < limit && !config.expired() {
            let Some(Reverse((_, c))) = eq.clashes.pop() else { break };
            eq.facts[c as usize].queued = false;
            if eq.facts[c as usize].missing == 0 {
                match eq.trace(self.r.st, bot, c) {
                    Some(trace) => {
                        n += 1;
                        new |= self.resolve_clash(eq.pred, &trace);
                    }
                    None => eq.untraced += 1,
                }
            }
        }
        let more = eq.refuted || eq.waiting() || !eq.clashes.is_empty();
        self.eq = Some(eq);
        new || more
    }

    /// Add the instances that a clash asks for, and its equality lemma.
    fn resolve_clash(&mut self, pred: SymId, trace: &[(u32, Box<[TermId]>)]) -> bool {
        let size = (self.r.instances(), self.insts.len(), self.r.lemmas());
        let bot = self.r.bot;
        let mut lits: Vec<Lit> = Vec::new();
        for (l, vals) in trace {
            let (atom, val) = (self.lits[*l as usize].atom, self.lits[*l as usize].val);
            let mut memo = FxHashMap::default();
            let vals0: Vec<TermId> =
                vals.iter().map(|&t| self.r.st.subst_term(t, &|_| Some(bot), &mut memo)).collect();
            let a =
                self.r.st.subst_atom(atom, &|v| vals0.get(v as usize).copied(), &mut FxHashMap::default());
            if !lits.contains(&(a, val)) {
                lits.push((a, val));
            }
            if self.lits[*l as usize].stamp != self.r.stats.rounds {
                continue;
            }
            for (i, k) in self.lits[*l as usize].owners.clone() {
                if let Some(key) = self.specialize_at(i as usize, k as usize, vals) {
                    self.add_inst(key, self.insts[i as usize].depth + 1);
                }
            }
        }
        if let Some(core) = euf::core(self.r.st, pred, &lits) {
            self.r.add_lemma(core.into_iter().map(|(a, s)| (a, !s)).collect());
        } else {
            eprintln!("% a clash is no contradiction (a bug)");
        }
        (self.r.instances(), self.insts.len(), self.r.lemmas()) != size
    }
}
