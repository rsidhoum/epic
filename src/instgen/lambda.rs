//! Lambda terms as witnesses (`lam`), in higher-order problems.
//!
//! The translation defines lambda terms, `holds(ap(lamK(y),x)) <=> B`, and
//! the connectives inside terms (`crate::hol`). Those definitions are not
//! searched like other formulas. A closed atom that they define gets its
//! definition at once, by the critical formulas that instantiate it; where
//! the model selects such an atom, it selects the literals of `B` that
//! justify its value.
//!
//! An atom `holds(ap(F,t))` whose `F` is still a variable unifies with
//! everything. When the model selects one, `F` gets candidates instead: the
//! lambda terms of its type, of which the problem has a few shapes
//! (`crate::hol`), over variables that further conflicts instantiate. The
//! model says which are worth trying: first those whose body has a literal
//! in conflict with the model.

use super::InstGen;
use super::conflict::Pending;
use super::shape::Shape;
use crate::hol::{Applied, Head, Heads, Sorts, TEMPLATES};
use crate::problem::Problem;
use crate::refutation::chain;
use crate::store::{AtomId, FNode, Store, TermId};
use crate::translate;
use crate::unify::Unifier;
use rustc_hash::{FxHashMap, FxHashSet};

/// The most atoms given their definitions in a round.
const MAX_UNFOLD: usize = 4096;

/// A pending conflict whose partner is at least this is with a definition.
pub(super) const GUESS: u32 = 1 << 31;

/// What a candidate costs that the model does not ask for, and one that is
/// a variable applied to arguments again.
const UNASKED: u32 = 12;
const FLEXIBLE: u32 = 6;

struct Definition {
    /// The epsilon terms of its variables.
    own: Vec<(u32, TermId)>,
    /// The atom it defines, over the variables `0..n`, and which of them
    /// each of its arguments is.
    head: AtomId,
    n: u32,
    order: Vec<u32>,
    /// What it is defined as.
    shape: Shape,
    occ: Vec<AtomId>,
    /// A lambda term that the problem does not have.
    template: bool,
}

pub(super) struct Lambdas {
    heads: Heads,
    defs: Vec<Definition>,
    by_head: FxHashMap<Applied, u32>,
    /// Their input formulas, and the epsilon types of their variables.
    pub(super) inputs: FxHashSet<usize>,
    pub(super) quiet: FxHashSet<u32>,
    /// Closed atoms to unfold.
    queue: Vec<AtomId>,
    /// The atoms that a defined atom stands for.
    unfolded: FxHashMap<AtomId, Vec<AtomId>>,
    pub(super) guesses: usize,
    pub(super) unfoldings: usize,
}

impl Lambdas {
    pub(super) fn new(st: &mut Store, problem: &Problem, sorts: &Sorts, heads: &[Option<Head>]) -> Self {
        let mut me = Lambdas {
            heads: Heads::new(st, sorts),
            defs: Vec::new(),
            by_head: FxHashMap::default(),
            inputs: FxHashSet::default(),
            quiet: FxHashSet::default(),
            queue: Vec::new(),
            unfolded: FxHashMap::default(),
            guesses: 0,
            unfoldings: 0,
        };
        for (i, h) in heads.iter().enumerate() {
            if h.is_some() {
                me.define(st, problem, sorts, i);
            }
        }
        me
    }

    fn define(&mut self, st: &mut Store, problem: &Problem, sorts: &Sorts, input: usize) -> Option<()> {
        let s = &problem.statements[problem.inputs[input].sources[0]];
        let (own, open) = translate::open(st, s, Some(sorts)).ok()?;
        if own.is_empty() {
            return None;
        }
        let map: FxHashMap<u32, TermId> =
            own.iter().enumerate().map(|(i, &(v, _))| (v, st.var(i as u32))).collect();
        let env = |v: u32| map.get(&v).copied();
        let f = st.subst_form(open, &env, &mut FxHashMap::default(), &mut FxHashMap::default());
        let (head, body) = match st.forms[f as usize].clone() {
            FNode::Iff(a, b) => (a, b),
            FNode::Not(a) => (a, Store::FALSE),
            _ => (f, Store::TRUE),
        };
        let FNode::Atom(head) = st.forms[head as usize] else { return None };
        let key = self.heads.atom(st, head)?;
        let order: Option<Vec<u32>> =
            self.heads.arguments(st, head).into_iter().map(|t| st.is_var(t)).collect();
        let order = order.filter(|o| o.len() == own.len())?;
        let mut occ = Vec::new();
        let shape = Shape::new(st, body, &mut occ);
        // the epsilon terms at all values of the outer variables
        self.quiet.extend(own.iter().filter_map(|&(_, e)| st.eps_type(e)));
        self.inputs.insert(input);
        self.by_head.insert(key, self.defs.len() as u32);
        let n = own.len() as u32;
        self.defs.push(Definition { own, head, n, order, shape, occ, template: &*s.file == TEMPLATES });
        Some(())
    }

    pub(super) fn flexible(&self, st: &Store, a: AtomId) -> bool {
        self.heads.flexible(st, a)
    }

    fn definition(&self, st: &Store, a: AtomId) -> Option<u32> {
        self.by_head.get(&self.heads.atom(st, a)?).copied()
    }

    /// The values of the variables of definition `d` in an atom it defines.
    fn values(&self, st: &Store, d: u32, a: AtomId) -> Vec<TermId> {
        let order = &self.defs[d as usize].order;
        let mut vals = vec![0; order.len()];
        for (t, &v) in self.heads.arguments(st, a).into_iter().zip(order) {
            vals[v as usize] = t;
        }
        vals
    }

    /// The atoms that `a`, which definition `d` defines, stands for.
    fn unfold(&mut self, st: &mut Store, d: u32, a: AtomId) -> Vec<AtomId> {
        if let Some(atoms) = self.unfolded.get(&a) {
            return atoms.clone();
        }
        let vals = self.values(st, d, a);
        let mut memo = FxHashMap::default();
        let env = |v: u32| vals.get(v as usize).copied();
        let atoms: Vec<AtomId> =
            self.defs[d as usize].occ.iter().map(|&b| st.subst_atom(b, &env, &mut memo)).collect();
        self.unfolded.insert(a, atoms.clone());
        atoms
    }

    /// Note the closed atoms new to the SAT problem that are defined.
    pub(super) fn note(&mut self, st: &Store, atoms: &[AtomId]) {
        for &a in atoms {
            if self.definition(st, a).is_some() {
                self.queue.push(a);
            }
        }
    }
}

impl InstGen<'_> {
    /// Is `k` the epsilon type of a variable of a definition?
    pub(super) fn quiet(&self, k: u32) -> bool {
        self.lambdas.as_ref().is_some_and(|l| l.quiet.contains(&k))
    }

    /// Give the defined atoms of the SAT problem their definitions.
    pub(super) fn unfold_atoms(&mut self) {
        for _ in 0..MAX_UNFOLD {
            let Some(l) = &mut self.lambdas else { return };
            let Some(a) = l.queue.pop() else { return };
            let Some(d) = l.definition(self.r.st, a) else { continue };
            let vals = l.values(self.r.st, d, a);
            let own = l.defs[d as usize].own.clone();
            l.unfoldings += 1;
            let map: FxHashMap<u32, TermId> = own.iter().zip(vals).map(|(&(v, _), t)| (v, t)).collect();
            for pair in chain(self.r.st, &own, &map) {
                self.add_critical(pair);
            }
        }
    }

    /// Select the literals that justify a defined atom, of value `val`:
    /// `false` if there are none, or if it is to be selected too.
    pub(super) fn select_unfolded(
        &mut self,
        (atom, val): (AtomId, bool),
        ground: AtomId,
        owner: Option<(u32, u32)>,
        sel: &mut Vec<u32>,
    ) -> bool {
        let Some(l) = &mut self.lambdas else { return false };
        let Some(d) = l.definition(self.r.st, atom) else { return false };
        let pats = l.unfold(self.r.st, d, atom);
        let gnd = l.unfold(self.r.st, d, ground);
        if !gnd.iter().all(|&a| self.r.has_atom(a)) {
            return false;
        }
        let vals: Vec<bool> = gnd.iter().map(|&a| self.r.atom_value(a)).collect();
        let def = &l.defs[d as usize];
        if def.shape.eval(&vals) != val {
            return false;
        }
        let template = def.template;
        let open: Vec<bool> = pats.iter().map(|&a| !self.r.st.atoms[a as usize].ground).collect();
        let mut just = def.shape.justify(&vals, &open);
        just.sort_unstable();
        just.dedup();
        for (k, v) in just {
            self.select((pats[k as usize], v), gnd[k as usize], owner, sel);
        }
        template
    }

    /// The candidates for the variable that literal `a` applies, as pending
    /// conflicts.
    pub(super) fn guess(&mut self, a: usize) {
        let Some(l) = &self.lambdas else { return };
        let (atom, val, nvars) = (self.lits[a].atom, self.lits[a].val, self.lits[a].nvars);
        if !self.lits[a].flexible {
            return;
        }
        let arg = self.r.st.atoms[atom as usize].args[0];
        let mut found = Vec::new();
        for (d, def) in l.defs.iter().enumerate() {
            let mut u = Unifier::new(nvars as usize, def.n as usize);
            let head = self.r.st.atoms[def.head as usize].args[0];
            if !u.unify(self.r.st, arg, 0, head, 1) {
                continue;
            }
            if let Shape::Const(b) = def.shape
                && b == val
            {
                continue; // it agrees with the model
            }
            found.push((d, u));
        }
        for (d, u) in found {
            let cost = self.guess_cost(d, &u);
            let cost = cost.saturating_add(self.atom_cost(atom));
            for k in 0..self.lits[a].owners.len() {
                let (inst, variant) = self.lits[a].owners[k];
                self.push_pending(Pending { inst, variant, lit: a as u32, partner: GUESS + d as u32 }, cost);
            }
        }
    }

    /// What definition `d`, unified by `u` (its variables in bank 1), costs
    /// as a candidate.
    fn guess_cost(&mut self, d: usize, u: &Unifier) -> u32 {
        let Some(l) = &self.lambdas else { return 0 };
        let occ = l.defs[d].occ.clone();
        let round = self.r.stats.rounds;
        let (mut cost, mut asked) = (0, occ.is_empty());
        for a in occ {
            let mut names = FxHashMap::default();
            let args = self.r.st.atoms[a as usize].args.clone();
            let args: Vec<TermId> = args.iter().map(|&t| u.resolve(self.r.st, t, 1, &mut names)).collect();
            let pred = self.r.st.atoms[a as usize].pred;
            let b = self.r.st.atom(pred, args);
            let Some(l) = &self.lambdas else { return 0 };
            if l.heads.flexible(self.r.st, b) {
                cost += FLEXIBLE;
                asked = true;
                continue;
            }
            cost += 1;
            let args = &self.r.st.atoms[b as usize].args;
            let fp = crate::index::fingerprint::fingerprint(self.r.st, args);
            for sign in [false, true] {
                if let (Some(index), false) = (self.lit_index.get(&(pred, sign)), asked) {
                    let mut cands = Vec::new();
                    index.unifiable(&fp, &mut cands);
                    asked |= cands.iter().any(|&c| self.lits[c as usize].stamp == round);
                }
            }
        }
        cost + if asked { 0 } else { UNASKED }
    }

    /// The instance that a candidate asks for, if it is new.
    pub(super) fn resolve_guess(&mut self, p: Pending) -> Option<super::schema::Key> {
        let l = self.lambdas.as_mut()?;
        let def = &l.defs[(p.partner - GUESS) as usize];
        let lit = &self.lits[p.lit as usize];
        let mut u = Unifier::new(lit.nvars as usize, def.n as usize);
        let (x, y) = (self.r.st.atoms[lit.atom as usize].args[0], self.r.st.atoms[def.head as usize].args[0]);
        if !u.unify(self.r.st, x, 0, y, 1) {
            return None;
        }
        l.guesses += 1;
        self.specialize(p.inst as usize, p.variant as usize, &u, 0)
    }
}
