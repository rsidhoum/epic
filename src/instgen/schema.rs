//! Schemas: the quantifier blocks headed by epsilon terms, their instances,
//! and the variants of an instance that the model chooses between.

use super::InstGen;
use super::shape::Shape;
use crate::refutation::Pair;
use crate::store::{AtomId, FId, FNode, Store, TermId, TermNode};
use crate::unify::Unifier;
use rustc_hash::{FxHashMap, FxHashSet};

/// An instance of a schema (by number): the values of its variables.
pub(super) type Key = (u32, Vec<TermId>);

pub(super) struct TypeInfo {
    pub(super) shape: Shape,
    /// Canonical (open) atom of each occurrence.
    pub(super) occ: Vec<AtomId>,
    /// Nested epsilon terms of the canonical body that occur only inside
    /// their own instantiated body `B(n)`: when such a term is active, the
    /// matrix holds for every value in its place. (With parameters one
    /// per occurrence, a schema asks `liftable_in` for those of its term.)
    pub(super) liftable: FxHashSet<TermId>,
    /// All nested epsilon terms of the body that depend on `X0` and may
    /// need instances.
    pub(super) nested: Vec<TermId>,
}

/// A closed epsilon term that may need critical instances: it is active
/// when its body, at itself, is false.
pub(super) struct Act {
    pub(super) term: TermId,
    pub(super) ty: u32,
    pub(super) has_schema: bool,
    /// Closed atoms of `A(e)`, per occurrence.
    pub(super) ground: Vec<AtomId>,
    /// Those that mention `e`. While `e` is active it is the generic
    /// element of a universal quantifier, and these atoms say nothing that
    /// the instances of its schema do not say.
    pub(super) own: Vec<AtomId>,
}

/// A closed epsilon term that may need critical instances, with the block
/// of quantifiers it heads.
pub(super) struct Schema {
    pub(super) ty: u32,
    pub(super) act: u32,
    /// A unit input formula: its instances hold in every model.
    pub(super) unit: bool,
    /// Atoms over the variables `V0..Vn`, per occurrence.
    pub(super) pat: Vec<AtomId>,
    /// `templates[i]` is the epsilon term that `Vi` is a witness for, over
    /// the variables `V0..V(i-1)`; `templates[0]` is the root term.
    pub(super) templates: Vec<TermId>,
}

/// An instance of a schema: `theta[i]` is the value of `Vi`, over the
/// variables `Z0..`, numbered in order of first occurrence. No `Vi` is bound
/// to the nested epsilon term it generalizes (see `relift`).
pub(super) struct Inst {
    pub(super) schema: u32,
    pub(super) theta: Vec<TermId>,
    pub(super) variants: Vec<Variant>,
    /// The variant used last.
    pub(super) last: usize,
    /// The instances it was made from, back to the most general one.
    pub(super) depth: u32,
}

/// An instance in which the variables of `mask` are put back to their
/// nested epsilon terms.
pub(super) struct Variant {
    pub(super) mask: u64,
    /// The closed epsilon term that each variable is a witness for.
    pub(super) nested: Vec<TermId>,
    pub(super) theta: Vec<TermId>,
    /// Atoms under `theta`, per occurrence.
    pub(super) pats: Vec<AtomId>,
    /// The same atoms grounded with `bot`.
    pub(super) gnd: Vec<AtomId>,
    pub(super) open: Vec<bool>,
}

impl InstGen<'_> {
    pub(super) fn register_term(&mut self, t: TermId) {
        if !self.seen_terms.insert(t) {
            return;
        }
        let args: Vec<TermId> = self.r.st.args(t).to_vec();
        for a in args {
            self.register_term(a);
        }
        if let Some(k) = self.r.st.eps_type(t)
            && self.r.st.type_needs_instances(k)
            && !self.quiet(k)
        {
            // the terms of the input and the roots of blocks get their
            // activity tracked here; other terms when an instance or a
            // variant needs it
            if self.initial || self.all_tracked {
                self.ensure_act(t);
            }
            // types that the input does not have are no roots
            let root = self.root_type.get(k as usize).copied().unwrap_or(false);
            if !self.default_chain.contains(&t) && (self.initial || root) {
                let act = self.ensure_act(t);
                self.add_schema(t, k, act);
            }
        }
    }

    pub(super) fn type_info(&mut self, k: u32) {
        if self.type_info.contains_key(&k) {
            return;
        }
        let body = self.r.st.types[k as usize].body;
        let mut occ = Vec::new();
        let shape = Shape::new(self.r.st, body, &mut occ);
        // nested epsilon terms that depend on X0
        let mut nested: Vec<TermId> = Vec::new();
        let mut seen = FxHashSet::default();
        let mut todo: Vec<TermId> =
            occ.iter().flat_map(|&a| self.r.st.atoms[a as usize].args.to_vec()).collect();
        while let Some(t) = todo.pop() {
            if self.r.st.is_ground(t) || !seen.insert(t) {
                continue;
            }
            todo.extend(self.r.st.args(t).iter().copied());
            if self.r.st.needs_instances(t) && self.r.st.has_var(t, 0) {
                nested.push(t);
            }
        }
        let liftable = nested.iter().copied().filter(|&n| liftable(self.r.st, body, n)).collect();
        self.type_info.insert(k, TypeInfo { shape, occ, liftable, nested });
    }

    /// The nested terms of the canonical body of type `k` that are liftable
    /// in the body of the closed term `e` of that type. With one parameter
    /// per occurrence, the canonical body does not say which parameters of
    /// `e` are the same term, and a nested term then seems to occur
    /// outside its own body: in `! [Z,W] : r(a,Z,W)`, the term of `W` is
    /// `eps w. ~ r(X2,X0,w)`, in the body `~ r(X1,X0,..)` of the term of
    /// `Z`. So the question is asked of the body at the parameters of `e`,
    /// where both are `a`.
    fn liftable_in(&mut self, e: TermId, k: u32) -> FxHashSet<TermId> {
        let info = &self.type_info[&k];
        if !self.r.st.per_occurrence || info.nested.is_empty() {
            return info.liftable.clone();
        }
        let nested = info.nested.clone();
        let st = &mut *self.r.st;
        let params: Vec<TermId> = st.args(e).to_vec();
        let env = |v: u32| if v == 0 { None } else { params.get(v as usize - 1).copied() };
        let mut memo = FxHashMap::default();
        let body = st.subst_form(st.types[k as usize].body, &env, &mut memo, &mut FxHashMap::default());
        let mut out = FxHashSet::default();
        for n in nested {
            let at = st.subst_term(n, &env, &mut memo);
            if liftable(st, body, at) {
                out.insert(n);
            }
        }
        out
    }

    /// The activity record of a closed epsilon term.
    pub(super) fn ensure_act(&mut self, e: TermId) -> u32 {
        if let Some(&i) = self.act_of.get(&e) {
            return i;
        }
        let k = self.r.st.eps_type(e).expect("not an epsilon term");
        self.add_act(e, k)
    }

    pub(super) fn add_act(&mut self, e: TermId, k: u32) -> u32 {
        self.type_info(k);
        let occ = self.type_info[&k].occ.clone();
        let params: Vec<TermId> = self.r.st.args(e).to_vec();
        let genv = |v: u32| if v == 0 { Some(e) } else { params.get(v as usize - 1).copied() };
        let mut memo = FxHashMap::default();
        let ground: Vec<AtomId> = occ.iter().map(|&a| self.r.st.subst_atom(a, &genv, &mut memo)).collect();
        let mut own: Vec<AtomId> = ground
            .iter()
            .copied()
            .filter(|&a| self.r.st.atoms[a as usize].args.iter().any(|&t| self.r.st.has_subterm(t, e)))
            .collect();
        own.sort_unstable();
        own.dedup();
        self.act_of.insert(e, self.acts.len() as u32);
        self.acts.push(Act { term: e, ty: k, has_schema: false, ground, own });
        self.acts.len() as u32 - 1
    }

    pub(super) fn add_schema(&mut self, e: TermId, k: u32, act: u32) {
        let occ = self.type_info[&k].occ.clone();
        let liftable = self.liftable_in(e, k);
        let params: Vec<TermId> = self.r.st.args(e).to_vec();
        // pattern atoms
        let mut templates = vec![e];
        let mut pmemo = FxHashMap::default();
        let mut pat = Vec::with_capacity(occ.len());
        for &a in &occ {
            let pred = self.r.st.atoms[a as usize].pred;
            let args = self.r.st.atoms[a as usize].args.clone();
            let new: Vec<TermId> = args
                .iter()
                .map(|&t| pattern_term(self.r.st, t, &params, &liftable, &mut templates, &mut pmemo))
                .collect();
            pat.push(self.r.st.atom(pred, new));
        }
        let n = templates.len() as u32;
        // the nested terms at the root are generic elements, not roots
        let mut defaults: Vec<TermId> = vec![e];
        let mut dmemo = FxHashMap::default();
        for &template in &templates[1..] {
            let d = {
                let denv = |x: u32| defaults.get(x as usize).copied();
                self.r.st.subst_term(template, &denv, &mut dmemo)
            };
            defaults.push(d);
            self.default_chain.insert(d);
        }
        self.acts[act as usize].has_schema = true;
        let unit = match (&self.eq, &self.acts[act as usize].ground[..]) {
            (Some(eq), &[a]) => {
                let val = !self.type_info[&k].shape.eval(&[true]);
                eq.is_unit((a, val))
            }
            _ => false,
        };
        self.schemas.push(Schema { ty: k, act, unit, pat, templates });
        // the most general instance
        let theta: Vec<TermId> = (0..n).map(|i| self.r.st.var(i)).collect();
        self.add_inst((self.schemas.len() as u32 - 1, theta), 0);
    }

    /// The variant of `theta` in which the variables of `mask` stand for
    /// their nested epsilon terms, and the critical instances of its
    /// grounding.
    pub(super) fn build_variant(
        &mut self,
        si: u32,
        theta: &[TermId],
        mask: u64,
        active: Option<&[bool]>,
    ) -> (Variant, Vec<Pair>) {
        let mut mask = mask;
        let templates = self.schemas[si as usize].templates.clone();
        let pat = self.schemas[si as usize].pat.clone();
        let bot = self.r.bot;
        let n = templates.len();
        let mut te: Vec<TermId> = Vec::with_capacity(n);
        let mut vals: Vec<TermId> = Vec::with_capacity(n);
        let mut nested: Vec<TermId> = Vec::with_capacity(n);
        let mut chain = Vec::new();
        let (mut tm, mut vm, mut bm) = (FxHashMap::default(), FxHashMap::default(), FxHashMap::default());
        // with `gts`: the sort of each variable of the instance, from the
        // place where it stands (`Vi` is a witness for `templates[i]`, so
        // it has the sort of its value); each is grounded with the term of
        // its sort
        let mut zs: FxHashMap<u32, u32> = FxHashMap::default();
        if let Some((sorts, _)) = &self.sorted {
            for (&t, &template) in theta.iter().zip(&templates) {
                sorts.vars_of(self.r.st, t, sorts.of_term(self.r.st, template), &mut zs);
            }
        }
        let bots = self.sorted.as_ref().map(|s| &s.1);
        for v in 0..n {
            let nv = {
                let venv = |x: u32| vals.get(x as usize).copied();
                self.r.st.subst_term(templates[v], &venv, &mut vm)
            };
            if let (Some(act), true) = (active, v > 0) {
                // a nested term that is not active is a witness: put it back
                if !self.is_active(nv, act) {
                    mask |= 1 << v;
                }
            }
            if mask >> v & 1 == 1 {
                let d = {
                    let tenv = |x: u32| te.get(x as usize).copied();
                    self.r.st.subst_term(templates[v], &tenv, &mut tm)
                };
                te.push(d);
                vals.push(nv);
            } else {
                let benv = |z: u32| Some(bots.and_then(|b| Some(b[*zs.get(&z)? as usize])).unwrap_or(bot));
                let val = self.r.st.subst_term(theta[v], &benv, &mut bm);
                te.push(theta[v]);
                vals.push(val);
                if nv != val {
                    chain.push((nv, val));
                }
            }
            nested.push(nv);
        }
        for &nv in &nested[1..] {
            if self.r.st.needs_instances(nv) {
                self.ensure_act(nv);
            }
        }
        let tenv = |x: u32| te.get(x as usize).copied();
        let venv = |x: u32| vals.get(x as usize).copied();
        let pats: Vec<AtomId> = pat.iter().map(|&a| self.r.st.subst_atom(a, &tenv, &mut tm)).collect();
        let gnd: Vec<AtomId> = pat.iter().map(|&a| self.r.st.subst_atom(a, &venv, &mut vm)).collect();
        let open: Vec<bool> = pats.iter().map(|&a| !self.r.st.atoms[a as usize].ground).collect();
        (Variant { mask, nested, theta: te, pats, gnd, open }, chain)
    }

    /// Add an instance of a schema, and its grounding to the SAT problem;
    /// `depth`: see `Inst::depth`.
    pub(super) fn add_inst(&mut self, key: Key, depth: u32) {
        if self.inst_keys.contains(&key) {
            return;
        }
        self.inst_keys.insert(key.clone());
        let (si, theta) = key;
        let (variant, chain) = self.build_variant(si, &theta, 0, None);
        if chain.iter().any(|&(_, t)| self.r.st.terms[t as usize].weight > self.opts.max_weight) {
            self.stats.heavy += 1;
            return;
        }
        if let Some(mut subs) = self.subsumers.take() {
            // the most general instances are always added
            let clause = self.clause_of(si, &variant.pats);
            let left_out = match &clause {
                Some(c) if depth > 0 && self.tautology(c) => Some(&mut self.stats.tautologies),
                Some(c) if depth > 0 && subs.subsumed(self.r.st, c) => Some(&mut self.stats.subsumed),
                _ => None,
            };
            if let Some(count) = left_out {
                *count += 1;
                self.subsumers = Some(subs);
                return;
            }
            subs.add(self.r.st, clause);
            self.subsumers = Some(subs);
        }
        self.insts.push(Inst { schema: si, theta, variants: vec![variant], last: 0, depth });
        for pair in chain {
            self.add_critical(pair);
        }
    }

    pub(super) fn is_active(&self, t: TermId, active: &[bool]) -> bool {
        self.act_of.get(&t).is_some_and(|&s| active.get(s as usize).copied().unwrap_or(false))
    }

    /// Does the treatment of every variable in `v` agree with the model?
    pub(super) fn fits(&self, v: &Variant, active: &[bool]) -> bool {
        (1..v.nested.len()).all(|i| self.is_active(v.nested[i], active) != (v.mask >> i & 1 == 1))
    }

    /// The variant of instance `i` that fits the model.
    pub(super) fn variant(&mut self, i: usize, active: &[bool]) -> usize {
        let last = self.insts[i].last;
        if self.fits(&self.insts[i].variants[last], active) {
            return last;
        }
        let (si, theta) = (self.insts[i].schema, self.insts[i].theta.clone());
        let (v, chain) = self.build_variant(si, &theta, 0, Some(active));
        let k = match self.insts[i].variants.iter().position(|x| x.mask == v.mask) {
            Some(k) => k,
            None => {
                self.insts[i].variants.push(v);
                for pair in chain {
                    self.add_critical(pair);
                }
                self.insts[i].variants.len() - 1
            }
        };
        self.insts[i].last = k;
        k
    }

    /// Generalize again every variable that is bound to exactly the nested
    /// epsilon term it stands for, and renumber the variables.
    pub(super) fn relift(&mut self, si: u32, theta: Vec<TermId>) -> Vec<TermId> {
        let templates = self.schemas[si as usize].templates.clone();
        let mut next = 0;
        for &t in &theta {
            self.r.st.max_var(t, &mut next);
        }
        let mut memo = FxHashMap::default();
        let mut out = theta.clone();
        let mut changed = false;
        for v in 1..theta.len() {
            let tenv = |x: u32| theta.get(x as usize).copied();
            if self.r.st.subst_term(templates[v], &tenv, &mut memo) == theta[v] {
                out[v] = self.r.st.var(next);
                next += 1;
                changed = true;
            }
        }
        if !changed {
            return out;
        }
        let u = Unifier::new(0, 0);
        let mut names = FxHashMap::default();
        out.iter().map(|&t| u.resolve(self.r.st, t, 0, &mut names)).collect()
    }
}

/// The epsilon types of the epsilon terms of `f`, and of those in their
/// bodies.
pub(super) fn types_of(st: &Store, f: FId, out: &mut FxHashSet<u32>) {
    fn term(st: &Store, t: TermId, out: &mut FxHashSet<u32>) {
        if let Some(k) = st.eps_type(t)
            && out.insert(k)
        {
            types_of(st, st.types[k as usize].body, out);
        }
        st.args(t).iter().for_each(|&x| term(st, x, out));
    }
    match &st.forms[f as usize] {
        FNode::True | FNode::False => {}
        FNode::Atom(a) => st.atoms[*a as usize].args.iter().for_each(|&t| term(st, t, out)),
        FNode::Not(a) => types_of(st, *a, out),
        FNode::And(xs) | FNode::Or(xs) => xs.iter().for_each(|&x| types_of(st, x, out)),
        FNode::Imp(a, b) | FNode::Iff(a, b) => {
            types_of(st, *a, out);
            types_of(st, *b, out);
        }
    }
}

/// Does the epsilon term `n`, nested in the body `body`, occur there only
/// inside its own body at itself?
fn liftable(st: &mut Store, body: FId, n: TermId) -> bool {
    let mut own = st.instantiate_body(n, n);
    while let FNode::Not(a) = st.forms[own as usize] {
        own = a;
    }
    !occurs_outside(st, body, n, own)
}

/// Does `n` occur in `f` outside the subformula `own`?
fn occurs_outside(st: &Store, f: FId, n: TermId, own: FId) -> bool {
    if f == own {
        return false;
    }
    match &st.forms[f as usize] {
        FNode::True | FNode::False => false,
        FNode::Atom(a) => st.atoms[*a as usize].args.iter().any(|&t| st.has_subterm(t, n)),
        FNode::Not(a) => occurs_outside(st, *a, n, own),
        FNode::And(xs) | FNode::Or(xs) => xs.iter().any(|&x| occurs_outside(st, x, n, own)),
        FNode::Imp(a, b) | FNode::Iff(a, b) => {
            occurs_outside(st, *a, n, own) || occurs_outside(st, *b, n, own)
        }
    }
}

/// Pattern of a canonical body term for a schema with parameters `params`:
/// `X0` becomes `V0`, parameters are filled in, and a nested epsilon term
/// (of a type that may need instances) that still depends on pattern
/// variables becomes a pattern variable of its own.
fn pattern_term(
    st: &mut Store,
    t: TermId,
    params: &[TermId],
    liftable: &FxHashSet<TermId>,
    templates: &mut Vec<TermId>,
    memo: &mut FxHashMap<TermId, TermId>,
) -> TermId {
    if st.is_ground(t) {
        return t;
    }
    if let Some(&r) = memo.get(&t) {
        return r;
    }
    let r = match st.terms[t as usize].node.clone() {
        TermNode::Var(0) => st.var(0),
        TermNode::Var(v) => params[v as usize - 1],
        TermNode::App(f, args) => {
            let new: Vec<TermId> =
                args.iter().map(|&a| pattern_term(st, a, params, liftable, templates, memo)).collect();
            let app = st.app(f, new);
            let nested_gamma = !st.is_ground(app) && liftable.contains(&t);
            if nested_gamma {
                let i = match templates.iter().position(|&x| x == app) {
                    Some(i) => i,
                    None if templates.len() < 64 => {
                        templates.push(app);
                        templates.len() - 1
                    }
                    None => usize::MAX,
                };
                if i == usize::MAX { app } else { st.var(i as u32) }
            } else {
                app
            }
        }
    };
    memo.insert(t, r);
    r
}
