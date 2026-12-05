//! Conflict-driven critical-instance search (instantiation-based, in the
//! style of Inst-Gen, but over epsilon terms).
//!
//! The SAT problem holds the translated refutation set and the critical
//! instances found so far. Given a propositional model M, a closed epsilon
//! term `e = eps x. A` is *active* when `A(e)` is false in M: then every
//! critical instance `A(t) => A(e)` demands `~A(t)`, so M relies on
//! `forall x. ~A(x)`.
//!
//! Each such term is the root of a *schema*: the atoms of `A`, where `x`
//! becomes the variable `V0` and every nested epsilon term that depends on
//! the variables and may itself need instances becomes a further variable.
//!
//! An *instance* of a schema is a substitution of its variables by terms
//! that may still contain variables. Every instance is represented in the
//! SAT problem by its grounding with the designated closed term `bot`, as a
//! chain of critical formulas. Whether a nested epsilon term currently acts
//! as a universal quantifier (it is active, so its variable is kept) or as a
//! witness (it is not, so the variable is put back to the nested term)
//! depends on M: this gives the *variants* of an instance.
//!
//! For the current variant of an instance of an active schema we *select*
//! literals that justify its matrix in M; so we do for the input formulas
//! and for the bodies of the terms that are not active (those are
//! witnesses). A *conflict* is a pair of selected literals of opposite sign
//! that unify, and asks for a more specific instance. Which literals unify
//! is computed once, when a literal is first met. Each round looks only at
//! literals that are newly selected (or selected by a new instance), and
//! each (instance, literal, partner) triple is recorded once, as a pending
//! conflict in a pool. The pool is consumed in batches, alternately the
//! cheapest and the oldest pending conflict, and a pending conflict is only
//! turned into an instance when it is taken.
//!
//! Without conflicts the search would give up. Before it does, it gives a
//! schema to the active terms that no instance looks after, and tracks the
//! activity of every term (normally only roots of blocks, nested terms of
//! instances and targets of critical instances are tracked); only when that
//! changes nothing is the search saturated.

use crate::cnf::Encoder;
use crate::ground::{GStatus, Ground};
use crate::store::{AtomId, FId, FNode, Store, SymKind, TermId, TermNode};
use crate::translate::Input;
use crate::resolution::{DagParent, LemmaParent, Prover, ResStats, Status};
use crate::translate::Lifted;
use crate::unify::Unifier;
use rustc_hash::{FxHashMap, FxHashSet};
use std::time::Instant;

pub struct Options {
    pub batch: usize,
    pub deadline: Option<Instant>,
    pub certify: bool,
    /// Before the check, reduce the instances to a small core, for a
    /// printed proof (else every instance goes to the check).
    pub core: bool,
    pub max_weight: u32,
    pub trace: bool,
    /// Cheapest candidates taken per oldest candidate.
    pub age_ratio: usize,
    /// Expand queued literals cheapest first (alternating with the oldest
    /// as for candidates), instead of in the order they were selected.
    pub cost_queue: bool,
    /// Learn lemmas from conflicts (see `learn`): the most atom
    /// occurrences in a learned lemma (0: none).
    pub learn: usize,
    /// Find the critical instances by resolution instead (see
    /// `resolution`); the heaviest clause kept.
    pub resolution: bool,
    pub res_max_weight: u32,
    /// Resolution from the goal (set of support).
    pub res_sos: bool,
    /// Model-guided search and resolution together (`mix`): the clauses
    /// that resolution derives are lemmas, whose instances the model
    /// contradicts are added as critical formulas.
    pub mix: bool,
    /// `mix`: the longest derived clause used as a lemma.
    pub lemma_lits: usize,
    /// `mix`: a lemma gets epsilon terms of its own (see `lemma_terms_of`),
    /// so that an instance of it costs one chain of critical formulas from
    /// those terms, instead of the expansion of its derivation.
    pub lemma_terms: bool,
    /// `mix`: one given clause in every `mix_hints` is one the SAT model
    /// makes false (0: none).
    pub mix_hints: u64,
    /// Inst-Gen on the clauses of a function-free problem (`epr`, see `ground`).
    pub ground: bool,
    /// The form of the proof of a resolution refutation (`res`, `sos`,
    /// `mix`); see `ProofForm`.
    pub proof_form: ProofForm,
    /// `epr` may answer Satisfiable when it saturates: not on epsilon input,
    /// whose own epsilon terms ask of a model more than the clauses say, nor
    /// with numbers and equality, whose implicit axioms (`1 != 2`) epic
    /// does not add.
    pub sat_answer: bool,
    /// Epsilon resolution, unit fragment (`unit`, see `crate::unit`): the
    /// heaviest fact kept, the lightest facts taken per oldest one, and
    /// whether negative facts are derived too.
    pub unit: bool,
    pub unit_weight: u32,
    pub unit_ratio: usize,
    pub unit_neg: bool,
    pub unit_size: bool,
    pub unit_lazy: bool,
    /// `unit`: most distinct variables in a fact kept.
    pub unit_vars: u32,
    /// Epsilon resolution (`eres`, see `crate::eres`): the heaviest clause
    /// kept.
    pub eres: bool,
    pub eres_weight: u32,
    pub eres_nosel: bool,
}

/// The form of the proof of a resolution refutation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProofForm {
    /// One propositional step from the input formulas and the critical
    /// instances that the whole refutation needs (its ground expansion).
    Flat,
    /// One step per derived clause, at epsilon terms of its own (see
    /// `lemma_proof`).
    Lemmas,
    /// Steps only for the derived clauses whose step costs less than their
    /// expansion at each instance that uses them (see `lemma_pays`); the
    /// others are expanded, as in the flat form.
    Compact,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    Proved,
    /// `epr` is saturated: the clauses, and so the problem, have a model.
    Satisfiable,
    /// Every strategy stopped without an answer.
    Saturated,
    Timeout,
}

/// The result of one round of the search.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Step {
    Continue,
    Done(Outcome),
    /// This search can do nothing more, which proves nothing.
    Stopped,
}

#[derive(Default, Debug)]
pub struct Stats {
    /// `mix`: resolution refuted the clauses (its refutation was added).
    pub res_refuted: bool,
    pub rounds: usize,
    pub instances: usize,
    pub schemas: usize,
    pub insts: usize,
    pub conflicts: usize,
    pub scanned: usize,
    pub specialized: usize,
    pub unifications: usize,
    pub sat_ms: u128,
    pub select_ms: u128,
    pub variant_ms: u128,
    /// Nanoseconds spent in the parts of adding instances.
    pub t_crit: u128,
    pub t_schema: u128,
    pub t_enc: u128,
    pub t_flush: u128,
    pub t_build: u128,
    pub add_ms: u128,
    pub lit_ms: u128,
    pub unify_ms: u128,
    pub certify_ms: u128,
    /// `mix`: lemmas derived, lemma instances added, time in resolution.
    pub lemmas: usize,
    pub lemma_insts: usize,
    /// `mix` with `lemma_terms`: derived clauses given epsilon terms, and
    /// the critical formulas added for them (their justifications and the
    /// chains of their instances).
    pub lemma_terms: usize,
    pub lemma_crit: usize,
    /// The critical formulas of the certificate that are of lemma terms
    /// (of types made after `start`).
    pub core_lemma: usize,
    /// `learn`: lemmas learned from conflicts, and the critical formulas
    /// added for them (from their two instances to the lemma's own terms).
    pub learned: usize,
    pub learn_crit: usize,
    pub res_ms: u128,
    /// `mix`: work done by resolution and by the model-guided search, in
    /// counted operations.
    pub res_work: u64,
    pub model_work: u64,
    /// Items `gather` visits (instances, activities, inputs), and SAT
    /// variables summed over the solver calls.
    pub visited: usize,
    pub sat_vars: usize,
    /// `mix`: match attempts of the joins (lemmas and hints).
    pub join_steps: usize,
}

pub struct Proof {
    /// The input formulas used, by index.
    pub inputs: Vec<usize>,
    /// (epsilon term, witness, critical formula) of the instances used.
    pub core: Vec<(TermId, TermId, FId)>,
    pub total_instances: usize,
    /// `Some(n)`: refutation verified by the RUP checker with n lemmas.
    pub checked: Option<usize>,
    pub clauses: usize,
    /// A proof with lemmas (`ProofForm::Lemmas` or `Compact`): its steps,
    /// each after those it cites, the last one `$false`. Empty: the
    /// refutation is one propositional step from the inputs and `core`.
    pub lemmas: Vec<LemmaStep>,
    /// The number of clauses that the resolution refutation derives (0
    /// for a flat proof).
    pub derived: usize,
}

/// A derived clause `C` of a resolution refutation, as a step of a proof:
/// `C` at its own epsilon terms, the ground formula `form`. It follows
/// propositionally from the formulas it cites: those of its parents, and
/// for each parent the critical instances that take it from its own
/// epsilon terms (or, for an input formula, from those of its quantifiers)
/// to the instance that the inference uses.
pub struct LemmaStep {
    pub form: FId,
    /// `C` itself, over its variables `vars`.
    pub clause: FId,
    pub vars: Vec<u32>,
    /// What it cites: input formulas, earlier steps, and critical
    /// instances (indices into `Proof::core`).
    pub inputs: Vec<usize>,
    pub steps: Vec<usize>,
    pub insts: Vec<usize>,
}

pub struct Callbacks {
    deadline: Option<Instant>,
}

impl cadical::Callbacks for Callbacks {
    fn terminate(&mut self) -> bool {
        self.deadline.map_or(false, |d| Instant::now() >= d)
    }
}

type Sat = cadical::Solver<Callbacks>;

/// `learn`: the most lemmas learned in a round.
const LEARN_PER_ROUND: usize = 32;

/// Propositional skeleton of an epsilon body, with numbered atom occurrences.
enum Shape {
    Const(bool),
    Atom(u32),
    Not(Box<Shape>),
    And(Vec<Shape>),
    Or(Vec<Shape>),
    Imp(Box<Shape>, Box<Shape>),
    Iff(Box<Shape>, Box<Shape>),
}

struct TypeInfo {
    shape: Shape,
    /// Canonical (open) atom of each occurrence.
    occ: Vec<AtomId>,
    /// Nested epsilon terms of the canonical body that occur only inside
    /// their own instantiated body `B(n)`: when such a term is active, the
    /// matrix holds for every value in its place.
    liftable: FxHashSet<TermId>,
    /// All nested epsilon terms of the body that depend on `X0` and may
    /// need instances.
    nested: Vec<TermId>,
}

/// A closed epsilon term that may need critical instances: it is active
/// when its body, at itself, is false.
struct Act {
    ty: u32,
    /// Closed atoms of `A(e)`, per occurrence.
    ground: Vec<AtomId>,
    /// Those that mention `e`. While `e` is active it is the generic
    /// element of a universal quantifier, and these atoms say nothing that
    /// the instances of its schema do not say.
    own: Vec<AtomId>,
}

fn build_shape(st: &Store, f: FId, occ: &mut Vec<AtomId>) -> Shape {
    match &st.forms[f as usize] {
        FNode::True => Shape::Const(true),
        FNode::False => Shape::Const(false),
        FNode::Atom(a) => {
            occ.push(*a);
            Shape::Atom(occ.len() as u32 - 1)
        }
        FNode::Not(a) => Shape::Not(Box::new(build_shape(st, *a, occ))),
        FNode::And(xs) => Shape::And(xs.iter().map(|&x| build_shape(st, x, occ)).collect()),
        FNode::Or(xs) => Shape::Or(xs.iter().map(|&x| build_shape(st, x, occ)).collect()),
        FNode::Imp(a, b) => {
            let a = build_shape(st, *a, occ);
            Shape::Imp(Box::new(a), Box::new(build_shape(st, *b, occ)))
        }
        FNode::Iff(a, b) => {
            let a = build_shape(st, *a, occ);
            Shape::Iff(Box::new(a), Box::new(build_shape(st, *b, occ)))
        }
    }
}

fn eval(s: &Shape, vals: &[bool]) -> bool {
    match s {
        Shape::Const(b) => *b,
        Shape::Atom(i) => vals[*i as usize],
        Shape::Not(a) => !eval(a, vals),
        Shape::And(xs) => xs.iter().all(|x| eval(x, vals)),
        Shape::Or(xs) => xs.iter().any(|x| eval(x, vals)),
        Shape::Imp(a, b) => !eval(a, vals) || eval(b, vals),
        Shape::Iff(a, b) => eval(a, vals) == eval(b, vals),
    }
}

/// Atom occurrences (with their values) that justify `s` having its value.
/// Where there is a choice, prefer the justification with the fewest
/// non-ground pattern literals.
fn justify(s: &Shape, vals: &[bool], open: &[bool], out: &mut Vec<(u32, bool)>) {
    fn pick<'a>(cands: impl Iterator<Item = &'a Shape>, vals: &[bool], open: &[bool], out: &mut Vec<(u32, bool)>) {
        let mut best: Option<Vec<(u32, bool)>> = None;
        for c in cands {
            let mut v = Vec::new();
            justify(c, vals, open, &mut v);
            let cost = v.iter().filter(|(i, _)| open[*i as usize]).count();
            let better = match &best {
                None => true,
                Some(b) => cost < b.iter().filter(|(i, _)| open[*i as usize]).count(),
            };
            if better {
                best = Some(v);
                if cost == 0 {
                    break;
                }
            }
        }
        out.extend(best.unwrap_or_default());
    }
    match s {
        Shape::Const(_) => {}
        Shape::Atom(i) => out.push((*i, vals[*i as usize])),
        Shape::Not(a) => justify(a, vals, open, out),
        Shape::And(xs) => {
            if eval(s, vals) {
                xs.iter().for_each(|x| justify(x, vals, open, out));
            } else {
                pick(xs.iter().filter(|x| !eval(x, vals)), vals, open, out);
            }
        }
        Shape::Or(xs) => {
            if eval(s, vals) {
                pick(xs.iter().filter(|x| eval(x, vals)), vals, open, out);
            } else {
                xs.iter().for_each(|x| justify(x, vals, open, out));
            }
        }
        Shape::Imp(a, b) => {
            if eval(s, vals) {
                let mut c: Vec<&Shape> = Vec::new();
                if !eval(a, vals) {
                    c.push(a);
                }
                if eval(b, vals) {
                    c.push(b);
                }
                pick(c.into_iter(), vals, open, out);
            } else {
                justify(a, vals, open, out);
                justify(b, vals, open, out);
            }
        }
        Shape::Iff(a, b) => {
            justify(a, vals, open, out);
            justify(b, vals, open, out);
        }
    }
}

/// A closed epsilon term that may need critical instances, with the block
/// of quantifiers it heads.
struct Schema {
    ty: u32,
    act: u32,
    /// Atoms over the variables `V0..Vn`, per occurrence.
    pat: Vec<AtomId>,
    /// `templates[i]` is the epsilon term that `Vi` is a witness for, over
    /// the variables `V0..V(i-1)`; `templates[0]` is the root term.
    templates: Vec<TermId>,
}

/// An instance of a schema: `theta[i]` is the value of `Vi`, over the
/// variables `Z0..`, numbered in order of first occurrence. No `Vi` is bound
/// to the nested epsilon term it generalizes (see `relift`).
struct Inst {
    schema: u32,
    theta: Vec<TermId>,
    variants: Vec<Variant>,
    /// The variant used last.
    last: usize,
}

/// An instance in which the variables of `mask` are put back to their
/// nested epsilon terms.
struct Variant {
    mask: u64,
    /// The closed epsilon term that each variable is a witness for.
    nested: Vec<TermId>,
    theta: Vec<TermId>,
    /// Atoms under `theta`, per occurrence.
    pats: Vec<AtomId>,
    /// The same atoms grounded with `bot`.
    gnd: Vec<AtomId>,
    open: Vec<bool>,
}


/// A literal that has been selected at some point.
struct Lit {
    atom: AtomId,
    val: bool,
    ground: bool,
    nvars: u32,
    /// Literals of opposite sign that unify with this one (closed pairs
    /// are left out).
    partners: Vec<u32>,
    /// The round in which it was last selected, and by which instances.
    stamp: usize,
    owners: Vec<(u32, u32)>,
    prev_owners: Vec<(u32, u32)>,
    /// Newly selected this round, or by a new owner: its pairs must be
    /// looked at again.
    fresh: bool,
    /// Waiting in the queue of literals to expand.
    queued: bool,
}

type Key = (u32, Vec<TermId>);

/// Values of closed formulas in the current model, valid for one round.
#[derive(Default)]
struct FormMemo {
    stamp: Vec<u32>,
    val: Vec<bool>,
    round: u32,
}

impl FormMemo {
    fn begin(&mut self, nforms: usize) {
        self.round += 1;
        if self.stamp.len() < nforms {
            self.stamp.resize(nforms, 0);
            self.val.resize(nforms, false);
        }
    }

    fn get(&self, f: FId) -> Option<bool> {
        (self.stamp.get(f as usize) == Some(&self.round)).then(|| self.val[f as usize])
    }

    fn set(&mut self, f: FId, v: bool) {
        let i = f as usize;
        if i >= self.stamp.len() {
            self.stamp.resize(i + 1, 0);
            self.val.resize(i + 1, false);
        }
        self.stamp[i] = self.round;
        self.val[i] = v;
    }
}

/// A conflict found and not yet turned into an instance: literal `lit` of
/// (a variant of) instance `inst` against `partner`.
#[derive(Clone, Copy)]
struct Pending {
    inst: u32,
    variant: u32,
    lit: u32,
    partner: u32,
}


pub struct Search<'a> {
    pub st: &'a mut Store,
    opts: &'a Options,
    inputs: &'a [Input],
    enc: Encoder,
    sat: Sat,
    model: Vec<bool>,
    type_info: FxHashMap<u32, TypeInfo>,
    schemas: Vec<Schema>,
    insts: Vec<Inst>,
    inst_keys: FxHashSet<Key>,
    acts: Vec<Act>,
    act_term: Vec<TermId>,
    act_schema: Vec<bool>,
    /// Set when the fallback has tracked the activity of all terms; new
    /// terms are tracked as they come from then on.
    all_tracked: bool,
    /// Active terms without a schema, last round.
    uncovered: Vec<usize>,
    act_of: FxHashMap<TermId, u32>,
    /// Nested terms of a schema at its root: generic elements.
    default_chain: FxHashSet<TermId>,
    /// Types whose closed terms head a block of their own (the others only
    /// occur as generalizable nested terms of another type).
    root_type: Vec<bool>,
    /// The epsilon types made before `start` (those after are lemmas').
    nstart_types: usize,
    initial: bool,
    lits: Vec<Lit>,
    unifier: Unifier,
    /// Fresh literals not yet expanded into pending conflicts, by age and
    /// by cost (a literal is in both; `Lit::queued` says it still waits).
    queue: std::collections::VecDeque<u32>,
    qheap: std::collections::BinaryHeap<std::cmp::Reverse<(u32, u32)>>,
    qpicks: usize,
    form_memo: FormMemo,
    /// Pending conflicts in the pool that are not taken yet.
    pool_live: usize,
    pool: Vec<Option<Pending>>,
    heap: std::collections::BinaryHeap<std::cmp::Reverse<(u32, usize)>>,
    fifo: usize,
    picks: usize,
    lit_of: FxHashMap<(AtomId, bool), u32>,
    /// Literals by predicate and sign, indexed by their fingerprints.
    lit_index: FxHashMap<(u32, bool), crate::index::Index>,
    /// Per round: atoms about the generic element of an active term.
    generic: Vec<bool>,
    bot: TermId,
    seen_terms: FxHashSet<TermId>,
    atoms_by_pred: FxHashMap<u32, Vec<AtomId>>,
    done: FxHashSet<(TermId, TermId)>,
    instances: Vec<(TermId, TermId, FId)>,
    pub stats: Stats,
    /// Resolution strategy: the prover, and per input formula its lifted
    /// variables with the epsilon terms they stand for.
    res: Option<Box<Prover>>,
    gvars: Vec<Vec<(u32, TermId)>>,
    /// `epr`: Inst-Gen on the clauses.
    ground: Option<Box<Ground>>,
    /// `mix`: resolution no longer runs (saturated, or its refutation did
    /// not carry over); the lemmas, the clauses scanned for them, the
    /// lemma instances added, and the work of the last model round.
    res_stopped: bool,
    lemmas: Vec<u32>,
    lemma_scan: usize,
    lemma_done: FxHashSet<(u32, Vec<TermId>)>,
    /// The non-unit lemmas, scanned round-robin from `lemma_cursor`.
    long_lemmas: Vec<u32>,
    /// `mix`: where the scan for hinted given clauses goes on.
    hint_cursor: usize,
    lemma_cursor: usize,
    /// `mix` with `lemma_terms`: the epsilon terms of each derived clause
    /// that has some, outer variables first (see `lemma_terms_of`).
    lemma_gv: FxHashMap<u32, Vec<(u32, TermId)>>,
    last_round_work: u64,
    /// The proof with lemmas, once resolution has refuted the clauses.
    lemma_result: Option<Proof>,
    /// `learn`: the root terms of the lemmas learned (or tried).
    learned: FxHashSet<TermId>,
    /// `unit`: epsilon resolution on unit lemmas.
    unit: Option<Box<crate::unit::Units>>,
    /// `eres`: epsilon resolution on clauses.
    eres: Option<Box<crate::eres::Eres>>,
}

impl<'a> Search<'a> {
    pub fn new(st: &'a mut Store, inputs: &'a [Input], opts: &'a Options) -> Self {
        let mut sat: Sat = cadical::Solver::new();
        sat.set_callbacks(Some(Callbacks { deadline: opts.deadline }));
        // the grounding term: the first constant of the problem, if any
        let bot = (0..st.terms.len() as TermId).find(|&t| match &st.terms[t as usize].node {
            TermNode::App(f, args) => args.is_empty() && st.syms[*f as usize].kind == SymKind::Func,
            _ => false,
        });
        let bot = match bot {
            Some(t) => t,
            None => {
                let c = st.sym("bot", 0, false);
                st.app(c, Vec::new())
            }
        };
        Search {
            st,
            opts,
            inputs,
            enc: Encoder::new(),
            sat,
            model: Vec::new(),
            type_info: FxHashMap::default(),
            schemas: Vec::new(),
            insts: Vec::new(),
            inst_keys: FxHashSet::default(),
            acts: Vec::new(),
            act_term: Vec::new(),
            act_schema: Vec::new(),
            uncovered: Vec::new(),
            all_tracked: false,
            act_of: FxHashMap::default(),
            default_chain: FxHashSet::default(),
            root_type: Vec::new(),
            nstart_types: 0,
            initial: true,
            lits: Vec::new(),
            unifier: Unifier::default(),
            queue: std::collections::VecDeque::new(),
            qheap: std::collections::BinaryHeap::new(),
            qpicks: 0,
            form_memo: FormMemo::default(),
            pool_live: 0,
            pool: Vec::new(),
            heap: std::collections::BinaryHeap::new(),
            fifo: 0,
            picks: 0,
            lit_of: FxHashMap::default(),
            lit_index: FxHashMap::default(),
            generic: Vec::new(),
            bot,
            seen_terms: FxHashSet::default(),
            atoms_by_pred: FxHashMap::default(),
            done: FxHashSet::default(),
            instances: Vec::new(),
            res: None,
            gvars: Vec::new(),
            ground: None,
            stats: Stats::default(),
            res_stopped: false,
            lemmas: Vec::new(),
            lemma_scan: 0,
            lemma_done: FxHashSet::default(),
            long_lemmas: Vec::new(),
            hint_cursor: 0,
            lemma_cursor: 0,
            lemma_gv: FxHashMap::default(),
            last_round_work: 0,
            lemma_result: None,
            learned: FxHashSet::default(),
            unit: None,
            eres: None,
        }
    }

    /// A search that found nothing itself, holding the critical instances
    /// of `pairs` (epsilon term, witness) as the store's constructor makes
    /// them: its `proof` is a proof of the inputs from them. Staged cuts
    /// (`--cuts` in `main`) merge the instances of their stages so.
    pub fn with_instances(st: &'a mut Store, inputs: &'a [Input], opts: &'a Options, pairs: &[(TermId, TermId)]) -> Self {
        let mut s = Search::new(st, inputs, opts);
        s.nstart_types = s.st.types.len();
        for &(e, t) in pairs {
            if s.done.insert((e, t)) {
                let f = s.st.critical(e, t);
                s.instances.push((e, t, f));
            }
        }
        s
    }

    /// Do the inputs and the instances have a propositional model? None:
    /// the solver stopped at the deadline.
    pub fn satisfiable(&mut self) -> Option<bool> {
        let mut enc = Encoder::new();
        let mut sat: Sat = cadical::Solver::new();
        sat.set_callbacks(Some(Callbacks { deadline: self.opts.deadline }));
        for inp in self.inputs {
            enc.assert(self.st, inp.form, true, None);
        }
        for &(_, _, f) in &self.instances {
            enc.assert(self.st, f, true, None);
        }
        for c in enc.out.drain(..) {
            sat.add_clause(c);
        }
        sat.solve()
    }

    fn expired(&self) -> bool {
        self.opts.deadline.map_or(false, |d| Instant::now() >= d)
    }

    /// Send new clauses to the solver and register new atoms and terms.
    fn flush(&mut self) {
        for c in self.enc.out.drain(..) {
            self.sat.add_clause(c);
        }
        let atoms: Vec<AtomId> = self.enc.new_atoms.drain(..).collect();
        let register = self.model_guided();
        for a in atoms {
            let pred = self.st.atoms[a as usize].pred;
            self.atoms_by_pred.entry(pred).or_default().push(a);
            if register {
                let args = self.st.atoms[a as usize].args.clone();
                for &t in args.iter() {
                    self.register_term(t);
                }
            }
        }
    }

    /// Does this strategy run model rounds? Only those need the activity
    /// records and schemas of the terms (`register_term`).
    fn model_guided(&self) -> bool {
        !self.opts.ground && !self.opts.unit && !self.opts.eres && (self.opts.mix || !self.opts.resolution)
    }

    fn register_term(&mut self, t: TermId) {
        if !self.seen_terms.insert(t) {
            return;
        }
        let args: Vec<TermId> = self.st.args(t).to_vec();
        for a in args {
            self.register_term(a);
        }
        if let Some(k) = self.st.eps_type(t) {
            if self.st.types[k as usize].gamma {
                // the terms of the input and the roots of blocks get their
                // activity tracked here; other terms when an instance or a
                // variant needs it
                if self.initial || self.all_tracked {
                    self.ensure_act(t);
                }
                // types made after `start` (the lemmas') are no roots, but
                // those of the lemmas that `learn` makes
                let root = self.root_type.get(k as usize).copied().unwrap_or(false);
                if !self.default_chain.contains(&t) && (self.initial || root) {
                    let act = self.ensure_act(t);
                    let t0 = Instant::now();
                    self.add_schema(t, k, act);
                    self.stats.t_schema += t0.elapsed().as_nanos();
                }
            }
        }
    }

    fn type_info(&mut self, k: u32) {
        if self.type_info.contains_key(&k) {
            return;
        }
        let body = self.st.types[k as usize].body;
        let mut occ = Vec::new();
        let shape = build_shape(self.st, body, &mut occ);
        // nested epsilon terms that depend on X0
        let mut nested: Vec<TermId> = Vec::new();
        let mut seen = FxHashSet::default();
        let mut todo: Vec<TermId> = occ.iter().flat_map(|&a| self.st.atoms[a as usize].args.to_vec()).collect();
        while let Some(t) = todo.pop() {
            if self.st.is_ground(t) || !seen.insert(t) {
                continue;
            }
            todo.extend(self.st.args(t).iter().copied());
            if self.st.eps_type(t).map_or(false, |j| self.st.types[j as usize].gamma) && self.st.has_var(t, 0) {
                nested.push(t);
            }
        }
        let mut liftable = FxHashSet::default();
        let nested_all = nested.clone();
        for n in nested {
            let mut own = self.st.instantiate_body(n, n);
            while let FNode::Not(a) = self.st.forms[own as usize] {
                own = a;
            }
            if !occurs_outside(self.st, body, n, own) {
                liftable.insert(n);
            }
        }
        self.type_info.insert(k, TypeInfo { shape, occ, liftable, nested: nested_all });
    }

    /// The activity record of a closed epsilon term.
    fn ensure_act(&mut self, e: TermId) -> u32 {
        if let Some(&i) = self.act_of.get(&e) {
            return i;
        }
        let k = self.st.eps_type(e).expect("not an epsilon term");
        self.add_act(e, k)
    }

    fn add_act(&mut self, e: TermId, k: u32) -> u32 {
        self.type_info(k);
        let occ = self.type_info[&k].occ.clone();
        let params: Vec<TermId> = self.st.args(e).to_vec();
        let genv = |v: u32| if v == 0 { Some(e) } else { params.get(v as usize - 1).copied() };
        let mut memo = FxHashMap::default();
        let ground: Vec<AtomId> = occ.iter().map(|&a| self.st.subst_atom(a, &genv, &mut memo)).collect();
        let mut own: Vec<AtomId> =
            ground.iter().copied().filter(|&a| self.st.atoms[a as usize].args.iter().any(|&t| self.st.has_subterm(t, e))).collect();
        own.sort_unstable();
        own.dedup();
        self.act_term.push(e);
        self.act_schema.push(false);
        self.act_of.insert(e, self.acts.len() as u32);
        self.acts.push(Act { ty: k, ground, own });
        self.acts.len() as u32 - 1
    }

    fn add_schema(&mut self, e: TermId, k: u32, act: u32) {
        let occ = self.type_info[&k].occ.clone();
        let liftable = self.type_info[&k].liftable.clone();
        let params: Vec<TermId> = self.st.args(e).to_vec();
        // pattern atoms
        let mut templates = vec![e];
        let mut pmemo = FxHashMap::default();
        let mut pat = Vec::with_capacity(occ.len());
        for &a in &occ {
            let pred = self.st.atoms[a as usize].pred;
            let args = self.st.atoms[a as usize].args.clone();
            let new: Vec<TermId> =
                args.iter().map(|&t| pattern_term(self.st, t, &params, &liftable, &mut templates, &mut pmemo)).collect();
            pat.push(self.st.atom(pred, new));
        }
        let n = templates.len() as u32;
        // the nested terms at the root are generic elements, not roots
        let mut defaults: Vec<TermId> = vec![e];
        let mut dmemo = FxHashMap::default();
        for v in 1..templates.len() {
            let d = {
                let denv = |x: u32| defaults.get(x as usize).copied();
                self.st.subst_term(templates[v], &denv, &mut dmemo)
            };
            defaults.push(d);
            self.default_chain.insert(d);
        }
        self.act_schema[act as usize] = true;
        self.schemas.push(Schema { ty: k, act, pat, templates });
        self.stats.schemas += 1;
        // the most general instance
        let theta: Vec<TermId> = (0..n).map(|i| self.st.var(i)).collect();
        self.add_inst((self.schemas.len() as u32 - 1, theta));
    }

    /// The variant of `theta` in which the variables of `mask` stand for
    /// their nested epsilon terms, and the critical instances of its
    /// grounding.
    fn build_variant(&mut self, si: u32, theta: &[TermId], mask: u64, active: Option<&[bool]>) -> (Variant, Vec<(TermId, TermId)>) {
        let mut mask = mask;
        let templates = self.schemas[si as usize].templates.clone();
        let pat = self.schemas[si as usize].pat.clone();
        let bot = self.bot;
        let n = templates.len();
        let mut te: Vec<TermId> = Vec::with_capacity(n);
        let mut vals: Vec<TermId> = Vec::with_capacity(n);
        let mut nested: Vec<TermId> = Vec::with_capacity(n);
        let mut chain = Vec::new();
        let (mut tm, mut vm, mut bm) = (FxHashMap::default(), FxHashMap::default(), FxHashMap::default());
        for v in 0..n {
            let nv = {
                let venv = |x: u32| vals.get(x as usize).copied();
                self.st.subst_term(templates[v], &venv, &mut vm)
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
                    self.st.subst_term(templates[v], &tenv, &mut tm)
                };
                te.push(d);
                vals.push(nv);
            } else {
                let benv = |_: u32| Some(bot);
                let val = self.st.subst_term(theta[v], &benv, &mut bm);
                te.push(theta[v]);
                vals.push(val);
                if nv != val {
                    chain.push((nv, val));
                }
            }
            nested.push(nv);
        }
        for &nv in &nested[1..] {
            if self.st.eps_type(nv).map_or(false, |k| self.st.types[k as usize].gamma) {
                self.ensure_act(nv);
            }
        }
        let tenv = |x: u32| te.get(x as usize).copied();
        let venv = |x: u32| vals.get(x as usize).copied();
        let pats: Vec<AtomId> = pat.iter().map(|&a| self.st.subst_atom(a, &tenv, &mut tm)).collect();
        let gnd: Vec<AtomId> = pat.iter().map(|&a| self.st.subst_atom(a, &venv, &mut vm)).collect();
        let open: Vec<bool> = pats.iter().map(|&a| !self.st.atoms[a as usize].ground).collect();
        (Variant { mask, nested, theta: te, pats, gnd, open }, chain)
    }

    /// Add an instance of a schema, and its grounding to the SAT problem.
    fn add_inst(&mut self, key: Key) {
        if self.inst_keys.contains(&key) {
            return;
        }
        self.inst_keys.insert(key.clone());
        let (si, theta) = key;
        let t0 = Instant::now();
        let (variant, chain) = self.build_variant(si, &theta, 0, None);
        self.stats.t_build += t0.elapsed().as_nanos();
        if chain.iter().any(|&(_, t)| self.st.terms[t as usize].weight > self.opts.max_weight) {
            return;
        }
        self.insts.push(Inst { schema: si, theta, variants: vec![variant], last: 0 });
        self.stats.insts += 1;
        for (e, t) in chain {
            self.add_instance(e, t);
        }
    }

    fn is_active(&self, t: TermId, active: &[bool]) -> bool {
        self.act_of.get(&t).map_or(false, |&s| active.get(s as usize).copied().unwrap_or(false))
    }

    /// Does the treatment of every variable in `v` agree with the model?
    fn fits(&self, v: &Variant, active: &[bool]) -> bool {
        (1..v.nested.len()).all(|i| self.is_active(v.nested[i], active) != (v.mask >> i & 1 == 1))
    }

    /// The variant of instance `i` that fits the model.
    fn variant(&mut self, i: usize, active: &[bool]) -> usize {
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
                for (e, t) in chain {
                    self.add_instance(e, t);
                }
                self.insts[i].variants.len() - 1
            }
        };
        self.insts[i].last = k;
        k
    }

    /// Generalize again every variable that is bound to exactly the nested
    /// epsilon term it stands for, and renumber the variables.
    fn relift(&mut self, si: u32, theta: Vec<TermId>) -> Vec<TermId> {
        let templates = self.schemas[si as usize].templates.clone();
        let mut next = 0;
        for &t in &theta {
            self.st.max_var(t, &mut next);
        }
        let mut memo = FxHashMap::default();
        let mut out = theta.clone();
        let mut changed = false;
        for v in 1..theta.len() {
            let tenv = |x: u32| theta.get(x as usize).copied();
            if self.st.subst_term(templates[v], &tenv, &mut memo) == theta[v] {
                out[v] = self.st.var(next);
                next += 1;
                changed = true;
            }
        }
        if !changed {
            return out;
        }
        let u = Unifier::new(0, 0);
        let mut names = FxHashMap::default();
        out.iter().map(|&t| u.resolve(self.st, t, 0, &mut names)).collect()
    }

    fn atom_value(&self, a: AtomId) -> bool {
        // atoms outside the SAT problem, or encoded since the last solve (mix
        // adds lemma instances between rounds), are unconstrained: read them as false
        self.enc.atom_var(a).map_or(false, |v| self.model.get(v as usize).copied().unwrap_or(false))
    }

    /// The instance `theta . u` of variant `k` of instance `i` (in bank
    /// `b`), if it is new and more specific.
    fn specialize(&mut self, i: usize, k: usize, u: &Unifier, b: u8) -> Option<Key> {
        let theta = self.insts[i].variants[k].theta.clone();
        let mut names = FxHashMap::default();
        let new: Vec<TermId> = theta.iter().map(|&t| u.resolve(self.st, t, b, &mut names)).collect();
        let si = self.insts[i].schema;
        let new = self.relift(si, new);
        if new == self.insts[i].theta {
            return None; // a renaming
        }
        let key = (si, new);
        if self.inst_keys.contains(&key) {
            return None;
        }
        Some(key)
    }

    fn atom_cost(&self, a: AtomId) -> u32 {
        let mut c = 0u32;
        for &t in self.st.atoms[a as usize].args.iter() {
            let ti = &self.st.terms[t as usize];
            c = c.saturating_add(ti.weight + 8 * ti.eps_depth);
        }
        c
    }

    fn push_pending(&mut self, p: Pending, cost: u32) {
        let id = self.pool.len();
        self.pool.push(Some(p));
        self.pool_live += 1;
        self.heap.push(std::cmp::Reverse((cost, id)));
    }

    /// The instance that a pending conflict asks for, if it is new.
    fn resolve_pending(&mut self, p: Pending) -> Option<Key> {
        let (a, b) = (p.lit as usize, p.partner as usize);
        let mut u = Unifier::new(self.lits[a].nvars as usize, self.lits[b].nvars as usize);
        let aargs = self.st.atoms[self.lits[a].atom as usize].args.clone();
        let bargs = self.st.atoms[self.lits[b].atom as usize].args.clone();
        if !aargs.iter().zip(bargs.iter()).all(|(&x, &y)| u.unify(self.st, x, 0, y, 1)) {
            return None;
        }
        self.stats.specialized += 1;
        self.specialize(p.inst as usize, p.variant as usize, &u, 0)
    }

    /// Learn a lemma from conflict `p` (`--learn`). Instance `A` of `p`
    /// selects the literal `P = v`, and an instance `B` that owns the
    /// partner literal selects `P = ~v`, at atoms that unify. With `Ma` and
    /// `Mb` the matrices of the two (the negated bodies of their schemas,
    /// at their patterns) under the unifier, the lemma is their
    /// non-clausal resolvent `Ma[P := ~v] | Mb[P := v]`, for all values of
    /// its variables: in a model where `P` is `~v` the first disjunct is
    /// `Ma`, in one where it is `v` the second is `Mb`.
    ///
    /// The lemma gets epsilon terms of its own, outer variables first, as a
    /// derived clause does in `lemma_terms_of`, and its root term heads a
    /// block, as an input formula's does. Nothing is asserted: the chains
    /// of critical formulas from the roots of `A` and `B` to the lemma's own
    /// values make its matrix true at its terms, and so the lemma active,
    /// whenever the two roots are active. Its instances then come from the
    /// conflicts of its own literals, at one chain each, where an instance
    /// of `A` and one of `B` would take one chain each and still carry `P`.
    /// False if no lemma is learned: the partner literal has no instance
    /// (it is of an input formula or of a witness), or the resolvent is
    /// closed, too long, too heavy or known.
    fn learn(&mut self, p: Pending) -> bool {
        let (a, b) = (p.lit as usize, p.partner as usize);
        let Some(&(ib, vb)) = self.lits[b].owners.first().or(self.lits[b].prev_owners.first()) else {
            return false;
        };
        let (ia, va, ib, vb) = (p.inst as usize, p.variant as usize, ib as usize, vb as usize);
        // the instances themselves, not their variants: a variable that a
        // variant puts back to its nested term (a witness) stays a variable
        let (Some(oa), Some(ob)) = (
            self.insts[ia].variants[va].pats.iter().position(|&x| x == self.lits[a].atom),
            self.insts[ib].variants[vb].pats.iter().position(|&x| x == self.lits[b].atom),
        ) else {
            return false;
        };
        let (sa, sb) = (self.insts[ia].schema, self.insts[ib].schema);
        let (ta, pa) = (self.insts[ia].theta.clone(), self.insts[ia].variants[0].pats.clone());
        let (tb, pb) = (self.insts[ib].theta.clone(), self.insts[ib].variants[0].pats.clone());
        debug_assert_eq!(self.insts[ia].variants[0].mask, 0);
        let (mut na, mut nb) = (0u32, 0u32);
        ta.iter().for_each(|&t| self.st.max_var(t, &mut na));
        tb.iter().for_each(|&t| self.st.max_var(t, &mut nb));
        let mut u = Unifier::new(na as usize, nb as usize);
        let (atom_a, atom_b) = (pa[oa], pb[ob]);
        let aargs = self.st.atoms[atom_a as usize].args.clone();
        let bargs = self.st.atoms[atom_b as usize].args.clone();
        if !aargs.iter().zip(bargs.iter()).all(|(&x, &y)| u.unify(self.st, x, 0, y, 1)) {
            return false;
        }
        // the atoms under the unifier, with one numbering of the variables
        let (mut names, mut memo) = (FxHashMap::default(), FxHashMap::default());
        let ra: Vec<AtomId> = pa.iter().map(|&x| resolve_atom(self.st, &u, x, 0, &mut names, &mut memo)).collect();
        let rb: Vec<AtomId> = pb.iter().map(|&x| resolve_atom(self.st, &u, x, 1, &mut names, &mut memo)).collect();
        let atom = resolve_atom(self.st, &u, atom_a, 0, &mut names, &mut memo);
        let v = self.lits[a].val;
        let (ka, kb) = (self.schemas[sa as usize].ty, self.schemas[sb as usize].ty);
        let fa = shape_form(self.st, &self.type_info[&ka].shape, &ra, atom, !v);
        let fb = shape_form(self.st, &self.type_info[&kb].shape, &rb, atom, v);
        let (ma, mb) = (f_neg(self.st, fa), f_neg(self.st, fb));
        let r = f_or2(self.st, ma, mb);
        if self.st.form_is_ground(r) || atom_count(self.st, r) > self.opts.learn {
            return false;
        }
        // a lemma about the terms of universal force (witnesses, lemma
        // terms) leads to new ones without end
        let mut seen = FxHashSet::default();
        if form_mentions_gamma(self.st, r, &mut seen) {
            return false;
        }
        // its epsilon terms, inner ones first
        let mut vs = Vec::new();
        form_vars(self.st, r, &mut vs);
        vs.sort_unstable();
        vs.dedup();
        let mut form = r;
        let mut gv = Vec::with_capacity(vs.len());
        for &x in vs.iter().rev() {
            let neg = self.st.f_not(form);
            let e = self.st.epsilon(x, neg, true);
            form = self.st.subst1(form, x, e);
            gv.push((x, e));
        }
        gv.reverse();
        let root = gv[0].1;
        if !self.st.form_is_ground(form) || self.seen_terms.contains(&root) || !self.learned.insert(root) {
            return false;
        }
        let k = self.st.eps_type(root).unwrap() as usize;
        if k < self.nstart_types && !self.root_type[k] {
            return false; // a type of the input that heads no block
        }
        // the values of its variables, and the two instances there (the
        // variables that the lemma lost at `bot`)
        let mut val: FxHashMap<u32, TermId> = FxHashMap::default();
        for &(x, e) in &gv {
            let t = {
                let env = |w: u32| val.get(&w).copied();
                self.st.subst_term(e, &env, &mut FxHashMap::default())
            };
            val.insert(x, t);
        }
        let bot = self.bot;
        let env = |w: u32| Some(val.get(&w).copied().unwrap_or(bot));
        let mut cm = FxHashMap::default();
        let mut close = |st: &mut Store, theta: &[TermId], bank: u8| -> Vec<TermId> {
            theta
                .iter()
                .map(|&t| {
                    let t = u.resolve_memo(st, t, bank, &mut names, &mut memo);
                    st.subst_term(t, &env, &mut cm)
                })
                .collect()
        };
        let ca = close(self.st, &ta, 0);
        let cb = close(self.st, &tb, 1);
        let mut pairs = self.chain_at(sa, &ca);
        pairs.extend(self.chain_at(sb, &cb));
        if pairs.iter().any(|&(_, t)| self.st.terms[t as usize].weight > self.opts.max_weight) {
            return false;
        }
        if self.opts.trace {
            eprintln!("% [{}] learned {}", self.stats.rounds, self.st.show_form(r));
        }
        if self.root_type.len() <= k {
            self.root_type.resize(k + 1, false);
        }
        self.root_type[k] = true;
        for (e, t) in pairs {
            if !self.done.contains(&(e, t)) {
                self.stats.learn_crit += 1;
            }
            self.add_instance(e, t);
        }
        self.register_term(root);
        self.stats.learned += 1;
        true
    }

    /// The critical instances that take schema `si` to the closed values
    /// `theta` of its variables, outer ones first (as in `build_variant`).
    fn chain_at(&mut self, si: u32, theta: &[TermId]) -> Vec<(TermId, TermId)> {
        let templates = self.schemas[si as usize].templates.clone();
        let mut vals: Vec<TermId> = Vec::with_capacity(templates.len());
        let mut out = Vec::new();
        let mut memo = FxHashMap::default();
        for v in 0..templates.len() {
            let nv = {
                let env = |x: u32| vals.get(x as usize).copied();
                self.st.subst_term(templates[v], &env, &mut memo)
            };
            if nv != theta[v] {
                out.push((nv, theta[v]));
            }
            vals.push(theta[v]);
        }
        out
    }

    /// Expand queued literals into pending conflicts until the pool holds
    /// `want` of them. A literal that is no longer selected is dropped: it
    /// is queued again when it is selected again. A pair of two queued
    /// literals is left to the one expanded last, so that it is looked at
    /// only when both are selected.
    fn process_queue(&mut self, want: usize) {
        let round = self.stats.rounds;
        while self.pool_live < want && !self.expired() {
            let Some(a) = self.next_queued() else { break };
            let a = a as usize;
            self.lits[a].queued = false;
            if self.lits[a].stamp != round {
                continue;
            }
            let wa = self.atom_cost(self.lits[a].atom);
            for x in 0..self.lits[a].partners.len() {
                let b = self.lits[a].partners[x] as usize;
                self.stats.scanned += 1;
                let lb = &self.lits[b];
                if lb.stamp != round || lb.queued {
                    continue;
                }
                // the partner relation already says that the literals unify
                let cost = wa + self.atom_cost(lb.atom);
                for k in 0..self.lits[a].owners.len() {
                    let (i, v) = self.lits[a].owners[k];
                    self.push_pending(Pending { inst: i, variant: v, lit: a as u32, partner: b as u32 }, cost);
                }
                for k in 0..self.lits[b].owners.len() {
                    let (i, v) = self.lits[b].owners[k];
                    self.push_pending(Pending { inst: i, variant: v, lit: b as u32, partner: a as u32 }, cost);
                }
            }
        }
    }

    /// The next literal to expand: alternately the cheapest and the oldest.
    fn next_queued(&mut self) -> Option<u32> {
        self.qpicks += 1;
        if !self.opts.cost_queue || self.qpicks % (self.opts.age_ratio + 1) == 0 {
            while let Some(a) = self.queue.pop_front() {
                if self.lits[a as usize].queued {
                    return Some(a);
                }
            }
        }
        while let Some(std::cmp::Reverse((_, a))) = self.qheap.pop() {
            if self.lits[a as usize].queued {
                return Some(a);
            }
        }
        while let Some(a) = self.queue.pop_front() {
            if self.lits[a as usize].queued {
                return Some(a);
            }
        }
        None
    }

    /// The next pending conflict: alternately the cheapest and the oldest.
    fn pop_pending(&mut self) -> Option<Pending> {
        self.picks += 1;
        if self.picks % (self.opts.age_ratio + 1) == 0 {
            while self.fifo < self.pool.len() {
                self.fifo += 1;
                if let Some(k) = self.pool[self.fifo - 1].take() {
                    self.pool_live -= 1;
                    return Some(k);
                }
            }
        }
        while let Some(std::cmp::Reverse((_, id))) = self.heap.pop() {
            if let Some(k) = self.pool[id].take() {
                self.pool_live -= 1;
                return Some(k);
            }
        }
        None
    }

    /// The record of a selected literal; a new literal is unified with all
    /// literals of opposite sign.
    fn lit(&mut self, atom: AtomId, val: bool) -> u32 {
        if let Some(&id) = self.lit_of.get(&(atom, val)) {
            return id;
        }
        let st: &Store = self.st;
        let (pred, ground) = (st.atoms[atom as usize].pred, st.atoms[atom as usize].ground);
        let args = &st.atoms[atom as usize].args;
        let mut nvars = 0;
        for &t in args.iter() {
            st.max_var(t, &mut nvars);
        }
        let fp = crate::index::fingerprint(st, args);
        let id = self.lits.len() as u32;
        let mut partners = Vec::new();
        let mut u = std::mem::take(&mut self.unifier);
        let mut cands = Vec::new();
        if let Some(index) = self.lit_index.get(&(pred, !val)) {
            index.unifiable(&fp, &mut cands);
            for (n, &b) in cands.iter().enumerate() {
                if n % 64 == 63 && self.opts.deadline.map_or(false, |d| Instant::now() >= d) {
                    break; // the search is over anyway
                }
                let lb = &self.lits[b as usize];
                if ground && lb.ground {
                    continue;
                }
                self.stats.unifications += 1;
                u.reset(nvars as usize, lb.nvars as usize);
                let bargs = &st.atoms[lb.atom as usize].args;
                if args.iter().zip(bargs.iter()).all(|(&p, &q)| u.unify(st, p, 0, q, 1)) {
                    partners.push(b);
                }
            }
        }
        self.unifier = u;
        for &b in &partners {
            self.lits[b as usize].partners.push(id);
        }
        self.lits.push(Lit {
            atom,
            val,
            ground,
            nvars,
            partners,
            stamp: 0,
            owners: Vec::new(),
            prev_owners: Vec::new(),
            fresh: true,
            queued: false,
        });
        self.lit_of.insert((atom, val), id);
        self.lit_index.entry((pred, val)).or_insert_with(crate::index::Index::new).insert(&fp, id);
        id
    }

    fn select(&mut self, atom: AtomId, val: bool, owner: Option<(u32, u32)>, sel: &mut Vec<u32>) {
        if self.st.atoms[atom as usize].ground && (self.generic[atom as usize] || self.enc.atom_var(atom).is_none()) {
            return;
        }
        let id = self.lit(atom, val) as usize;
        let round = self.stats.rounds;
        let l = &mut self.lits[id];
        if l.stamp != round {
            l.fresh = l.stamp + 1 != round;
            l.stamp = round;
            l.prev_owners = std::mem::take(&mut l.owners);
            sel.push(id as u32);
        }
        if let (Some(o), false) = (owner, l.ground) {
            if !l.fresh && !l.prev_owners.contains(&o) {
                l.fresh = true;
            }
            l.owners.push(o);
        }
    }

    fn form_value(&self, f: FId, memo: &mut FormMemo) -> bool {
        if let Some(v) = memo.get(f) {
            return v;
        }
        let v = match &self.st.forms[f as usize] {
            FNode::True => true,
            FNode::False => false,
            FNode::Atom(a) => self.atom_value(*a),
            FNode::Not(a) => !self.form_value(*a, memo),
            FNode::And(xs) => xs.iter().all(|&x| self.form_value(x, memo)),
            FNode::Or(xs) => xs.iter().any(|&x| self.form_value(x, memo)),
            FNode::Imp(a, b) => !self.form_value(*a, memo) || self.form_value(*b, memo),
            FNode::Iff(a, b) => self.form_value(*a, memo) == self.form_value(*b, memo),
        };
        memo.set(f, v);
        v
    }

    /// Literals that justify the value of a closed formula.
    fn justify_form(&self, f: FId, memo: &mut FormMemo, out: &mut Vec<(AtomId, bool)>) {
        let v = self.form_value(f, memo);
        match &self.st.forms[f as usize] {
            FNode::True | FNode::False => {}
            FNode::Atom(a) => out.push((*a, v)),
            FNode::Not(a) => self.justify_form(*a, memo, out),
            FNode::And(xs) | FNode::Or(xs) => {
                let all = matches!(&self.st.forms[f as usize], FNode::And(_)) == v;
                if all {
                    xs.iter().for_each(|&x| self.justify_form(x, memo, out));
                } else if let Some(&x) = xs.iter().find(|&&x| self.form_value(x, memo) == v) {
                    self.justify_form(x, memo, out);
                }
            }
            FNode::Imp(a, b) => {
                if !v {
                    self.justify_form(*a, memo, out);
                    self.justify_form(*b, memo, out);
                } else if self.form_value(*b, memo) {
                    self.justify_form(*b, memo, out);
                } else {
                    self.justify_form(*a, memo, out);
                }
            }
            FNode::Iff(a, b) => {
                self.justify_form(*a, memo, out);
                self.justify_form(*b, memo, out);
            }
        }
    }

    /// Find conflicts of the current model. The flag says that critical
    /// instances were added on the way, so that the model is out of date.
    fn gather(&mut self) -> (bool, bool) {
        let active: Vec<bool> = self
            .acts
            .iter()
            .map(|s| {
                let vals: Vec<bool> = s.ground.iter().map(|&a| self.atom_value(a)).collect();
                !eval(&self.type_info[&s.ty].shape, &vals)
            })
            .collect();
        self.generic.clear();
        self.generic.resize(self.st.atoms.len(), false);
        for (act, _) in self.acts.iter().zip(active.iter()).filter(|&(_, &a)| a) {
            for &a in &act.own {
                self.generic[a as usize] = true;
            }
        }
        // the variant of each instance that fits the model
        let n = self.insts.len();
        self.stats.visited += n + self.acts.len() + self.inputs.len();
        let before = self.stats.instances;
        let mut variant: Vec<usize> = vec![usize::MAX; n];
        let mut covered: FxHashSet<TermId> = FxHashSet::default();
        let t0 = Instant::now();
        for i in 0..n {
            if i % 256 == 0 && self.expired() {
                return (false, false);
            }
            if active.get(self.schemas[self.insts[i].schema as usize].act as usize).copied().unwrap_or(false) {
                variant[i] = self.variant(i, &active);
                covered.extend(self.insts[i].variants[variant[i]].nested[1..].iter().copied());
            }
        }
        // an active term that no instance of an active block looks after
        // (it is nested in a block whose root is not active) gets a schema
        // when there is nothing else to do
        let mut uncovered = Vec::new();
        for i in 0..active.len() {
            if active[i] && !self.act_schema[i] && !covered.contains(&self.act_term[i]) {
                uncovered.push(i);
            }
        }
        self.uncovered = uncovered;
        self.stats.variant_ms += t0.elapsed().as_millis();
        let t0 = Instant::now();
        if self.stats.instances != before {
            return (false, true);
        }
        // selected literals: of the input formulas,
        let mut sel: Vec<u32> = Vec::new();
        let mut memo = std::mem::take(&mut self.form_memo);
        memo.begin(self.st.forms.len());
        let mut just = Vec::new();
        for i in 0..self.inputs.len() {
            self.justify_form(self.inputs[i].form, &mut memo, &mut just);
        }
        self.form_memo = memo;
        for (a, v) in just.drain(..) {
            self.select(a, v, None, &mut sel);
        }
        // of the bodies of the witnesses,
        for i in 0..active.len() {
            if active[i] {
                continue;
            }
            let act = &self.acts[i];
            let vals: Vec<bool> = act.ground.iter().map(|&a| self.atom_value(a)).collect();
            let none = vec![false; vals.len()];
            let mut js = Vec::new();
            justify(&self.type_info[&act.ty].shape, &vals, &none, &mut js);
            let lits: Vec<(AtomId, bool)> = js.into_iter().map(|(occ, v)| (act.ground[occ as usize], v)).collect();
            for (a, v) in lits {
                self.select(a, v, None, &mut sel);
            }
        }
        // and of the instances
        for i in 0..n {
            if i % 256 == 0 && self.expired() {
                break;
            }
            if variant[i] == usize::MAX {
                continue;
            }
            let inst = &self.insts[i];
            let var = &inst.variants[variant[i]];
            let vals: Vec<bool> = var.gnd.iter().map(|&a| self.atom_value(a)).collect();
            let info = &self.type_info[&self.schemas[inst.schema as usize].ty];
            if eval(&info.shape, &vals) {
                continue; // not (yet) constrained by the SAT problem
            }
            let mut js = Vec::new();
            justify(&info.shape, &vals, &var.open, &mut js);
            js.sort_unstable();
            js.dedup();
            let lits: Vec<(AtomId, bool)> = js.into_iter().map(|(occ, v)| (var.pats[occ as usize], v)).collect();
            for (a, v) in lits {
                self.select(a, v, Some((i as u32, variant[i] as u32)), &mut sel);
            }
        }
        let round = self.stats.rounds;
        if self.opts.trace {
            eprintln!(
                "% round {}: {} of {} epsilon terms active, {} instances, {} selected literals",
                round,
                active.iter().filter(|&&a| a).count(),
                active.len(),
                n,
                sel.len()
            );
            for &l in &sel {
                let l = &self.lits[l as usize];
                eprintln!("%   {}{}", if l.val { "" } else { "~" }, self.st.show_atom(l.atom));
            }
        }

        self.stats.lit_ms += t0.elapsed().as_millis();
        let t0 = Instant::now();
        // fresh literals wait in a queue; they are expanded into pending
        // conflicts when the pool runs low
        for &a in &sel {
            let l = &self.lits[a as usize];
            if l.fresh && !l.queued && !(l.ground && l.partners.is_empty()) {
                let cost = if self.opts.cost_queue { self.atom_cost(l.atom) } else { 0 };
                self.lits[a as usize].queued = true;
                self.queue.push_back(a);
                if self.opts.cost_queue {
                    self.qheap.push(std::cmp::Reverse((cost, a)));
                }
            }
        }
        self.stats.unify_ms += t0.elapsed().as_millis();
        (true, false)
    }

    fn add_instance(&mut self, e: TermId, t: TermId) {
        if !self.done.insert((e, t)) {
            return;
        }
        if self.model_guided() {
            self.ensure_act(e);
        }
        let t0 = Instant::now();
        let f = self.st.critical(e, t);
        self.stats.t_crit += t0.elapsed().as_nanos();
        if self.opts.trace {
            eprintln!("% [{}] {} := {}   {}", self.stats.rounds, self.st.show_term(e), self.st.show_term(t), self.st.show_form(f));
        }
        self.instances.push((e, t, f));
        let t0 = Instant::now();
        self.enc.assert(self.st, f, true, None);
        self.stats.t_enc += t0.elapsed().as_nanos();
        let t0 = Instant::now();
        self.flush();
        self.stats.t_flush += t0.elapsed().as_nanos();
        self.stats.instances += 1;
    }

    /// Encode the input formulas. Called once, before `step`.
    pub fn start(&mut self) {
        // which types head a block of their own
        let nt = self.st.types.len();
        let (mut lifted, mut opaque) = (vec![false; nt], vec![false; nt]);
        for k in 0..nt as u32 {
            if !self.model_guided() || !self.st.types[k as usize].gamma {
                continue;
            }
            self.type_info(k);
            let info = &self.type_info[&k];
            for &t in &info.nested {
                let j = self.st.eps_type(t).unwrap() as usize;
                if info.liftable.contains(&t) {
                    lifted[j] = true;
                } else {
                    opaque[j] = true;
                }
            }
        }
        self.root_type = (0..nt).map(|k| !lifted[k] || opaque[k]).collect();
        self.nstart_types = nt;
        for i in 0..self.inputs.len() {
            self.enc.assert(self.st, self.inputs[i].form, true, None);
        }
        self.flush();
        self.initial = false;
    }

    /// Use resolution to find the critical instances. Refused (and the
    /// search stays as it is) if the lifted formulas do not match the
    /// input formulas.
    pub fn set_resolution(&mut self, lifted: Vec<Lifted>) -> bool {
        if lifted.len() != self.inputs.len() || lifted.iter().zip(self.inputs.iter()).any(|(l, i)| l.orig != i.form) {
            return false;
        }
        if self.opts.res_sos && !lifted.iter().any(|l| l.goal) {
            return false;
        }
        let mut p = Prover::new(self.st, &lifted, self.opts.res_max_weight, 20000, self.opts.res_sos);
        if self.opts.mix {
            p.set_hint_every(self.opts.mix_hints);
        }
        self.gvars = lifted.into_iter().map(|l| l.gvars).collect();
        self.res = Some(Box::new(p));
        true
    }

    /// Run Inst-Gen on the clauses (`epr`). Refused if the lifted formulas do
    /// not match the input formulas or their clauses have function symbols.
    pub fn set_ground(&mut self, lifted: Vec<Lifted>) -> bool {
        if lifted.len() != self.inputs.len() || lifted.iter().zip(self.inputs.iter()).any(|(l, i)| l.orig != i.form) {
            return false;
        }
        let clauses = crate::resolution::clausify(self.st, &lifted);
        let Some(g) = Ground::new(self.st, clauses, self.bot, self.opts.deadline) else { return false };
        self.gvars = lifted.into_iter().map(|l| l.gvars).collect();
        self.ground = Some(Box::new(g));
        true
    }

    /// Epsilon resolution on unit lemmas (`unit`). Refused if the lifted
    /// formulas do not match the input formulas.
    pub fn set_unit(&mut self, lifted: Vec<Lifted>) -> bool {
        if lifted.len() != self.inputs.len() || lifted.iter().zip(self.inputs.iter()).any(|(l, i)| l.orig != i.form) {
            return false;
        }
        let u = crate::unit::Units::new(
            self.st,
            &lifted,
            self.bot,
            self.opts.unit_weight,
            self.opts.unit_ratio,
            self.opts.unit_neg,
            self.opts.unit_size,
            self.opts.unit_lazy,
            self.opts.unit_vars,
        );
        self.gvars = lifted.into_iter().map(|l| l.gvars).collect();
        self.unit = Some(Box::new(u));
        true
    }

    /// Epsilon resolution on clauses (`eres`). Refused if the lifted
    /// formulas do not match the input formulas.
    pub fn set_eres(&mut self, lifted: Vec<Lifted>) -> bool {
        if lifted.len() != self.inputs.len() || lifted.iter().zip(self.inputs.iter()).any(|(l, i)| l.orig != i.form) {
            return false;
        }
        let e = crate::eres::Eres::new(self.st, &lifted, self.bot, self.opts.eres_weight, !self.opts.eres_nosel);
        self.gvars = lifted.into_iter().map(|l| l.gvars).collect();
        self.eres = Some(Box::new(e));
        true
    }

    pub fn eres_stats(&self) -> Option<String> {
        self.eres.as_ref().map(|u| format!("{:?}", u.stats))
    }

    /// A slice of `eres`, as `unit_step`.
    fn eres_step(&mut self) -> Step {
        if self.expired() {
            return Step::Done(Outcome::Timeout);
        }
        self.stats.rounds += 1;
        let slice = Instant::now() + std::time::Duration::from_millis(20);
        let until = self.opts.deadline.map_or(slice, |d| d.min(slice));
        let st = &mut *self.st;
        let e = self.eres.as_mut().unwrap();
        match e.step(st, until) {
            crate::eres::EStatus::Running => Step::Continue,
            crate::eres::EStatus::Saturated => Step::Stopped,
            crate::eres::EStatus::Refuted(pairs) => {
                for (e, t) in pairs {
                    self.add_instance(e, t);
                }
                let t0 = Instant::now();
                let r = self.sat.solve();
                self.stats.sat_ms += t0.elapsed().as_millis();
                match r {
                    Some(false) => Step::Done(Outcome::Proved),
                    None => Step::Done(Outcome::Timeout),
                    Some(true) => {
                        eprintln!("% eres: refutation, but its critical instances are satisfiable (a bug)");
                        Step::Stopped
                    }
                }
            }
        }
    }

    pub fn unit_stats(&self) -> Option<String> {
        self.unit.as_ref().map(|u| format!("{:?}", u.stats))
    }

    /// A slice of `unit`: facts are taken for about 20 ms; on a
    /// refutation, its pairs become critical formulas for the solver.
    fn unit_step(&mut self) -> Step {
        if self.expired() {
            return Step::Done(Outcome::Timeout);
        }
        self.stats.rounds += 1;
        let slice = Instant::now() + std::time::Duration::from_millis(20);
        let until = self.opts.deadline.map_or(slice, |d| d.min(slice));
        let st = &mut *self.st;
        let u = self.unit.as_mut().unwrap();
        match u.step(st, until) {
            crate::unit::UStatus::Running => Step::Continue,
            crate::unit::UStatus::Saturated => Step::Stopped,
            crate::unit::UStatus::Refuted(pairs) => {
                for (e, t) in pairs {
                    self.add_instance(e, t);
                }
                let t0 = Instant::now();
                let r = self.sat.solve();
                self.stats.sat_ms += t0.elapsed().as_millis();
                match r {
                    Some(false) => Step::Done(Outcome::Proved),
                    None => Step::Done(Outcome::Timeout),
                    Some(true) => {
                        eprintln!("% unit: refutation, but its critical instances are satisfiable (a bug)");
                        Step::Stopped
                    }
                }
            }
        }
    }

    pub fn ground_stats(&self) -> Option<String> {
        self.ground.as_ref().map(|g| format!("{:?}", g.stats))
    }

    /// A round of `epr`; on a refutation, the instances of
    /// its core become critical formulas for the main solver.
    fn ground_step(&mut self) -> Step {
        if self.expired() {
            return Step::Done(Outcome::Timeout);
        }
        self.stats.rounds += 1;
        let g = self.ground.as_mut().unwrap();
        match g.round(self.st, self.opts.batch) {
            GStatus::Running => Step::Continue,
            // Inst-Gen saturation (Ganzinger and Korovin): every selected
            // literal is true in a model of the grounded instances, and every
            // conflict between selected literals has its instances made, so
            // the clauses are satisfiable. They are the clausal form of the
            // refutation set, with Skolem constants for the epsilon terms of
            // existential force (and the equality axioms are among them), so
            // the problem is satisfiable too, unless `sat_answer` is off.
            GStatus::Satisfiable if self.opts.sat_answer => Step::Done(Outcome::Satisfiable),
            GStatus::Satisfiable => Step::Stopped,
            GStatus::Refuted => {
                let core = g.core(self.st);
                let chains: Vec<(u32, Vec<(u32, TermId)>)> = core
                    .iter()
                    .map(|(c, sigma)| {
                        let cl = g.clause(*c);
                        (cl.input, cl.vmap.iter().copied().zip(sigma.iter().copied()).collect())
                    })
                    .collect();
                for (input, vals) in chains {
                    self.add_chain(input, &vals);
                }
                let t0 = Instant::now();
                let r = self.sat.solve();
                self.stats.sat_ms += t0.elapsed().as_millis();
                match r {
                    Some(false) => Step::Done(Outcome::Proved),
                    None => Step::Done(Outcome::Timeout),
                    Some(true) => {
                        if self.opts.trace {
                            eprintln!("% ground refutation, but its critical instances are satisfiable");
                        }
                        Step::Stopped
                    }
                }
            }
        }
    }

    pub fn res_stats(&self) -> Option<&ResStats> {
        self.res.as_ref().map(|p| &p.stats)
    }

    /// The critical formulas that instantiate input formula `input` with
    /// these values of its lifted variables, outer variables first.
    fn add_chain(&mut self, input: u32, vals: &[(u32, TermId)]) {
        let val: FxHashMap<u32, TermId> = vals.iter().copied().collect();
        for (e, t) in chain(self.st, &self.gvars[input as usize], &val) {
            self.add_instance(e, t);
        }
    }

    /// The proof with lemmas of the resolution refutation. A derived clause
    /// `C(x1..xn)` that is a step has epsilon terms of its own, those of the
    /// closed formula `! [x1..xn] : C` (a block of universal quantifiers,
    /// outer variables first), and the step is the ground formula
    /// `C(e1..en)`. A parent `P` of an inference gives the instance
    /// `P(s1..sm)` that the inference uses (the images of its variables, at
    /// the values of the clause's; a variable that the refutation leaves
    /// open at `bot`), which follows from `P` at its own epsilon terms by a
    /// chain of critical instances, as for an input formula. A derived
    /// clause that is not a step is expanded into its parents, as in the
    /// flat form, within each step that uses it. `ProofForm::Lemmas` makes
    /// every derived clause a step; `Compact` only those for which it costs
    /// less (`lemma_pays`). The premises of each step are made a smaller
    /// core, as for the flat form, and each step is checked by the RUP
    /// checker (whatever `certify` says: the SAT solver never saw these
    /// steps); `None` if one fails (a bug) or time runs out.
    fn lemma_proof(&mut self) -> Option<Proof> {
        let all = self.opts.proof_form == ProofForm::Lemmas;
        let deadline = self.opts.deadline;
        let stop = || deadline.map_or(false, |d| Instant::now() >= d);
        let prover = self.res.as_ref()?;
        let dag = prover.refutation(self.st)?;
        let n = dag.len();
        let root = n - 1;
        let clauses: Vec<FId> = dag.iter().map(|node| prover.clause_formula(self.st, &node.lits)).collect();
        let bot = self.bot;
        // the variables that occur in each clause
        let occurs: Vec<Vec<bool>> = dag
            .iter()
            .map(|node| {
                let mut o = vec![false; node.nvars as usize];
                let mut vs = Vec::new();
                for &(a, _) in &node.lits {
                    for &t in self.st.atoms[a as usize].args.iter() {
                        vars_in(self.st, t, &mut vs);
                    }
                }
                for v in vs {
                    if let Some(x) = o.get_mut(v as usize) {
                        *x = true;
                    }
                }
                o
            })
            .collect();
        // the instances at which each clause is needed, and by which step
        let mut need: Vec<Vec<(Vec<TermId>, usize)>> = vec![Vec::new(); n];
        let mut need_set: Vec<FxHashSet<(Vec<TermId>, usize)>> = vec![FxHashSet::default(); n];
        need[root].push((vec![bot; dag[root].nvars as usize], root));
        let mut is_step = vec![false; n];
        let mut forms: Vec<(FId, FId, Vec<u32>)> = vec![(Store::FALSE, Store::FALSE, Vec::new()); n];
        let mut cites: Vec<(Vec<usize>, Vec<usize>, Vec<usize>)> = vec![(Vec::new(), Vec::new(), Vec::new()); n];
        let mut core: Vec<(TermId, TermId, FId)> = Vec::new();
        let mut core_of: FxHashMap<(TermId, TermId), usize> = FxHashMap::default();
        for j in (0..n).rev() {
            if stop() {
                return None;
            }
            let node = &dag[j];
            let entries = std::mem::take(&mut need[j]);
            let distinct: FxHashSet<&Vec<TermId>> = entries.iter().map(|e| &e.0).collect();
            is_step[j] = j == root || all || (distinct.len() >= 2 && {
                // a step if it costs less than the expansion at each use
                let at: Vec<Vec<TermId>> = distinct.iter().map(|&s| s.clone()).collect();
                self.lemma_pays(&dag, &occurs, clauses[j], j, &at, &core_of)
            });
            let uses: Vec<(Vec<TermId>, usize)> = if is_step[j] {
                let clause = if j == root { Store::FALSE } else { clauses[j] };
                let vars: Vec<u32> = (0..node.nvars).filter(|&v| occurs[j][v as usize]).collect();
                // its epsilon terms, inner ones first
                let mut form = clause;
                let mut gv = Vec::with_capacity(vars.len());
                for &v in vars.iter().rev() {
                    let neg = self.st.f_not(form);
                    let e = self.st.epsilon(v, neg, true);
                    form = self.st.subst1(form, v, e);
                    gv.push((v, e));
                }
                gv.reverse();
                if !self.st.form_is_ground(form) {
                    return None;
                }
                // the values of its variables
                let mut val: FxHashMap<u32, TermId> = FxHashMap::default();
                for &(v, e) in &gv {
                    let x = {
                        let env = |w: u32| val.get(&w).copied();
                        self.st.subst_term(e, &env, &mut FxHashMap::default())
                    };
                    val.insert(v, x);
                }
                // the steps that use it get its instances
                for (sigma, owner) in &entries {
                    if *owner != j {
                        let vals: FxHashMap<u32, TermId> = (0..sigma.len() as u32).zip(sigma.iter().copied()).collect();
                        let pairs = chain(self.st, &gv, &vals);
                        add_crit(self.st, &mut core, &mut core_of, pairs, &mut cites[*owner].2);
                        cites[*owner].1.push(j);
                    }
                }
                forms[j] = (form, clause, vars);
                vec![((0..node.nvars).map(|v| val.get(&v).copied().unwrap_or(bot)).collect(), j)]
            } else {
                entries
            };
            // the parents, at the instances these use
            for (sigma, owner) in uses {
                for (src, img) in &node.parents {
                    let theta: Vec<TermId> = {
                        let env = |w: u32| Some(sigma.get(w as usize).copied().unwrap_or(bot));
                        let mut memo = FxHashMap::default();
                        img.iter().map(|&t| self.st.subst_term(t, &env, &mut memo)).collect()
                    };
                    match src {
                        DagParent::Input { input, vmap } => {
                            cites[owner].0.push(*input as usize);
                            let vals: FxHashMap<u32, TermId> = vmap.iter().copied().zip(theta.iter().copied()).collect();
                            let pairs = chain(self.st, &self.gvars[*input as usize], &vals);
                            add_crit(self.st, &mut core, &mut core_of, pairs, &mut cites[owner].2);
                        }
                        DagParent::Derived(p) => {
                            // the variables that do not occur do not matter
                            let theta: Vec<TermId> =
                                theta.iter().enumerate().map(|(v, &t)| if occurs[*p][v] { t } else { bot }).collect();
                            if need_set[*p].insert((theta.clone(), owner)) {
                                need[*p].push((theta, owner));
                            }
                        }
                    }
                }
            }
        }
        // the steps, each after those it cites
        let mut step_of = vec![usize::MAX; n];
        let mut steps: Vec<LemmaStep> = Vec::new();
        for j in 0..n {
            if !is_step[j] {
                continue;
            }
            let (mut inputs, cited, mut insts) = std::mem::take(&mut cites[j]);
            let mut cited: Vec<usize> = cited.iter().map(|&c| step_of[c]).collect();
            for v in [&mut inputs, &mut cited, &mut insts] {
                v.sort_unstable();
                v.dedup();
            }
            let (form, clause, vars) = std::mem::take(&mut forms[j]);
            step_of[j] = steps.len();
            steps.push(LemmaStep { form, clause, vars, inputs, steps: cited, insts });
        }
        // from the last step back, the premises of each step that is still
        // cited: a core under assumptions, made smaller while time allows
        // (as for the flat form), then checked by RUP
        let m = steps.len();
        let mut live = vec![false; m];
        live[m - 1] = true;
        let budget = Instant::now() + std::time::Duration::from_millis(1000);
        let until = deadline.map_or(budget, |d| d.min(budget));
        let (mut lemmas, mut nclauses) = (0, 0);
        for k in (0..m).rev() {
            if !live[k] {
                continue;
            }
            let prem: Vec<FId> = steps[k]
                .inputs
                .iter()
                .map(|&i| self.inputs[i].form)
                .chain(steps[k].steps.iter().map(|&c| steps[c].form))
                .chain(steps[k].insts.iter().map(|&x| core[x].2))
                .collect();
            let keep: Vec<bool> = {
                let mut enc = Encoder::new();
                let mut sat: Sat = cadical::Solver::new();
                sat.set_callbacks(Some(Callbacks { deadline }));
                let sels: Vec<i32> = prem
                    .iter()
                    .map(|&f| {
                        let g = enc.new_var();
                        enc.assert(self.st, f, true, Some(g));
                        g
                    })
                    .collect();
                enc.assert(self.st, steps[k].form, false, None);
                for c in enc.out.drain(..) {
                    sat.add_clause(c);
                }
                match failed(&mut sat, &sels) {
                    Some(on) => {
                        let on: FxHashSet<i32> = shrink(&mut sat, on, until).into_iter().collect();
                        sels.iter().map(|g| on.contains(g)).collect()
                    }
                    None => vec![true; sels.len()],
                }
            };
            let (ni, nc) = (steps[k].inputs.len(), steps[k].steps.len());
            let st = &mut steps[k];
            st.inputs = st.inputs.iter().enumerate().filter(|&(x, _)| keep[x]).map(|(_, &i)| i).collect();
            st.steps = st.steps.iter().enumerate().filter(|&(x, _)| keep[ni + x]).map(|(_, &c)| c).collect();
            st.insts = st.insts.iter().enumerate().filter(|&(x, _)| keep[ni + nc + x]).map(|(_, &c)| c).collect();
            let mut enc = Encoder::new();
            for &i in &steps[k].inputs {
                enc.assert(self.st, self.inputs[i].form, true, None);
            }
            for &c in &steps[k].steps {
                enc.assert(self.st, steps[c].form, true, None);
            }
            for &x in &steps[k].insts {
                enc.assert(self.st, core[x].2, true, None);
            }
            enc.assert(self.st, steps[k].form, false, None);
            let clauses: Vec<Vec<i32>> = enc.out.drain(..).collect();
            nclauses += clauses.len();
            match crate::check::refute(&clauses, 2_000_000, &stop) {
                Some(l) => lemmas += l,
                None => {
                    if self.opts.trace {
                        eprintln!("% lemma step {} does not check: {}", k, self.st.show_form(steps[k].form));
                    }
                    return None;
                }
            }
            for c in steps[k].steps.clone() {
                live[c] = true;
            }
        }
        // the steps still cited, and their critical instances, renumbered
        let mut new_step = vec![usize::MAX; m];
        let mut new_inst = vec![usize::MAX; core.len()];
        let mut kept_core = Vec::new();
        let mut kept = Vec::new();
        for (k, mut st) in steps.into_iter().enumerate() {
            if !live[k] {
                continue;
            }
            st.steps = st.steps.iter().map(|&c| new_step[c]).collect();
            for x in st.insts.iter_mut() {
                if new_inst[*x] == usize::MAX {
                    new_inst[*x] = kept_core.len();
                    kept_core.push(core[*x]);
                }
                *x = new_inst[*x];
            }
            new_step[k] = kept.len();
            kept.push(st);
        }
        let mut inputs: Vec<usize> = kept.iter().flat_map(|s| s.inputs.iter().copied()).collect();
        inputs.sort_unstable();
        inputs.dedup();
        let total = core.len();
        Some(Proof {
            inputs,
            core: kept_core,
            total_instances: total,
            checked: Some(lemmas),
            clauses: nclauses,
            lemmas: kept,
            derived: n,
        })
    }

    /// `Compact`: does a step for derived clause `j`, used at the instances
    /// `at`, cost less than expanding it at each? In records, roughly: the
    /// critical instances that the expansion adds to `known`, against those
    /// of its own expansion at its epsilon terms and of the chains to `at`,
    /// with three records for the choice axiom of each of its variables.
    fn lemma_pays(
        &mut self,
        dag: &[crate::resolution::DagNode],
        occurs: &[Vec<bool>],
        clause: FId,
        j: usize,
        at: &[Vec<TermId>],
        known: &FxHashMap<(TermId, TermId), usize>,
    ) -> bool {
        const LIMIT: usize = 50_000;
        let inline = self.expansion_cost(dag, occurs, j, at, known, LIMIT);
        if inline >= LIMIT {
            return true;
        }
        let vars = occurs[j].iter().filter(|&&o| o).count();
        // its epsilon terms (the same as `lemma_proof` makes), and their values
        let mut form = clause;
        let mut gv = Vec::with_capacity(vars);
        for v in (0..dag[j].nvars).rev().filter(|&v| occurs[j][v as usize]) {
            let neg = self.st.f_not(form);
            let e = self.st.epsilon(v, neg, true);
            form = self.st.subst1(form, v, e);
            gv.push((v, e));
        }
        gv.reverse();
        let mut val: FxHashMap<u32, TermId> = FxHashMap::default();
        for &(v, e) in &gv {
            let x = {
                let env = |w: u32| val.get(&w).copied();
                self.st.subst_term(e, &env, &mut FxHashMap::default())
            };
            val.insert(v, x);
        }
        let mut cost = 3 * vars + 1;
        for sigma in at {
            let vals: FxHashMap<u32, TermId> = (0..sigma.len() as u32).zip(sigma.iter().copied()).collect();
            cost += chain(self.st, &gv, &vals).len();
        }
        if cost >= inline {
            return false;
        }
        let own: Vec<TermId> = (0..dag[j].nvars).map(|v| val.get(&v).copied().unwrap_or(self.bot)).collect();
        cost += self.expansion_cost(dag, occurs, j, &[own], known, inline - cost);
        cost < inline
    }

    /// The critical instances, not in `known`, that expanding derived clause
    /// `j` at the instances `at` into the input formulas needs (at most
    /// `limit`).
    fn expansion_cost(
        &mut self,
        dag: &[crate::resolution::DagNode],
        occurs: &[Vec<bool>],
        j: usize,
        at: &[Vec<TermId>],
        known: &FxHashMap<(TermId, TermId), usize>,
        limit: usize,
    ) -> usize {
        let bot = self.bot;
        let mut seen: FxHashSet<(usize, Vec<TermId>)> = FxHashSet::default();
        let mut new: FxHashSet<(TermId, TermId)> = FxHashSet::default();
        let mut todo: Vec<(usize, Vec<TermId>)> = at.iter().map(|s| (j, s.clone())).collect();
        while let Some((c, sigma)) = todo.pop() {
            if !seen.insert((c, sigma.clone())) {
                continue;
            }
            for (src, img) in &dag[c].parents {
                let theta: Vec<TermId> = {
                    let env = |w: u32| Some(sigma.get(w as usize).copied().unwrap_or(bot));
                    let mut memo = FxHashMap::default();
                    img.iter().map(|&t| self.st.subst_term(t, &env, &mut memo)).collect()
                };
                match src {
                    DagParent::Input { input, vmap } => {
                        let vals: FxHashMap<u32, TermId> = vmap.iter().copied().zip(theta.iter().copied()).collect();
                        for p in chain(self.st, &self.gvars[*input as usize], &vals) {
                            if !known.contains_key(&p) && new.insert(p) && new.len() >= limit {
                                return limit;
                            }
                        }
                    }
                    DagParent::Derived(p) => {
                        let theta: Vec<TermId> =
                            theta.iter().enumerate().map(|(v, &t)| if occurs[*p][v] { t } else { bot }).collect();
                        todo.push((*p, theta));
                    }
                }
            }
            if seen.len() > 4 * limit {
                return limit;
            }
        }
        new.len()
    }

    /// A slice of the resolution strategy.
    fn res_step(&mut self) -> Step {
        if self.expired() {
            return Step::Done(Outcome::Timeout);
        }
        self.stats.rounds += 1;
        let mut until = Instant::now() + std::time::Duration::from_millis(20);
        if let Some(d) = self.opts.deadline {
            until = until.min(d);
        }
        let prover = self.res.as_mut().unwrap();
        match prover.run(self.st, until) {
            Status::Running => Step::Continue,
            Status::Saturated => Step::Stopped,
            Status::Refuted => {
                if self.opts.proof_form != ProofForm::Flat {
                    if let Some(p) = self.lemma_proof() {
                        self.lemma_result = Some(p);
                        return Step::Done(Outcome::Proved);
                    }
                    if self.opts.trace {
                        eprintln!("% no proof with lemmas: the flat form instead");
                    }
                }
                let prover = self.res.as_mut().unwrap();
                let Some(inst) = prover.instances(self.st, self.bot, 200_000) else { return Step::Stopped };
                for (input, vals) in inst {
                    self.add_chain(input, &vals);
                }
                let t0 = Instant::now();
                let r = self.sat.solve();
                self.stats.sat_ms += t0.elapsed().as_millis();
                match r {
                    Some(false) => Step::Done(Outcome::Proved),
                    None => Step::Done(Outcome::Timeout),
                    Some(true) => {
                        if self.opts.trace {
                            eprintln!("% resolution refutation, but its critical instances are satisfiable");
                        }
                        Step::Stopped
                    }
                }
            }
        }
    }

    /// One round: a SAT call, then the instances its model asks for.
    pub fn step(&mut self) -> Step {
        if self.ground.is_some() {
            return self.ground_step();
        }
        if self.unit.is_some() {
            return self.unit_step();
        }
        if self.eres.is_some() {
            return self.eres_step();
        }
        if self.res.is_some() && !self.opts.mix {
            return self.res_step();
        }
        if self.expired() {
            return Step::Done(Outcome::Timeout);
        }
        if self.res.is_some() && !self.res_stopped {
            if let Some(done) = self.mix_res_slice() {
                return done;
            }
        }
        let w0 = self.model_work();
        let r = self.model_round();
        self.last_round_work = self.model_work() - w0;
        self.stats.model_work += self.last_round_work;
        r
    }

    /// Work done so far by the model-guided search, in counted operations,
    /// weighted to follow its time: items `gather` visits, SAT variables per
    /// solver call, a quarter of the scans, unifications and instances, and
    /// a sixteenth of the match steps of the lemma (and hint) joins. (Fitted
    /// on 165 problems: the work per millisecond then varies by a factor of
    /// 1.9 between quartiles, against 15 unweighted; the joins on 183 more,
    /// where counting each step whole bought 150000 units of resolution per
    /// round with steps that take a few milliseconds.)
    fn model_work(&self) -> u64 {
        let s = &self.stats;
        (s.visited + s.sat_vars + s.join_steps / 16 + (s.scanned + s.specialized + s.unifications + s.instances + s.insts) / 4) as u64
    }

    /// `mix`: resolution for about as long as the last model round took,
    /// measured in counted work, not time, so that a run does not depend
    /// on the machine's load: 3/2 units of resolution work per unit of
    /// model work (both do about as many per millisecond then, on the
    /// median problem), and at least 10000 (about 10 ms).
    fn mix_res_slice(&mut self) -> Option<Step> {
        let t0 = Instant::now();
        let budget = (self.last_round_work * 3 / 2).max(10_000);
        let prover = self.res.as_mut().unwrap();
        let w0 = prover.work();
        let status = prover.run_work(self.st, budget, self.opts.deadline);
        self.stats.res_work += prover.work() - w0;
        self.stats.res_ms += t0.elapsed().as_millis();
        match status {
            Status::Running => None,
            Status::Saturated => {
                self.res_stopped = true;
                None
            }
            Status::Refuted => {
                self.res_stopped = true;
                self.stats.res_refuted = true;
                if self.opts.proof_form != ProofForm::Flat {
                    if let Some(p) = self.lemma_proof() {
                        self.lemma_result = Some(p);
                        return Some(Step::Done(Outcome::Proved));
                    }
                    if self.opts.trace {
                        eprintln!("% no proof with lemmas: the flat form instead");
                    }
                }
                let inst = self.res.as_ref().unwrap().instances(self.st, self.bot, 200_000)?;
                for (input, vals) in inst {
                    self.add_chain(input, &vals);
                }
                None // the next SAT call decides
            }
        }
    }

    /// `mix`: the ground instances of the lemmas that the model makes
    /// false, each literal an atom of the SAT problem: the input instances
    /// behind each are added, as critical formulas, which the model must
    /// then satisfy. Unit lemmas come first, all of them every round; the
    /// non-unit ones only when the units give nothing, round-robin. Both
    /// under a budget of match attempts and of new instances per round.
    /// Whether unit lemmas gave instances.
    fn lemma_conflicts(&mut self) -> bool {
        let Some(p) = self.res.as_ref() else { return false };
        let new = p.derived_lemmas(self.lemma_scan, self.opts.lemma_lits);
        self.lemma_scan = p.nclauses();
        self.stats.lemmas += new.len();
        for c in new {
            if p.lits(c).0.len() == 1 {
                self.lemmas.push(c);
            } else {
                self.long_lemmas.push(c);
            }
        }
        const BUDGET: usize = 256;
        const STEPS: usize = 100_000;
        let mut steps: usize = STEPS;
        let mut found: Vec<(u32, Vec<TermId>)> = Vec::new();
        let units = std::mem::take(&mut self.lemmas);
        self.scan_lemmas(&units, 0, &mut steps, &mut found, BUDGET);
        self.lemmas = units;
        let from_units = !found.is_empty();
        if found.is_empty() && !self.long_lemmas.is_empty() {
            let long = std::mem::take(&mut self.long_lemmas);
            self.lemma_cursor = self.scan_lemmas(&long, self.lemma_cursor, &mut steps, &mut found, BUDGET);
            self.long_lemmas = long;
        }
        self.stats.join_steps += STEPS - steps;
        for (c, sigma) in found {
            if self.opts.lemma_terms {
                if self.lemma_terms_of(c) {
                    let gv = self.lemma_gv[&c].clone();
                    let vals: FxHashMap<u32, TermId> = (0..sigma.len() as u32).zip(sigma.iter().copied()).collect();
                    for (e, t) in chain(self.st, &gv, &vals) {
                        self.add_instance(e, t);
                        self.stats.lemma_crit += 1;
                    }
                    self.stats.lemma_insts += 1;
                }
                continue;
            }
            let bot = self.bot;
            let inst = self.res.as_ref().unwrap().instances_of(self.st, c, sigma, bot, 10_000);
            if let Some(inst) = inst {
                for (input, vals) in inst {
                    self.add_chain(input, &vals);
                }
                self.stats.lemma_insts += 1;
            }
        }
        from_units
    }

    /// `mix` with `lemma_terms`: give derived clause `c`, and the derived
    /// clauses behind it that have none yet, epsilon terms of their own, as
    /// `lemma_proof` does for a step: those of `! [x1..xn] : C`, outer
    /// variables first. For each, add the critical formulas from which it
    /// follows at its terms: a chain per parent, from the parent's own terms
    /// (an input formula's, or a lemma's) to the instance the inference
    /// uses. An instance of `c` then costs one chain from its terms.
    /// False if a clause cannot be given terms (it should not happen).
    fn lemma_terms_of(&mut self, c: u32) -> bool {
        if self.lemma_gv.contains_key(&c) {
            return true;
        }
        let bot = self.bot;
        let (nodes, clauses) = {
            let p = self.res.as_ref().unwrap();
            let known = &self.lemma_gv;
            let nodes = p.derivation(self.st, c, &|x| known.contains_key(&x));
            let clauses: Vec<FId> = nodes.iter().map(|n| p.clause_formula(self.st, &n.lits)).collect();
            (nodes, clauses)
        };
        for (node, clause) in nodes.into_iter().zip(clauses) {
            // its variables, those that occur in it
            let mut vs = Vec::new();
            for &(a, _) in &node.lits {
                for &t in self.st.atoms[a as usize].args.iter() {
                    vars_in(self.st, t, &mut vs);
                }
            }
            vs.sort_unstable();
            vs.dedup();
            // its epsilon terms, inner ones first
            let mut form = clause;
            let mut gv = Vec::with_capacity(vs.len());
            for &v in vs.iter().rev() {
                let neg = self.st.f_not(form);
                let e = self.st.epsilon(v, neg, true);
                form = self.st.subst1(form, v, e);
                gv.push((v, e));
            }
            gv.reverse();
            if !self.st.form_is_ground(form) {
                return false;
            }
            // the values of its variables
            let mut val: FxHashMap<u32, TermId> = FxHashMap::default();
            for &(v, e) in &gv {
                let x = {
                    let env = |w: u32| val.get(&w).copied();
                    self.st.subst_term(e, &env, &mut FxHashMap::default())
                };
                val.insert(v, x);
            }
            // its parents at the instances the inference uses there
            let mut pairs = Vec::new();
            for (src, img) in &node.parents {
                let theta: Vec<TermId> = {
                    let env = |w: u32| Some(val.get(&w).copied().unwrap_or(bot));
                    let mut memo = FxHashMap::default();
                    img.iter().map(|&t| self.st.subst_term(t, &env, &mut memo)).collect()
                };
                match src {
                    LemmaParent::Input { input, vmap } => {
                        let vals: FxHashMap<u32, TermId> = vmap.iter().copied().zip(theta.iter().copied()).collect();
                        pairs.extend(chain(self.st, &self.gvars[*input as usize], &vals));
                    }
                    LemmaParent::Clause(q) => {
                        let Some(gq) = self.lemma_gv.get(q) else { return false };
                        let gq = gq.clone();
                        let vals: FxHashMap<u32, TermId> = (0..theta.len() as u32).zip(theta.iter().copied()).collect();
                        pairs.extend(chain(self.st, &gq, &vals));
                    }
                }
            }
            for (e, t) in pairs {
                self.add_instance(e, t);
                self.stats.lemma_crit += 1;
            }
            self.stats.lemma_terms += 1;
            self.lemma_gv.insert(node.id, gv);
        }
        self.lemma_gv.contains_key(&c)
    }

    /// `mix`: the waiting derived clauses of resolution that the model
    /// makes false (some ground instance over atoms of the SAT problem has
    /// every literal false) become hints, which resolution gives sooner.
    /// Scanned round-robin under a budget of match attempts per round.
    fn hint_given(&mut self) {
        let Some(p) = self.res.as_ref() else { return };
        let n = p.nclauses();
        if n == 0 {
            return;
        }
        const STEPS: usize = 50_000;
        let mut steps = STEPS;
        let start = self.hint_cursor % n;
        let mut found = Vec::new();
        let mut bind: Vec<Option<TermId>> = Vec::new();
        let mut trail: Vec<u32> = Vec::new();
        let mut i = 0;
        while i < n && steps > 0 {
            let c = ((start + i) % n) as u32;
            i += 1;
            let p = self.res.as_ref().unwrap();
            if !p.hintable(c) {
                continue;
            }
            let (lits, nvars) = p.lits(c);
            let mut lits = lits.to_vec();
            lits.sort_by_key(|&(a, _)| std::cmp::Reverse(self.atom_cost(a)));
            bind.clear();
            bind.resize(nvars as usize, None);
            trail.clear();
            let mut out = Vec::new();
            self.lemma_join(c, &lits, 0, &mut bind, &mut trail, &mut steps, &mut out, 1);
            if !out.is_empty() {
                found.push(c);
            }
        }
        self.hint_cursor = (start + i) % n;
        self.stats.join_steps += STEPS - steps;
        let p = self.res.as_mut().unwrap();
        for c in found {
            p.hint(c);
        }
    }

    /// `mix`: scan `lemmas` from index `start` round-robin for new false
    /// instances, into `found`; the index to start from next time.
    fn scan_lemmas(
        &mut self,
        lemmas: &[u32],
        start: usize,
        steps: &mut usize,
        found: &mut Vec<(u32, Vec<TermId>)>,
        budget: usize,
    ) -> usize {
        let n = lemmas.len();
        if n == 0 {
            return 0;
        }
        let start = start % n;
        let mut bind: Vec<Option<TermId>> = Vec::new();
        let mut trail: Vec<u32> = Vec::new();
        for i in 0..n {
            let c = lemmas[(start + i) % n];
            let (lits, nvars) = self.res.as_ref().unwrap().lits(c);
            let mut lits = lits.to_vec();
            // most constrained literal first
            lits.sort_by_key(|&(a, _)| std::cmp::Reverse(self.atom_cost(a)));
            bind.clear();
            bind.resize(nvars as usize, None);
            trail.clear();
            let mut out = Vec::new();
            self.lemma_join(c, &lits, 0, &mut bind, &mut trail, steps, &mut out, budget - found.len());
            for sigma in out {
                if self.lemma_done.insert((c, sigma.clone())) {
                    found.push((c, sigma));
                }
            }
            if found.len() >= budget || *steps == 0 {
                return (start + i + 1) % n;
            }
        }
        start
    }

    /// `mix`: extend `bind` so that literals `k..` of lemma `c` become
    /// atoms of the SAT problem that the model makes false; each complete,
    /// new substitution goes to `out` (at most `max_out`).
    #[allow(clippy::too_many_arguments)]
    fn lemma_join(
        &self,
        c: u32,
        lits: &[(AtomId, bool)],
        k: usize,
        bind: &mut Vec<Option<TermId>>,
        trail: &mut Vec<u32>,
        steps: &mut usize,
        out: &mut Vec<Vec<TermId>>,
        max_out: usize,
    ) {
        if out.len() >= max_out || *steps == 0 {
            return;
        }
        if k == lits.len() {
            let sigma: Vec<TermId> = bind.iter().map(|b| b.unwrap_or(self.bot)).collect();
            if !self.lemma_done.contains(&(c, sigma.clone())) {
                out.push(sigma);
            }
            return;
        }
        let (pat, sign) = lits[k];
        let falsified = |a: AtomId| self.enc.atom_var(a).is_some() && self.atom_value(a) != sign;
        match crate::resolution::find_atom_instance(self.st, pat, bind) {
            // every variable bound: one candidate, looked up
            Ok(Some(a)) => {
                *steps -= 1;
                if falsified(a) {
                    self.lemma_join(c, lits, k + 1, bind, trail, steps, out, max_out);
                }
                return;
            }
            Ok(None) => return, // not an atom of the SAT problem
            Err(()) => {}
        }
        let pred = self.st.atoms[pat as usize].pred;
        let Some(atoms) = self.atoms_by_pred.get(&pred) else { return };
        for &a in atoms {
            if *steps == 0 || out.len() >= max_out {
                return;
            }
            *steps -= 1;
            if !self.st.atoms[a as usize].ground || !falsified(a) {
                continue;
            }
            let mark = trail.len();
            if crate::resolution::match_atom(self.st, pat, a, bind, trail) {
                self.lemma_join(c, lits, k + 1, bind, trail, steps, out, max_out);
            }
            while trail.len() > mark {
                let v = trail.pop().unwrap();
                bind[v as usize] = None;
            }
        }
    }

    /// A round of the model-guided search: a SAT call, then the instances
    /// its model asks for.
    fn model_round(&mut self) -> Step {
        self.stats.rounds += 1;
        self.stats.sat_vars += self.enc.nvars as usize;
        let t0 = Instant::now();
        let r = self.sat.solve();
        self.stats.sat_ms += t0.elapsed().as_millis();
        match r {
            None => return Step::Done(Outcome::Timeout),
            Some(false) => return Step::Done(Outcome::Proved),
            Some(true) => {}
        }
        let nv = self.enc.nvars as usize;
        self.model.clear();
        self.model.push(false);
        for v in 1..=nv {
            self.model.push(self.sat.value(v as i32).unwrap_or(false));
        }
        if self.opts.mix && self.opts.mix_hints > 0 && !self.res_stopped {
            self.hint_given();
        }
        let t0 = Instant::now();
        let (_, changed) = self.gather();
        self.stats.select_ms += t0.elapsed().as_millis();
        if changed {
            return Step::Continue;
        }
        // unit lemma instances take the round, like the conflicts above;
        // non-unit ones come in addition to the batch
        if self.opts.mix && self.lemma_conflicts() {
            return Step::Continue;
        }
        let t0 = Instant::now();
        // the batch starts small and doubles every round up to its limit
        let batch = self.opts.batch.min(16usize << self.stats.rounds.min(20));
        let mut added = 0;
        let want = 2 * batch + 256;
        self.process_queue(want);
        let mut learned = 0;
        while added < batch && !self.expired() {
            let p = match self.pop_pending() {
                Some(p) => p,
                None => {
                    self.process_queue(want);
                    match self.pop_pending() {
                        Some(p) => p,
                        None => break,
                    }
                }
            };
            if self.opts.learn > 0 && learned < LEARN_PER_ROUND && self.learn(p) {
                learned += 1;
            }
            let Some(key) = self.resolve_pending(p) else { continue };
            let n = self.stats.instances + self.stats.insts;
            self.add_inst(key);
            if self.stats.instances + self.stats.insts != n {
                added += 1;
            }
        }
        if added == 0 && learned == 0 && !self.expired() {
            if !self.uncovered.is_empty() {
                for i in std::mem::take(&mut self.uncovered) {
                    let (e, k) = (self.act_term[i], self.acts[i].ty);
                    self.add_schema(e, k, i as u32);
                }
                return Step::Continue;
            }
            // before giving up, look at the activity of every term
            if !self.all_tracked {
                self.all_tracked = true;
                let n = self.acts.len();
                let terms: Vec<TermId> = self.seen_terms.iter().copied().collect();
                for t in terms {
                    if self.st.eps_type(t).map_or(false, |k| self.st.types[k as usize].gamma) {
                        self.ensure_act(t);
                    }
                }
                if self.acts.len() != n {
                    return Step::Continue;
                }
            }
            if self.res.is_some() && !self.res_stopped {
                return Step::Continue; // `mix`: resolution goes on
            }
            // no conflict left proves nothing (the weight bound and the
            // selection make this search incomplete): only this strategy
            // stops, and the others go on (`epr` may find the problem
            // satisfiable, resolution may refute it)
            return Step::Stopped;
        }
        self.stats.add_ms += t0.elapsed().as_millis();
        Step::Continue
    }

    /// The certified proof, once `step` has returned `Proved`.
    pub fn proof(&mut self) -> Proof {
        let t0 = Instant::now();
        let proof = self.certify();
        self.stats.certify_ms = t0.elapsed().as_millis();
        proof
    }

    /// Extract the instances actually used and independently check the
    /// propositional refutation.
    fn certify(&mut self) -> Proof {
        if let Some(p) = self.lemma_result.take() {
            return p; // checked step by step as it was built
        }
        let total = self.instances.len();
        // 1. a core of the inputs and instances, with a fresh solver under
        // assumptions; then a smaller one, while time allows
        let mut core: Vec<usize> = (0..total).collect();
        let mut inputs: Vec<usize> = (0..self.inputs.len()).collect();
        if self.opts.core {
            let mut enc = Encoder::new();
            let mut sat: Sat = cadical::Solver::new();
            sat.set_callbacks(Some(Callbacks { deadline: self.opts.deadline }));
            let mut sels = Vec::with_capacity(self.inputs.len() + total);
            for inp in self.inputs {
                let g = enc.new_var();
                enc.assert(self.st, inp.form, true, Some(g));
                sels.push(g);
            }
            for &(_, _, f) in &self.instances {
                let g = enc.new_var();
                enc.assert(self.st, f, true, Some(g));
                sels.push(g);
            }
            for c in enc.out.drain(..) {
                sat.add_clause(c);
            }
            if let Some(on) = failed(&mut sat, &sels) {
                let budget = Instant::now() + std::time::Duration::from_millis(1000);
                let until = self.opts.deadline.map_or(budget, |d| d.min(budget));
                let on = shrink(&mut sat, on, until);
                let on: FxHashSet<i32> = on.into_iter().collect();
                let n = self.inputs.len();
                inputs = (0..n).filter(|&i| on.contains(&sels[i])).collect();
                core = (0..total).filter(|&i| on.contains(&sels[n + i])).collect();
            }
        }
        let core_inst: Vec<(TermId, TermId, FId)> = core.iter().map(|&i| self.instances[i]).collect();
        self.stats.core_lemma =
            core_inst.iter().filter(|&&(e, _, _)| self.st.eps_type(e).map_or(false, |k| k as usize >= self.nstart_types)).count();
        let mut proof = Proof { inputs, core: core_inst, total_instances: total, checked: None, clauses: 0, lemmas: Vec::new(), derived: 0 };
        if !self.opts.certify {
            return proof;
        }
        // 2. rebuild the core with the trusted constructor, re-encode from
        // scratch; at the deadline the proof stays unchecked
        let deadline = self.opts.deadline;
        let stop = || deadline.map_or(false, |d| Instant::now() >= d);
        let mut enc = Encoder::new();
        for &i in &proof.inputs {
            enc.assert(self.st, self.inputs[i].form, true, None);
        }
        for &(e, t, f) in &proof.core {
            if stop() {
                return proof;
            }
            let again = self.st.critical(e, t);
            assert_eq!(again, f, "critical instance is not reproduced by the constructor");
            enc.assert(self.st, again, true, None);
        }
        let clauses: Vec<Vec<i32>> = enc.out.drain(..).collect();
        proof.clauses = clauses.len();
        // 3. refute them again, trusting only the unit-propagation checker
        proof.checked = crate::check::refute(&clauses, 2_000_000, &stop);
        proof
    }

    pub fn pool_size(&self) -> usize {
        self.pool.len()
    }

    pub fn natoms(&self) -> usize {
        self.enc.natoms()
    }
    pub fn nclauses(&self) -> usize {
        self.enc.nclauses
    }
}

/// The assumptions that the solver used to refute `on`, if it is refuted.
/// The critical instances that take a formula from the epsilon terms of
/// its lifted variables `gv` (outer ones first, each with the outer
/// variables free) to the values `vals` (a variable without one keeps its
/// epsilon term): `(epsilon term, witness)` pairs, outer ones first.
pub(crate) fn chain(st: &mut Store, gv: &[(u32, TermId)], vals: &FxHashMap<u32, TermId>) -> Vec<(TermId, TermId)> {
    let mut out = Vec::new();
    let mut cur: FxHashMap<u32, TermId> = FxHashMap::default();
    for &(b, g) in gv {
        let gi = {
            let env = |v: u32| cur.get(&v).copied();
            st.subst_term(g, &env, &mut FxHashMap::default())
        };
        if !st.is_ground(gi) {
            break; // cannot happen: outer variables come first
        }
        match vals.get(&b) {
            Some(&t) if t != gi => {
                out.push((gi, t));
                cur.insert(b, t);
            }
            _ => {
                cur.insert(b, gi);
            }
        }
    }
    out
}

/// The critical instances of `pairs`, added to `core` unless they are
/// there (`core_of`), and their indices to `out`.
fn add_crit(
    st: &mut Store,
    core: &mut Vec<(TermId, TermId, FId)>,
    core_of: &mut FxHashMap<(TermId, TermId), usize>,
    pairs: Vec<(TermId, TermId)>,
    out: &mut Vec<usize>,
) {
    for (e, t) in pairs {
        let k = match core_of.get(&(e, t)) {
            Some(&k) => k,
            None => {
                let f = st.critical(e, t);
                core.push((e, t, f));
                core_of.insert((e, t), core.len() - 1);
                core.len() - 1
            }
        };
        out.push(k);
    }
}

/// Atom `x` (of bank `b`) under the unifier, its variables renumbered as
/// in `Unifier::resolve`.
fn resolve_atom(
    st: &mut Store,
    u: &Unifier,
    x: AtomId,
    b: u8,
    names: &mut FxHashMap<(u32, u8), u32>,
    memo: &mut FxHashMap<(TermId, u8), TermId>,
) -> AtomId {
    let pred = st.atoms[x as usize].pred;
    let args = st.atoms[x as usize].args.clone();
    let new: Vec<TermId> = args.iter().map(|&t| u.resolve_memo(st, t, b, names, memo)).collect();
    st.atom(pred, new)
}

/// The formula of shape `s` at the atoms `atoms` (per occurrence), with
/// the atom `p` replaced by the constant `pv`, simplified.
fn shape_form(st: &mut Store, s: &Shape, atoms: &[AtomId], p: AtomId, pv: bool) -> FId {
    let konst = |b: bool| if b { Store::TRUE } else { Store::FALSE };
    match s {
        Shape::Const(b) => konst(*b),
        Shape::Atom(i) => {
            let a = atoms[*i as usize];
            if a == p {
                konst(pv)
            } else {
                st.f_atom(a)
            }
        }
        Shape::Not(a) => {
            let x = shape_form(st, a, atoms, p, pv);
            f_neg(st, x)
        }
        Shape::And(xs) | Shape::Or(xs) => {
            let and = matches!(s, Shape::And(_));
            // the absorbing constant, and the neutral one
            let (zero, one) = (konst(!and), konst(and));
            let mut ys = Vec::with_capacity(xs.len());
            for x in xs {
                let y = shape_form(st, x, atoms, p, pv);
                if y == zero {
                    return zero;
                }
                if y != one && !ys.contains(&y) {
                    ys.push(y);
                }
            }
            if and {
                st.f_and(ys)
            } else {
                st.f_or(ys)
            }
        }
        Shape::Imp(a, b) => {
            let x = shape_form(st, a, atoms, p, pv);
            let y = shape_form(st, b, atoms, p, pv);
            if x == Store::FALSE || y == Store::TRUE || x == y {
                Store::TRUE
            } else if x == Store::TRUE {
                y
            } else if y == Store::FALSE {
                f_neg(st, x)
            } else {
                st.f_imp(x, y)
            }
        }
        Shape::Iff(a, b) => {
            let x = shape_form(st, a, atoms, p, pv);
            let y = shape_form(st, b, atoms, p, pv);
            if x == y {
                Store::TRUE
            } else if x == Store::TRUE {
                y
            } else if y == Store::TRUE {
                x
            } else if x == Store::FALSE {
                f_neg(st, y)
            } else if y == Store::FALSE {
                f_neg(st, x)
            } else {
                st.f_iff(x, y)
            }
        }
    }
}

/// `~x`, simplified.
fn f_neg(st: &mut Store, x: FId) -> FId {
    if x == Store::TRUE {
        Store::FALSE
    } else if x == Store::FALSE {
        Store::TRUE
    } else if let FNode::Not(y) = st.forms[x as usize] {
        y
    } else {
        st.f_not(x)
    }
}

/// `x | y`, simplified: disjunctions flattened, duplicates dropped, the
/// disjuncts sorted, and `TRUE` if some disjunct occurs with its negation.
fn f_or2(st: &mut Store, x: FId, y: FId) -> FId {
    let mut xs: Vec<FId> = Vec::new();
    for f in [x, y] {
        let part: Vec<FId> = match &st.forms[f as usize] {
            FNode::Or(ys) => ys.to_vec(),
            FNode::False => Vec::new(),
            _ => vec![f],
        };
        for g in part {
            if g == Store::TRUE {
                return Store::TRUE;
            }
            if !xs.contains(&g) {
                xs.push(g);
            }
        }
    }
    for &g in &xs {
        if let FNode::Not(h) = st.forms[g as usize] {
            if xs.contains(&h) {
                return Store::TRUE;
            }
        }
    }
    // in one order, so that the resolvent of a conflict is the same from
    // either side
    xs.sort_unstable();
    st.f_or(xs)
}

/// Atom occurrences of `f`.
fn atom_count(st: &Store, f: FId) -> usize {
    match &st.forms[f as usize] {
        FNode::True | FNode::False => 0,
        FNode::Atom(_) => 1,
        FNode::Not(a) => atom_count(st, *a),
        FNode::And(xs) | FNode::Or(xs) => xs.iter().map(|&x| atom_count(st, x)).sum(),
        FNode::Imp(a, b) | FNode::Iff(a, b) => atom_count(st, *a) + atom_count(st, *b),
    }
}

/// Does `f` mention an epsilon term of universal force?
fn form_mentions_gamma(st: &Store, f: FId, seen: &mut FxHashSet<TermId>) -> bool {
    fn term(st: &Store, t: TermId, seen: &mut FxHashSet<TermId>) -> bool {
        if !seen.insert(t) {
            return false;
        }
        st.eps_type(t).map_or(false, |j| st.types[j as usize].gamma) || st.args(t).iter().any(|&a| term(st, a, seen))
    }
    match &st.forms[f as usize] {
        FNode::True | FNode::False => false,
        FNode::Atom(a) => st.atoms[*a as usize].args.iter().any(|&t| term(st, t, seen)),
        FNode::Not(a) => form_mentions_gamma(st, *a, seen),
        FNode::And(xs) | FNode::Or(xs) => xs.iter().any(|&x| form_mentions_gamma(st, x, seen)),
        FNode::Imp(a, b) | FNode::Iff(a, b) => form_mentions_gamma(st, *a, seen) || form_mentions_gamma(st, *b, seen),
    }
}

/// The variables of `f`, added to `out`.
fn form_vars(st: &Store, f: FId, out: &mut Vec<u32>) {
    if st.form_is_ground(f) {
        return;
    }
    match &st.forms[f as usize] {
        FNode::True | FNode::False => {}
        FNode::Atom(a) => st.atoms[*a as usize].args.iter().for_each(|&t| vars_in(st, t, out)),
        FNode::Not(a) => form_vars(st, *a, out),
        FNode::And(xs) | FNode::Or(xs) => xs.iter().for_each(|&x| form_vars(st, x, out)),
        FNode::Imp(a, b) | FNode::Iff(a, b) => {
            form_vars(st, *a, out);
            form_vars(st, *b, out);
        }
    }
}

/// The variables of `t`, added to `out`.
fn vars_in(st: &Store, t: TermId, out: &mut Vec<u32>) {
    if st.is_ground(t) {
        return;
    }
    match &st.terms[t as usize].node {
        TermNode::Var(v) => out.push(*v),
        TermNode::App(_, args) => args.iter().for_each(|&a| vars_in(st, a, out)),
    }
}

fn failed(sat: &mut Sat, on: &[i32]) -> Option<Vec<i32>> {
    if sat.solve_with(on.iter().copied()) == Some(false) {
        Some(on.iter().copied().filter(|&g| sat.failed(g)).collect())
    } else {
        None
    }
}

/// A smaller refuted set of assumptions than `on`, until `until`: the core
/// of the core, then without each member in turn that is not needed.
fn shrink(sat: &mut Sat, mut on: Vec<i32>, until: Instant) -> Vec<i32> {
    while Instant::now() < until {
        match failed(sat, &on) {
            Some(f) if f.len() < on.len() => on = f,
            _ => break,
        }
    }
    let cands = on.clone();
    for x in cands {
        if Instant::now() >= until {
            break;
        }
        if !on.contains(&x) {
            continue;
        }
        let rest: Vec<i32> = on.iter().copied().filter(|&y| y != x).collect();
        if let Some(f) = failed(sat, &rest) {
            on = f;
        }
    }
    on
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
        FNode::Imp(a, b) | FNode::Iff(a, b) => occurs_outside(st, *a, n, own) || occurs_outside(st, *b, n, own),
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
            let new: Vec<TermId> = args.iter().map(|&a| pattern_term(st, a, params, liftable, templates, memo)).collect();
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
                if i == usize::MAX {
                    app
                } else {
                    st.var(i as u32)
                }
            } else {
                app
            }
        }
    };
    memo.insert(t, r);
    r
}
