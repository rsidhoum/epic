//! `fifo` and `cost`: model-guided instance generation, in the style of
//! Inst-Gen but over epsilon terms.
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
//! SAT problem by its grounding with the designated closed term `bot` (the
//! first constant, or another one with `gt=`, or one per inferred sort
//! with `gts`, see `grounding`), as a chain of critical formulas. Whether
//! a nested epsilon term currently acts as a universal quantifier (it is
//! active, so its variable is kept) or as a witness (it is not, so the
//! variable is put back to the nested term) depends on M: this gives the
//! *variants* of an instance.
//!
//! For the current variant of an instance of an active schema we *select*
//! literals that justify its matrix in M; so we do for the input formulas
//! and for the bodies of the terms that are not active (those are
//! witnesses). Where M leaves a choice, an instance takes the justification
//! with the fewest open literals, or the best one by a list of criteria
//! (`sel=`, see `shape::Criteria`); with literal activity (`actN`, as
//! iProver's), it gives up first the literals that have made many
//! instances. A *conflict* is a pair of selected literals of opposite sign
//! that unify, and asks for a more specific instance. Which literals unify
//! is computed once, when a literal is first met. Each round looks only at
//! literals that are newly selected (or selected by a new instance), and
//! each (instance, literal, partner) triple is recorded once, as a pending
//! conflict in a pool. The pool is consumed in batches, alternately the
//! cheapest and the oldest pending conflict, or from the queues of a plan
//! (`q=`, see `conflict`), and a pending conflict is only turned into an
//! instance when it is taken. With learning restarts (`learnN`), the
//! instances, the selection and the conflicts are forgotten at growing
//! intervals, and the search starts again from the most general
//! instances, in the SAT problem it has built. With soft assumptions
//! (`soft`), the SAT solver is asked for a model that keeps the literals
//! selected in the last one where it can, so that the selection moves
//! only where the new instances force it to.
//!
//! With native equality, unit superposition between the selected literals
//! asks for instances too (see `equality`); with `nofacts` it is left out.
//!
//! An epsilon term of a raw type (the type of a term written in the
//! input, when the problem has the schemas of its epsilon terms, see
//! `crate::raw`) is a plain function term here: it heads no schema, it is
//! no variable of one, and it is never active, so that its atoms are
//! selected like the others. The critical formulas that a refutation
//! needs of it are instances of those schemas (not to be confused with
//! the schemas of this module), which are formulas of the problem: their
//! quantifiers are epsilon terms that head schemas as above.
//!
//! Without conflicts the search would give up. Before it does, it gives a
//! schema to the active terms that no instance looks after, and tracks the
//! activity of every term (normally only roots of blocks, nested terms of
//! instances and targets of critical instances are tracked); only when that
//! changes nothing is the search saturated. A saturation proves nothing;
//! with `model`, on a problem where `herbrand` applies, two structures on
//! the closed terms of the lifted inputs are then tried: the last model of
//! the SAT solver (`herbrand::structure`), and the one that the selected
//! literals give, as in Inst-Gen (`selected_structure`). The answer is
//! satisfiable if `model::check` accepts one of them.
//!
//! With `resN`, `eres` runs in turn with the search, on its SAT problem
//! (see `comb`).

mod comb;
mod conflict;
mod equality;
mod grounding;
mod lambda;
mod schema;
mod shape;
mod subsume;

use crate::herbrand;
use crate::index::fingerprint::Index;
use crate::index::pdtree::PDTree;
use crate::model::{self, Checked, Structure};
use crate::problem::{Problem, Using};
use crate::queues::{Class, Crit, Plan, Queues};
use crate::refutation::{Pair, Refutation};
use crate::store::{AtomId, FId, FNode, Store, SymId, TermId};
use crate::strategy::{Outcome, Search, Step};
use crate::subsorts::{self, Subsorts};
use crate::tptp;
use crate::unify::Unifier;
pub use comb::Comb;
use conflict::{Lit, Pending};
use equality::Equality;
pub use grounding::Grounding;
use lambda::Lambdas;
use rustc_hash::{FxHashMap, FxHashSet};
use schema::{Act, Inst, Key, Schema, TypeInfo};
pub use shape::Criteria;
use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};
use subsume::Subsumers;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options {
    /// The most instances added per round: the SAT solver is called once
    /// per this many instances (`--batch`, or `batchN` of the strategy).
    pub batch: usize,
    /// The constant that grounds the instances (see `grounding`).
    pub grounding: Grounding,
    /// A grounding term per inferred sort, taken by `grounding` among the
    /// constants of the sort (see `grounding::by_sort`); not with equality.
    pub sorts: bool,
    /// The heaviest witness of a critical formula (`--max-weight`, or `wN`
    /// of the strategy).
    pub max_weight: u32,
    /// Cheapest conflicts taken per oldest one (`--age-ratio`, or `rN` of
    /// the strategy); with `cost`, cheapest literals expanded too.
    pub age_ratio: usize,
    /// Expand queued literals cheapest first (alternating with the oldest,
    /// as for conflicts), instead of in the order they were selected.
    pub cheapest_first: bool,
    /// Dismatching constraints: an instance made from another blocks its
    /// own instances there (see `conflict`).
    pub dismatching: bool,
    /// Literal activity, if not 0: where the model leaves a choice, an
    /// instance gives up a selected literal for every this many instances
    /// that the literal has made (see `select_in_instances`).
    pub activity: u32,
    /// If not empty: where the model leaves a choice, the justification
    /// is chosen by these criteria on its literals (see `shape`).
    pub selection: Criteria,
    /// If set: the pending conflicts are taken from these queues, in place
    /// of the cheapest and the oldest in turn (see `conflict`).
    pub plan: Option<Plan>,
    /// Learning restarts, if not 0: once this many instances are made, the
    /// search starts again from the most general instances, with the SAT
    /// problem it has built (see `restart`).
    pub learn: u32,
    /// The interval between restarts grows by this factor.
    pub learn_factor: u32,
    /// Soft assumptions: the SAT solver is asked for a model that keeps
    /// the literals selected in the last one, where it can.
    pub soft: bool,
    /// An instance that is a tautology, or that an instance with fewer
    /// literals subsumes, is not added (see `subsume`).
    pub subsumption: bool,
    /// Once saturated, check the structures that the last model gives
    /// (see the head of the module).
    pub model: bool,
    /// With native equality, no unit superposition among the selected
    /// literals (no facts, no clashes): congruence closure alone refutes
    /// the models (see `equality`).
    pub nofacts: bool,
}

/// The settings of `fifo` and `cost`, for the usage text.
pub const SETTINGS: &str = "\
fifo:wN, cost:wN
            heaviest witness (400, or --max-weight)
fifo:rN, cost:rN
            cheapest conflicts taken per oldest one
            (1, or --age-ratio); for cost, also
            cheapest literals expanded per oldest
fifo:axioms, cost:axioms
            equality by its axioms
fifo:nofacts, cost:nofacts
            no unit superposition among the
            selected literals: congruence closure
            alone refutes the models (enough on
            ground problems)
fifo:dism, cost:dism
            dismatching constraints: an instance
            made from another blocks the instances
            of itself that a later conflict of the
            other one asks for
fifo:actN, cost:actN
            literal activity: a selected literal
            that made N instances is given up for
            another one true in the model
fifo:sel=L, cost:sel=L
            where the model leaves a choice, take
            the literals best by the list L of +c
            or -c, in turn (more, or fewer, is
            better), c among sign (positive),
            ground, prop, num_var, num_symb, depth
            and conj_symb (a conjecture symbol),
            as iProver's --inst_lit_sel
fifo:q=PLAN, cost:q=PLAN
            the conflicts wait in the queues of
            PLAN, written as for eres:q=, in place
            of the cheapest and the oldest in turn
            (1w/1age). Criteria of the two literals
            in conflict: w (the cost), sym, vars,
            maxlit, far; of the instance asked for:
            depth (conflicts from the most general
            one), lits (atoms of its block); the
            classes unit and goal (a block of a
            conjecture)
fifo:learnN, cost:learnN
            learning restarts: after N instances,
            start again from the most general ones,
            keeping the SAT problem, as iProver's
            --inst_learning_loop_flag
fifo:lfN, cost:lfN
            the instances between two restarts grow
            by the factor N (2)
fifo:batchN, cost:batchN
            call the SAT solver once per N
            instances, as --batch N does for all
            strategies, or iProver's
            --inst_solver_per_active
fifo:soft, cost:soft
            soft assumptions: the SAT solver keeps
            the selected literals true where it
            can, as iProver's --soft_assumptions
fifo:subs, cost:subs
            an instance that is a tautology, or
            that an instance with fewer literals
            subsumes, is not added, as iProver's
            --inst_subs_new
fifo:gt=G, cost:gt=G
            ground the instances with G: first (the
            first constant), new (a new constant),
            cmax, cmin (the constant most, or least,
            frequent in the conjecture), max, min
            (in the problem), as E's --satcheck
fifo:gts, cost:gts
            infer sorts, and ground the variables
            of each sort with its own term, taken by
            gt=G among the constants of the sort, as
            iProver's --sub_typing; not with
            equality; with model, a term of another
            sort than its place reads as that term
fifo:model, cost:model
            once no conflict is left, without
            function symbols: the last SAT model,
            then the one of the selected literals,
            as a structure on the closed terms, is
            a model of the problem if it passes the
            check by evaluation
fifo:resN, cost:resN
            eres in turn with the search, on its SAT
            problem, as iProver's --comb_mode with
            --res_to_prop_solver active: a turn of
            eres gives N clauses and adds them, with
            their variables at one constant, to the
            SAT problem; then the search makes a
            round. The proofs certify the critical
            formulas of both searches. Not with gt=;
            a higher-order problem gets the search
            alone
";

/// What the strategy string sets: `fifo` or `cost`, and their settings.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Settings {
    /// `cost`: see `Options::cheapest_first`.
    pub cheapest_first: bool,
    /// Reason about equality with its axioms, not natively.
    pub axioms: bool,
    /// See `Options::dismatching`.
    pub dismatching: bool,
    /// See `Options::activity`.
    pub activity: u32,
    /// See `Options::selection`.
    pub selection: Criteria,
    /// See `Options::plan`.
    pub plan: Option<Plan>,
    /// See `Options::learn`.
    pub learn: u32,
    /// See `Options::learn_factor`; 0 for the default, 2.
    pub learn_factor: u32,
    /// See `Options::batch`; 0 for that of the command line.
    pub batch: u32,
    /// See `Options::max_weight`; 0 for that of the command line.
    pub max_weight: u32,
    /// See `Options::age_ratio`; none for that of the command line.
    pub age_ratio: Option<u32>,
    /// See `Options::grounding`.
    pub grounding: Grounding,
    /// See `Options::sorts`.
    pub sorts: bool,
    /// See `Options::soft`.
    pub soft: bool,
    /// See `Options::subsumption`.
    pub subsumption: bool,
    /// See `Options::model`.
    pub model: bool,
    /// See `Options::nofacts`.
    pub nofacts: bool,
    /// If not 0: `eres` runs in turn with the search, on its SAT problem,
    /// this many given clauses a turn (see `comb`).
    pub res: u32,
}

impl Settings {
    /// Reads a setting of the strategy string (`axioms`, `dism`, `act500`,
    /// `sel=+sign-num_var`, `q=4w/1age`); false if it is not one of `fifo`
    /// and `cost`.
    pub fn set(&mut self, s: &str) -> bool {
        if let Some(list) = s.strip_prefix("sel=") {
            let Some(c) = Criteria::parse(list) else { return false };
            self.selection = c;
            return true;
        }
        if let Some(g) = s.strip_prefix("gt=") {
            let Some(g) = Grounding::parse(g) else { return false };
            // with `res`, both searches ground at the same constant
            if self.res > 0 && g != Grounding::First {
                return false;
            }
            self.grounding = g;
            return true;
        }
        if let Some(plan) = s.strip_prefix("q=") {
            self.plan = Plan::parse(plan).filter(conflict::fits);
            return self.plan.is_some();
        }
        match crate::strategy::setting(s) {
            ("axioms", None) => self.axioms = true,
            ("dism", None) => self.dismatching = true,
            ("soft", None) => self.soft = true,
            ("subs", None) => self.subsumption = true,
            ("model", None) => self.model = true,
            ("nofacts", None) => self.nofacts = true,
            ("gts", None) => self.sorts = true,
            ("act", Some(n)) if n > 0 => self.activity = n,
            ("learn", Some(n)) if n > 0 => self.learn = n,
            ("lf", Some(n)) if n > 0 => self.learn_factor = n,
            ("batch", Some(n)) if n > 0 => self.batch = n,
            ("w", Some(n)) if n > 0 => self.max_weight = n,
            ("r", Some(n)) => self.age_ratio = Some(n),
            ("res", Some(n)) if n > 0 && self.grounding == Grounding::First => self.res = n,
            _ => return false,
        }
        true
    }

    /// The name of the strategy, `fifo` or `cost`, and the settings that
    /// `set` reads to make these.
    pub fn settings(&self) -> (&'static str, Vec<String>) {
        let name = if self.cheapest_first { "cost" } else { "fifo" };
        let flags = [
            (self.axioms, "axioms"),
            (self.dismatching, "dism"),
            (self.soft, "soft"),
            (self.subsumption, "subs"),
            (self.model, "model"),
            (self.nofacts, "nofacts"),
            (self.sorts, "gts"),
        ];
        let mut out: Vec<String> = flags.iter().filter(|f| f.0).map(|f| f.1.to_string()).collect();
        let numbers = [
            (self.max_weight, "w"),
            (self.activity, "act"),
            (self.learn, "learn"),
            (self.learn_factor, "lf"),
            (self.batch, "batch"),
            (self.res, "res"),
        ];
        out.extend(numbers.iter().filter(|n| n.0 != 0).map(|n| format!("{}{}", n.1, n.0)));
        out.extend(self.age_ratio.map(|n| format!("r{n}")));
        if !self.selection.is_empty() {
            out.push(format!("sel={}", self.selection));
        }
        if self.grounding != Grounding::First {
            out.push(format!("gt={}", self.grounding));
        }
        out.extend(self.plan.map(|plan| format!("q={plan}")));
        (name, out)
    }
}

#[derive(Default, Debug)]
struct Stats {
    scanned: usize,
    specialized: usize,
    unifications: usize,
    /// Instances that a dismatching constraint blocked.
    dismatched: usize,
    /// Justifications of instances that literal activity changed.
    moved: usize,
    /// Justifications that the selection by criteria changed.
    reselected: usize,
    /// Pending conflicts that no queue of the plan takes.
    unqueued: usize,
    /// Learning restarts.
    restarts: usize,
    /// Soft assumptions made, and given up.
    assumed: usize,
    unassumed: usize,
    /// New instances left out as tautologies, or as subsumed.
    tautologies: usize,
    subsumed: usize,
    /// New instances left out: a witness is heavier than the weight bound.
    heavy: usize,
    /// With `model`: the structures checked.
    structures: usize,
}

pub struct InstGen<'a> {
    r: Refutation<'a>,
    problem: &'a Problem,
    opts: Options,
    /// Native equality.
    eq: Option<Equality>,
    /// The input formulas not used.
    left_out: Vec<bool>,
    /// Lambda terms as witnesses.
    lambdas: Option<Lambdas>,
    stats: Stats,

    // Epsilon terms and their schemas (see `schema`).
    type_info: FxHashMap<u32, TypeInfo>,
    /// Types whose closed terms head a block of their own (the others only
    /// occur as generalizable nested terms of another type).
    root_type: Vec<bool>,
    acts: Vec<Act>,
    act_of: FxHashMap<TermId, u32>,
    schemas: Vec<Schema>,
    insts: Vec<Inst>,
    inst_keys: FxHashSet<Key>,
    /// With dismatching constraints: per schema, the instances made from
    /// conflicts, numbered in `made_from`, which holds the instance each
    /// was made from.
    made: FxHashMap<u32, PDTree>,
    made_from: Vec<u32>,
    /// Nested terms of a schema at its root: generic elements.
    default_chain: FxHashSet<TermId>,
    seen_terms: FxHashSet<TermId>,
    /// The input formulas are being added.
    initial: bool,
    /// Set when the fallback has tracked the activity of all terms; new
    /// terms are tracked as they come from then on.
    all_tracked: bool,

    /// The symbols of the conjectures, if the selection or the plan asks
    /// for them.
    conj: FxHashSet<SymId>,
    /// The epsilon types of the conjectures, if the plan asks for them.
    goal_types: FxHashSet<u32>,

    // The current model.
    /// Active terms without a schema.
    uncovered: Vec<usize>,
    /// Atoms about the generic element of an active term.
    generic: Vec<bool>,
    form_memo: FormMemo,

    // Selected literals and their conflicts (see `conflict`).
    lits: Vec<Lit>,
    lit_of: FxHashMap<(AtomId, bool), u32>,
    /// Literals by predicate and sign, indexed by their fingerprints.
    lit_index: FxHashMap<(u32, bool), Index>,
    unifier: Unifier,
    /// Fresh literals not yet expanded into pending conflicts, by age and
    /// by cost (a literal is in both; `Lit::queued` says it still waits).
    queue: VecDeque<u32>,
    queue_by_cost: BinaryHeap<Reverse<(u32, u32)>>,
    queue_picks: usize,
    /// Pending conflicts, `None` once taken; and their numbers by cost.
    pool: Vec<Option<Pending>>,
    pool_by_cost: BinaryHeap<Reverse<(u32, usize)>>,
    /// Those not taken yet.
    pool_live: usize,
    /// Where the oldest one is to be looked for.
    pool_oldest: usize,
    pool_picks: usize,
    /// With a plan: the queues of the pending conflicts, by their numbers
    /// in `pool`, in place of `pool_by_cost` and the oldest.
    queues: Option<Queues>,
    /// With learning restarts: the instances made since the last start
    /// that call for the next one, the instances at that start, and the
    /// critical formulas and lemmas of the SAT problem then.
    learn_bound: usize,
    learn_base: usize,
    learn_sat: (usize, usize),
    /// With soft assumptions: the grounded literals selected in the last
    /// model.
    hints: Vec<(AtomId, bool)>,
    /// With the simplification of new instances: the instances by their
    /// clauses.
    subsumers: Option<Subsumers>,
    /// With `model`: the model, once checked.
    model: Option<Checked>,
    /// With `resN`: the critical formulas that only `eres` has added to
    /// the SAT problem, and the atoms that came with them. They are new
    /// to this search: once it makes one of them itself, it registers the
    /// terms as it does for any critical formula (see `comb`).
    foreign: FxHashMap<Pair, FId>,
    foreign_atoms: FxHashSet<AtomId>,
    /// How many of those formulas it has made itself.
    taken: usize,
    /// The subformulas of the critical formula whose atoms are looked up
    /// in `foreign_atoms`.
    walked: FxHashSet<FId>,
    /// With `gts`, on a problem without equality: the inferred sorts, and
    /// the grounding term of each.
    sorted: Option<(Subsorts, Vec<TermId>)>,
}

/// Are the closed terms `tuple` an instance of the arguments `pattern`?
/// A term of the pattern that is no variable must be the term itself.
fn instance_of(st: &Store, pattern: &[TermId], tuple: &[TermId]) -> bool {
    let mut bound: Vec<(u32, TermId)> = Vec::new();
    pattern.iter().zip(tuple).all(|(&p, &t)| match st.is_var(p) {
        Some(v) => match bound.iter().find(|b| b.0 == v) {
            Some(b) => b.1 == t,
            None => {
                bound.push((v, t));
                true
            }
        },
        None => p == t,
    })
}

/// The rank of the worst literal of a justification (see `Criteria`).
fn worst(ranks: &[u64], just: &[(u32, bool)]) -> u64 {
    just.iter().map(|x| ranks[x.0 as usize]).max().unwrap_or(0)
}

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

impl<'a> Search<'a> for InstGen<'a> {
    fn step(&mut self) -> Step {
        if self.r.config.expired() {
            return Step::Done(Outcome::Timeout);
        }
        self.round()
    }

    fn refutation(&mut self) -> &mut Refutation<'a> {
        &mut self.r
    }

    fn model(&mut self) -> Option<Checked> {
        self.model.take()
    }

    fn statistics(&self) -> String {
        format!(
            "schemas {} instances {} conflicts {} {:?}",
            self.schemas.len(),
            self.insts.len(),
            self.pool.len(),
            self.stats
        ) + &self
            .lambdas
            .as_ref()
            .map_or_else(String::new, |l| format!(" guesses {} unfoldings {}", l.guesses, l.unfoldings))
            + &self.eq.as_ref().map_or_else(String::new, Equality::statistics)
            + &self.sorts_statistics()
    }
}

impl<'a> InstGen<'a> {
    /// `lambdas`: the lambda terms of the problem are witnesses.
    pub fn new(r: Refutation<'a>, opts: Options, using: Using, problem: &'a Problem, lambdas: bool) -> Self {
        let mut me = InstGen {
            r,
            problem,
            opts,
            eq: None,
            left_out: Vec::new(),
            lambdas: None,
            stats: Stats::default(),
            type_info: FxHashMap::default(),
            root_type: Vec::new(),
            acts: Vec::new(),
            act_of: FxHashMap::default(),
            schemas: Vec::new(),
            insts: Vec::new(),
            inst_keys: FxHashSet::default(),
            made: FxHashMap::default(),
            made_from: Vec::new(),
            default_chain: FxHashSet::default(),
            seen_terms: FxHashSet::default(),
            initial: true,
            all_tracked: false,
            conj: FxHashSet::default(),
            goal_types: FxHashSet::default(),
            uncovered: Vec::new(),
            generic: Vec::new(),
            form_memo: FormMemo::default(),
            lits: Vec::new(),
            lit_of: FxHashMap::default(),
            lit_index: FxHashMap::default(),
            unifier: Unifier::default(),
            queue: VecDeque::new(),
            queue_by_cost: BinaryHeap::new(),
            queue_picks: 0,
            pool: Vec::new(),
            pool_by_cost: BinaryHeap::new(),
            pool_live: 0,
            pool_oldest: 0,
            pool_picks: 0,
            queues: opts.plan.map(Queues::new),
            learn_bound: opts.learn as usize,
            learn_base: 0,
            learn_sat: (0, 0),
            hints: Vec::new(),
            subsumers: opts.subsumption.then(Subsumers::default),
            model: None,
            foreign: FxHashMap::default(),
            foreign_atoms: FxHashSet::default(),
            taken: 0,
            walked: FxHashSet::default(),
            sorted: None,
        };
        me.left_out = using.left_out;
        let forms: Vec<(FId, bool)> = (me.left_out.iter().zip(&using.goal).enumerate())
            .filter(|&(_, (&out, _))| !out)
            .map(|(i, (_, &goal))| (me.r.search_form(i), goal))
            .collect();
        if let Some(t) = grounding::term(me.r.st, opts.grounding, &forms) {
            me.r.bot = t;
        }
        // with equality the sorts may not be sound, and its code has one
        // grounding term
        if opts.sorts && problem.sorts.is_none() && !tptp::uses_equality(&problem.statements) {
            let inferred = Subsorts::of_formulas(me.r.st, forms.iter().map(|f| f.0));
            let bots = grounding::by_sort(me.r.st, opts.grounding, &forms, &inferred, me.r.bot);
            me.sorted = Some((inferred, bots));
        }
        if opts.selection.uses_conjecture() || opts.plan.is_some_and(|p| p.uses(Crit::Far)) {
            for (i, goal) in problem.goals(None).into_iter().enumerate() {
                if goal {
                    shape::symbols(me.r.st, me.r.search_form(i), &mut me.conj);
                }
            }
        }
        if opts.plan.is_some_and(|p| p.uses_class(Class::Goal)) {
            for (i, &goal) in using.goal.iter().enumerate() {
                if goal {
                    schema::types_of(me.r.st, me.r.search_form(i), &mut me.goal_types);
                }
            }
        }
        if let (Some((sorts, heads)), true) = (&using.higher, lambdas) {
            me.lambdas = Some(Lambdas::new(me.r.st, problem, sorts, heads));
        }
        if using.native {
            let kept = me.kept_forms();
            me.eq = Some(Equality::new(me.r.st, kept.into_iter(), opts.max_weight));
        }
        me.find_root_types();
        let atoms = me.r.add_inputs_except(&me.left_out);
        me.register(atoms);
        me.initial = false;
        me.learn_base = me.insts.len();
        me
    }

    /// A learning restart, as iProver's: the instances, the selected
    /// literals and the conflicts are forgotten, and every schema is back
    /// to its most general instance. The SAT problem stays, with all the
    /// critical formulas made so far: its models now guide the search from
    /// the start, and the instances they ask for again cost nothing new.
    fn restart(&mut self) {
        self.stats.restarts += 1;
        self.learn_bound = self.learn_bound.saturating_mul(self.opts.learn_factor.max(1) as usize);
        self.insts.clear();
        self.inst_keys.clear();
        self.made.clear();
        self.made_from.clear();
        self.lits.clear();
        self.lit_of.clear();
        self.lit_index.clear();
        self.queue.clear();
        self.queue_by_cost.clear();
        self.queue_picks = 0;
        self.pool.clear();
        self.pool_by_cost.clear();
        self.pool_live = 0;
        self.pool_oldest = 0;
        self.pool_picks = 0;
        self.queues = self.opts.plan.map(Queues::new);
        if let Some(s) = &mut self.subsumers {
            s.clear();
        }
        if let Some(old) = &self.eq {
            // its facts depend on the selected literals; its counts go on
            let counts = (old.nclashes, old.nlemmas, old.heavy, old.needy, old.refused, old.untraced);
            let kept = self.kept_forms();
            let mut eq = Equality::new(self.r.st, kept.into_iter(), self.opts.max_weight);
            (eq.nclashes, eq.nlemmas, eq.heavy, eq.needy, eq.refused, eq.untraced) = counts;
            self.eq = Some(eq);
        }
        for si in 0..self.schemas.len() {
            let n = self.schemas[si].templates.len() as u32;
            let theta: Vec<TermId> = (0..n).map(|i| self.r.st.var(i)).collect();
            self.add_inst((si as u32, theta), 0);
        }
        self.learn_base = self.insts.len();
        self.learn_sat = (self.r.instances(), self.r.lemmas());
    }

    /// Which types head a block of their own.
    fn find_root_types(&mut self) {
        let n = self.r.st.types.len();
        let (mut lifted, mut opaque) = (vec![false; n], vec![false; n]);
        for k in 0..n as u32 {
            if !self.r.st.type_needs_instances(k) {
                continue;
            }
            self.type_info(k);
            let info = &self.type_info[&k];
            for &t in &info.nested {
                let j = self.r.st.eps_type(t).unwrap() as usize;
                if info.liftable.contains(&t) {
                    lifted[j] = true;
                } else {
                    opaque[j] = true;
                }
            }
        }
        self.root_type = (0..n).map(|k| !lifted[k] || opaque[k]).collect();
    }

    /// Add a critical formula to the SAT problem.
    fn add_critical(&mut self, (e, t): Pair) {
        let mut form = None;
        if self.r.contains((e, t)) {
            // one that only `eres` has added is new to this search
            form = self.foreign.remove(&(e, t));
            if form.is_none() {
                return;
            }
            self.taken += 1;
        }
        // a term of a raw type is a function term: its activity says nothing
        let st = &*self.r.st;
        if !st.eps_type(e).is_some_and(|k| self.quiet(k) || st.types[k as usize].raw) {
            self.ensure_act(e);
        }
        let mut atoms = self.r.add((e, t));
        if !self.foreign_atoms.is_empty()
            && let Some(f) = form.or_else(|| self.r.last_form())
        {
            // and so are its atoms that came with a formula of `eres`
            let mut all = Vec::new();
            self.walked.clear();
            grounding::atoms_of(self.r.st, f, &mut self.walked, &mut all);
            atoms.extend(all.into_iter().filter(|a| self.foreign_atoms.remove(a)));
        }
        self.register(atoms);
    }

    /// Register the terms of atoms new to the SAT problem.
    fn register(&mut self, atoms: Vec<AtomId>) {
        if let Some(l) = &mut self.lambdas {
            l.note(self.r.st, &atoms);
        }
        for a in atoms {
            if let Some([s, t]) = self.eq.as_ref().and_then(|eq| eq.sides(self.r.st, a))
                && s == t
            {
                self.r.add_lemma(vec![(a, true)]);
            }
            for &t in self.r.st.atoms[a as usize].args.clone().iter() {
                self.register_term(t);
            }
        }
    }

    /// One round: a SAT call, then the instances its model asks for.
    fn round(&mut self) -> Step {
        // a restart without new critical formulas would only search again
        // as from the last one
        if self.opts.learn > 0
            && self.insts.len() - self.learn_base >= self.learn_bound
            && (self.r.instances(), self.r.lemmas()) != self.learn_sat
        {
            self.restart();
        }
        self.r.stats.rounds += 1;
        self.unfold_atoms();
        let answer = if self.hints.is_empty() {
            self.r.solve()
        } else {
            let mut hints = std::mem::take(&mut self.hints);
            hints.sort_unstable();
            hints.dedup();
            let (answer, dropped) = self.r.solve_soft(&hints);
            self.stats.assumed += hints.len();
            self.stats.unassumed += dropped;
            answer
        };
        match answer {
            None => return Step::Done(Outcome::Timeout),
            Some(false) if self.r.well_sorted() => return Step::Done(Outcome::Proved),
            Some(false) => return Step::Stopped("its refutation is not well sorted"),
            Some(true) => self.r.read_model(),
        }
        if self.select_literals() {
            return Step::Continue;
        }
        self.close_model();
        // the batch starts small and doubles every round up to its limit
        let batch = self.opts.batch.min(16usize << self.r.stats.rounds.min(20));
        let want = 2 * batch + 256;
        self.process_queue(want);
        let mut added = 0;
        while added < batch && !self.r.config.expired() {
            let next = self.pop_pending().or_else(|| {
                self.process_queue(want);
                self.pop_pending()
            });
            let Some(p) = next else { break };
            let Some(key) = self.resolve_pending(p) else { continue };
            let size = (self.r.instances(), self.insts.len());
            self.add_inst(key, self.insts[p.inst as usize].depth + 1);
            if (self.r.instances(), self.insts.len()) != size {
                added += 1;
                self.lits[p.lit as usize].activity += 1;
            }
        }
        let more = self.superposition(batch);
        if added > 0 || more || self.r.config.expired() || self.widen() {
            Step::Continue
        } else if self.opts.model {
            self.check_model()
        } else {
            // no conflict left proves nothing: the weight bound and the
            // selection make this search incomplete
            Step::Stopped(self.stopped())
        }
    }

    /// Why a round that adds nothing stops the search, for -v.
    fn stopped(&self) -> &'static str {
        if self.eq.as_ref().is_some_and(Equality::full) {
            "no new instance, fact or epsilon term, and the equality facts are at their limit"
        } else if self.stats.heavy + self.stats.unqueued > 0
            || self.eq.as_ref().is_some_and(|eq| eq.left_out() > 0)
        {
            "no new instance, fact or epsilon term, but some were left out"
        } else {
            "no new instance, fact or epsilon term"
        }
    }

    /// With `gts`: the sorts, and the grounding terms (one per sort, or
    /// one for all where the setting does not apply), for `-v`.
    fn sorts_statistics(&self) -> String {
        match &self.sorted {
            Some((sorts, bots)) => {
                let distinct: FxHashSet<TermId> = bots.iter().copied().collect();
                format!(" sorts {} bots {}", sorts.count(), distinct.len())
            }
            None if self.opts.sorts => " bots 1".to_string(),
            None => String::new(),
        }
    }

    /// Once saturated, with `model`: the answer satisfiable if a
    /// structure on the closed terms of the lifted inputs passes the
    /// check, else the search stops. Two are tried: the last model of the
    /// SAT solver, where an atom outside it is false, then the one of the
    /// selected literals. With `gts`, both are mapped back (see
    /// `map_back`).
    fn check_model(&mut self) -> Step {
        let Some(mut hu) = herbrand::universe(self.r.st, self.problem) else {
            return Step::Stopped("nothing new, and no model: the closed terms are too many");
        };
        if hu.is_empty() {
            hu.push(self.r.bot);
        }
        let Some(m) = herbrand::structure(&self.r, &hu) else {
            return Step::Stopped("nothing new, and no model: a table is too large");
        };
        let selected = self.selected_structure(&hu, &m);
        for m in std::iter::once(m).chain(selected) {
            self.stats.structures += 1;
            let m = self.map_back(m, &hu);
            if let Ok(checked) = model::check(self.r.st, self.problem, m) {
                self.model = Some(checked);
                return Step::Done(Outcome::Satisfiable);
            }
        }
        Step::Stopped("nothing new, and no structure passes the check of a model")
    }

    /// With `gts`: the structure `m` on the domain `hu`, where an argument
    /// of another sort than its place reads as the grounding term of that
    /// sort (or its first term in `hu`). The SAT problem has only atoms
    /// whose arguments are of the sorts of their places, so an atom with
    /// another one says nothing; the grounding term stands for the terms
    /// that no instance tells apart. As for `herbrand:sorts`, every
    /// clause true at the tuples of the sorts is then true at every tuple
    /// (see `subsorts`). Without `gts`, `m` itself.
    fn map_back(&self, mut m: Structure, hu: &[TermId]) -> Structure {
        let Some((sorts, bots)) = &self.sorted else { return m };
        let st = &*self.r.st;
        let of: Vec<Option<u32>> = hu.iter().map(|&t| sorts.of_term(st, t)).collect();
        let stands = |s: u32| {
            let bot = hu.iter().position(|&t| t == bots[s as usize]).filter(|&i| of[i] == Some(s));
            bot.or_else(|| of.iter().position(|&x| x == Some(s)))
        };
        // per element, the one it reads as in sort `s`
        let map = |s: Option<u32>| -> Vec<u32> {
            let to = s.and_then(stands);
            (0..hu.len()).map(|i| to.filter(|_| of[i] != s).unwrap_or(i) as u32).collect()
        };
        let n = m.n;
        for (&p, table) in m.preds.iter_mut() {
            let arity = st.syms[p as usize].arity;
            let maps: Vec<Vec<u32>> = (1..=arity).map(|j| map(sorts.place(p, j))).collect();
            *table = subsorts::map_back(n, table, &maps);
        }
        m
    }

    /// The structure `m` where the predicates are those that the literals
    /// selected in the last round give on the domain `hu`, as in Inst-Gen:
    /// an atom has the value of the most specific selected literal of
    /// which it is an instance (the one with the most closed arguments),
    /// and is false if there is none. `None` if a table is too large.
    fn selected_structure(&self, hu: &[TermId], m: &Structure) -> Option<Structure> {
        let st = &*self.r.st;
        let round = self.r.stats.rounds;
        // per predicate: the arguments, the value and the closed arguments
        type Selected<'s> = (&'s [TermId], bool, usize);
        let mut by_pred: FxHashMap<SymId, Vec<Selected>> = FxHashMap::default();
        for l in self.lits.iter().filter(|l| l.stamp == round) {
            let info = &st.atoms[l.atom as usize];
            let closed = info.args.iter().filter(|&&t| st.is_ground(t)).count();
            by_pred.entry(info.pred).or_default().push((&info.args, l.val, closed));
        }
        let n = hu.len();
        let mut out = Structure { preds: FxHashMap::default(), ..m.clone() };
        for (p, lits) in by_pred {
            let arity = st.syms[p as usize].arity;
            if st.syms[p as usize].name == "=" {
                continue;
            }
            let size = out.table_size(arity).filter(|&s| s <= herbrand::MAX_TABLE)?;
            let mut table = vec![false; size];
            for (i, slot) in table.iter_mut().enumerate() {
                let tuple: Vec<TermId> = (0..arity).map(|j| hu[i / n.pow(j) % n]).collect();
                let best = lits.iter().filter(|l| instance_of(st, l.0, &tuple)).max_by_key(|l| l.2);
                *slot = best.is_some_and(|l| l.1);
            }
            out.preds.insert(p, table);
        }
        Some(out)
    }

    /// Without conflicts, look at more epsilon terms; false if there are
    /// none.
    fn widen(&mut self) -> bool {
        if !self.uncovered.is_empty() {
            for i in std::mem::take(&mut self.uncovered) {
                let Act { term, ty, .. } = self.acts[i];
                self.add_schema(term, ty, i as u32);
            }
            return true;
        }
        if self.all_tracked {
            return false;
        }
        self.all_tracked = true;
        let n = self.acts.len();
        let terms: Vec<TermId> = self.seen_terms.iter().copied().collect();
        for t in terms {
            if self.r.st.needs_instances(t) && !self.r.st.eps_type(t).is_some_and(|k| self.quiet(k)) {
                self.ensure_act(t);
            }
        }
        self.acts.len() != n
    }

    /// Select the literals that justify the current model, and queue the new
    /// ones. True if critical formulas were added on the way, so that the
    /// model is out of date.
    fn select_literals(&mut self) -> bool {
        let active = self.active_terms();
        let before = self.r.instances();
        let Some(variants) = self.choose_variants(&active) else { return false };
        if self.r.instances() != before {
            return true;
        }
        let mut selected = Vec::new();
        self.select_in_inputs(&mut selected);
        self.select_in_witnesses(&active, &mut selected);
        self.select_in_instances(&variants, &mut selected);
        if self.r.config.trace {
            self.trace_round(&active, &selected);
        }
        // fresh literals wait in a queue; they are expanded into pending
        // conflicts when the pool runs low
        for &a in &selected {
            let l = &self.lits[a as usize];
            if l.fresh && !l.queued && !(l.ground && l.partners.is_empty()) {
                if self.opts.cheapest_first {
                    self.queue_by_cost.push(Reverse((self.atom_cost(l.atom), a)));
                }
                self.lits[a as usize].queued = true;
                self.queue.push_back(a);
            }
        }
        false
    }

    /// Which epsilon terms are active, per activity record. Also marks the
    /// atoms about the generic element of an active term.
    fn active_terms(&mut self) -> Vec<bool> {
        let active: Vec<bool> = self
            .acts
            .iter()
            .map(|s| {
                let vals: Vec<bool> = s.ground.iter().map(|&a| self.r.atom_value(a)).collect();
                !self.type_info[&s.ty].shape.eval(&vals)
            })
            .collect();
        self.generic.clear();
        self.generic.resize(self.r.st.atoms.len(), false);
        for (act, _) in self.acts.iter().zip(&active).filter(|&(_, &a)| a) {
            for &a in &act.own {
                self.generic[a as usize] = true;
            }
        }
        active
    }

    /// The variant that fits the model of each instance of an active schema
    /// (`None` for the others); `None` at the deadline.
    fn choose_variants(&mut self, active: &[bool]) -> Option<Vec<Option<usize>>> {
        let n = self.insts.len();
        let mut variants = vec![None; n];
        let mut covered: FxHashSet<TermId> = FxHashSet::default();
        for (i, variant) in variants.iter_mut().enumerate() {
            if i % 256 == 0 && self.r.config.expired() {
                return None;
            }
            let root = self.schemas[self.insts[i].schema as usize].act;
            if active.get(root as usize).copied().unwrap_or(false) {
                let v = self.variant(i, active);
                *variant = Some(v);
                covered.extend(self.insts[i].variants[v].nested[1..].iter().copied());
            }
        }
        // an active term that no instance of an active block looks after
        // (it is nested in a block whose root is not active) gets a schema
        // when there is nothing else to do
        self.uncovered = (0..active.len())
            .filter(|&i| active[i] && !self.acts[i].has_schema && !covered.contains(&self.acts[i].term))
            .collect();
        Some(variants)
    }

    /// The formulas that the search reads for the inputs it keeps.
    fn kept_forms(&self) -> Vec<FId> {
        let kept = self.left_out.iter().enumerate().filter(|x| !x.1);
        kept.map(|(i, _)| self.r.search_form(i)).collect()
    }

    fn select_in_inputs(&mut self, selected: &mut Vec<u32>) {
        let mut memo = std::mem::take(&mut self.form_memo);
        memo.begin(self.r.st.forms.len());
        let mut lits = Vec::new();
        for i in 0..self.r.inputs.len() {
            let defines = self.lambdas.as_ref().is_some_and(|l| l.inputs.contains(&i));
            if self.left_out.get(i) == Some(&true) || defines {
                continue;
            }
            self.justify_form(self.r.search_form(i), &mut memo, &mut lits);
        }
        self.form_memo = memo;
        for (a, v) in lits {
            self.select((a, v), a, None, selected);
        }
    }

    /// The literals of the bodies of the terms that are not active.
    fn select_in_witnesses(&mut self, active: &[bool], selected: &mut Vec<u32>) {
        for (i, _) in active.iter().enumerate().filter(|&(_, &a)| !a) {
            let act = &self.acts[i];
            let vals: Vec<bool> = act.ground.iter().map(|&a| self.r.atom_value(a)).collect();
            let none = vec![false; vals.len()];
            let shape = &self.type_info[&act.ty].shape;
            let mut just = shape.justify(&vals, &none);
            if !self.opts.selection.is_empty() {
                let ranks = self.ranks(&act.ground, &vals);
                let other = shape.justify_by(&vals, &|j| worst(&ranks, j) as u128);
                if other != just {
                    self.stats.reselected += 1;
                    just = other;
                }
            }
            let lits: Vec<(AtomId, bool)> =
                just.into_iter().map(|(occ, v)| (act.ground[occ as usize], v)).collect();
            for (a, v) in lits {
                self.select((a, v), a, None, selected);
            }
        }
    }

    fn select_in_instances(&mut self, variants: &[Option<usize>], selected: &mut Vec<u32>) {
        for (i, variant) in variants.iter().enumerate() {
            if i % 256 == 0 && self.r.config.expired() {
                return;
            }
            let Some(k) = *variant else { continue };
            let inst = &self.insts[i];
            let var = &inst.variants[k];
            let vals: Vec<bool> = var.gnd.iter().map(|&a| self.r.atom_value(a)).collect();
            let shape = &self.type_info[&self.schemas[inst.schema as usize].ty].shape;
            if shape.eval(&vals) {
                continue; // not (yet) constrained by the SAT problem
            }
            let ranks = self.ranks(&var.pats, &vals);
            // by the selection if there is one, then by the open literals
            let base = |j: &[(u32, bool)]| {
                let open = j.iter().filter(|x| var.open[x.0 as usize]).count() as u128;
                if ranks.is_empty() { open } else { (worst(&ranks, j) as u128) << 32 | open }
            };
            let mut just = shape.justify(&vals, &var.open);
            if !ranks.is_empty() {
                let other = shape.justify_by(&vals, &base);
                if other != just {
                    self.stats.reselected += 1;
                    just = other;
                }
            }
            if self.opts.activity > 0 {
                let busy = self.busy(&var.pats, &just);
                if busy > 0 {
                    // the busiest literals are given up where the model
                    // leaves a choice: the justifications are ordered by
                    // the activity of their literals, then as before
                    let cost = |j: &[(u32, bool)]| (self.busy(&var.pats, j) as u128) << 96 | base(j);
                    let other = shape.justify_by(&vals, &cost);
                    if self.busy(&var.pats, &other) < busy {
                        self.stats.moved += 1;
                        just = other;
                    }
                }
            }
            just.sort_unstable();
            just.dedup();
            let lits: Vec<(AtomId, AtomId, bool)> =
                just.into_iter().map(|(occ, v)| (var.pats[occ as usize], var.gnd[occ as usize], v)).collect();
            for (a, g, v) in lits {
                self.select((a, v), g, Some((i as u32, k as u32)), selected);
            }
        }
    }

    /// With a selection by criteria: the rank of the literal of each atom
    /// occurrence (`pats`, with its value); empty without one.
    fn ranks(&self, pats: &[AtomId], vals: &[bool]) -> Vec<u64> {
        let sel = &self.opts.selection;
        if sel.is_empty() {
            return Vec::new();
        }
        pats.iter().zip(vals).map(|(&a, &v)| sel.rank(self.r.st, &self.conj, (a, v))).collect()
    }

    /// With literal activity: how busy the literals of a justification of
    /// an instance (its atoms `pats`) are, each counted once per `activity`
    /// instances it has made.
    fn busy(&self, pats: &[AtomId], just: &[(u32, bool)]) -> u64 {
        let level = |&(occ, v): &(u32, bool)| {
            let l = self.lit_of.get(&(pats[occ as usize], v));
            l.map_or(0, |&l| (self.lits[l as usize].activity / self.opts.activity) as u64)
        };
        just.iter().map(level).sum()
    }

    fn trace_round(&self, active: &[bool], selected: &[u32]) {
        eprintln!(
            "% round {}: {} of {} epsilon terms active, {} instances, {} selected literals",
            self.r.stats.rounds,
            active.iter().filter(|&&a| a).count(),
            active.len(),
            self.insts.len(),
            selected.len()
        );
        for &l in selected {
            let l = &self.lits[l as usize];
            eprintln!("%   {}{}", if l.val { "" } else { "~" }, self.r.st.show_atom(l.atom));
        }
    }

    fn form_value(&self, f: FId, memo: &mut FormMemo) -> bool {
        if let Some(v) = memo.get(f) {
            return v;
        }
        let v = match &self.r.st.forms[f as usize] {
            FNode::True => true,
            FNode::False => false,
            FNode::Atom(a) => self.r.atom_value(*a),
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
        match &self.r.st.forms[f as usize] {
            FNode::True | FNode::False => {}
            FNode::Atom(a) => out.push((*a, v)),
            FNode::Not(a) => self.justify_form(*a, memo, out),
            FNode::And(xs) | FNode::Or(xs) => {
                let all = matches!(&self.r.st.forms[f as usize], FNode::And(_)) == v;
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
}
