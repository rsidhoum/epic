//! `unit`: epsilon resolution, unit fragment (unit-resulting resolution).
//!
//! The objects are quantifier-free formulas whose terms may contain epsilon
//! terms. A *fact* is a literal `L(y1..yn)`; its variables are shorthand for
//! its own epsilon terms: the fact stands for the closed formula `L(e1..en)`
//! where `e1 = eps y1. ~(! [y2..yn] : L)`, ... are the epsilon terms of
//! `! [y1..yn] : L` (outer variables first), as the translation makes them
//! (with shared parameters also in a problem with epsilon terms, see
//! `refutation::own_terms`). `L(e)` gives any instance `L(t)` by one chain
//! of critical formulas.
//!
//! The rules are the input formulas, lifted (their epsilon terms of
//! universal force read as variables, as for resolution), in clausal form by
//! distribution (no definitions, so every clause is a propositional
//! consequence of the formula at the same values). A unit-resulting step
//! takes a rule clause `L1 | .. | Lm` and facts that contradict all of its
//! literals but one, `Lr`, under a most general unifier `s`: the new fact
//! is `Lr s`. When it is made (taken as a given fact), it gets its own
//! epsilon terms `e`, and its justification is the list of (epsilon term,
//! witness) pairs of the critical formulas that instantiate the rule and
//! every premise at `s` with the fact's variables set to `e` (the other
//! variables to `bot`): with those, `Lr(e)` follows propositionally.
//! A refutation is a rule clause whose literals are all contradicted, or
//! two facts that clash; its pairs, with those of every fact it depends on,
//! go to the SAT solver as critical formulas, which refute the input.
//!
//! Unit-resulting resolution is complete for Horn sets (they are unit
//! refutable), not in general. Facts are taken lightest first, with one
//! oldest fact every `ratio` picks, or from the queues of a plan (`q=`,
//! `crate::queues`); facts heavier than `max_weight` are dropped; a fact that an active fact subsumes is dropped, and an active
//! fact that a new one subsumes is retired. With `pure`, the input clauses
//! with a predicate of one sign only are left out before the search
//! (`crate::prune`). With `lrs`, so is a step whose fact the queues will not
//! give before the end of the search. With `deepen`, a search that runs out
//! of facts after its limits dropped some starts again from the input with
//! those limits doubled. On problems with equality, superposition from the
//! equations among the facts, and rewriting (`equality`). Input clauses
//! and facts larger than `MAX_SIZE` as trees are left out; in a
//! first-order problem with epsilon terms of its own, whose clauses can be
//! huge trees of a few dozen distinct subterms, only those that are also
//! large as dags (`under::too_large`), and the walks of the search visit
//! each shared subterm of a large fact once.

mod equality;
mod given;

use crate::clausify::{Lit, clause_form, distribute};
use crate::euf::NoLemmas;
use crate::index::fingerprint::{self, Index};
use crate::index::pdtree::PDTree;
use crate::problem::Using;
use crate::prune;
use crate::queues::{Class, Lrs, Plan, Queues};
use crate::refutation::{Pair, chain, own_terms};
use crate::rewrite::{Premise, closed_values};
use crate::store::{AtomId, Store, SymId, TermId};
use crate::strategy::{Saturate, Status};
use crate::translate::Lifted;
use crate::under::{
    MAX_SIZE, canon_under, dag_bound, resolve_atom, too_large, tree_size, unify_atoms, vars_of,
};
use crate::unify::Unifier;
use crate::weights::{Weigher, Weights, goal_symbols};
use equality::Equality;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;
use std::time::Instant;

/// The most clauses that the clausal form of one input formula may have.
const MAX_CLAUSES: usize = 256;

/// In place of a fact: `t = t`, for any `t`.
const REFLEXIVITY: u32 = u32::MAX;
/// Added to the number of a fact, an equation: with its sides swapped.
const SWAPPED: u32 = 1 << 31;

struct Rule {
    input: u32,
    /// Literals over the variables `0..nvars`, variable `i` standing for
    /// lifted variable `i` of the input formula.
    lits: Box<[(AtomId, bool)]>,
    nvars: u32,
    /// The rule of an input formula that it is an instance of, rewritten by
    /// equations: that rule (itself, if it is one) and the equations, at
    /// values over the variables `0..nvars`.
    base: Premise,
    eqs: Box<[Premise]>,
    /// The only literal that can be the result of a step, if just one.
    only: Option<u32>,
    /// It descends from the goal: its input is a goal, or it was
    /// rewritten by an equation that descends from the goal.
    goal: bool,
    /// The level of its input in the axiom selection, or the least of it
    /// and of the equations that rewrote it (`Using::input_levels`).
    level: u32,
    dead: bool,
}

enum Origin {
    /// A unit clause of an input formula: it stands at the input's terms.
    Input,
    /// A rule (of an input formula) at the values of its variables, and the
    /// premises at the values of theirs, over the fact's variables
    /// (`0..nvars`) and further ones, which stand for `bot`.
    Derived { rule: Option<Premise>, prem: Box<[Premise]> },
}

struct Fact {
    atom: AtomId,
    val: bool,
    nvars: u32,
    origin: Origin,
    /// The epsilon terms it stands at, outer first, each with the variable
    /// it replaces (outer variables free in it), as `chain` takes them.
    own: Box<[(u32, TermId)]>,
    /// `ids[j]`: the variable of `own` that variable `j` of `atom` is.
    ids: Box<[u32]>,
    /// The pairs that justify it at its own terms, once it is made.
    just: Option<Box<[Pair]>>,
    /// The size of its derivation: steps in the tree (inputs 0).
    size: u32,
    /// Inference steps from the input on the longest path of its
    /// derivation.
    depth: u32,
    /// It descends from the goal: its input is a goal, or its rule or one
    /// of its premises descends from the goal.
    goal: bool,
    /// The level of its input in the axiom selection, or the least of its
    /// rule and premises.
    level: u32,
    active: bool,
    dead: bool,
}

/// What waits to be picked.
#[derive(Clone, Copy)]
enum Recipe {
    /// A fact not built yet: rule `rule` with every literal but `res`
    /// contradicted by a fact. Facts are built when they are picked, so the
    /// many that never are cost no terms.
    Step {
        rule: u32,
        res: u32,
        size: u32,
        /// The premises, one per literal but `res` in order, from here in
        /// `Units::rprem`.
        start: u32,
    },
    /// A fact or a rule, by superposition.
    Fact(u32),
    Rule(u32),
}

#[derive(Default, Debug)]
struct Stats {
    pub rules: usize,
    pub input_facts: usize,
    /// Input clauses left out before the search: they are too large
    /// (`under::too_large`), or their input has more than `MAX_CLAUSES`
    /// (counted once).
    pub large_inputs: usize,
    pub given: usize,
    pub leaves: usize,
    pub generated: usize,
    pub heavy: usize,
    pub kept: usize,
    /// Facts and rules stored (input or derived) that are larger than
    /// `MAX_SIZE` as trees: small dags, which the bound on the dag keeps
    /// (`under::too_large`).
    pub kept_large: usize,
    /// Recipes kept that no queue takes: never given.
    pub unqueued: usize,
    /// Steps dropped by the set of support; without a goal, every input.
    pub unsupported: usize,
    /// Facts and rules left out: they are too large (`under::too_large`).
    pub large: usize,
    /// Steps dropped by `lrs`: beyond the limits of the queues.
    pub limited: usize,
    /// Times the search started again from the input with larger limits
    /// (`deepen`): these statistics are those of the last start.
    pub deepened: usize,
    /// Input clauses left out before the search: with a pure predicate
    /// (`pure`).
    pub pure: usize,
    /// Variants of active facts, dropped.
    pub variants: usize,
    /// Recipes built into facts, when picked.
    pub built: usize,
    pub duplicate: usize,
    pub subsumed: usize,
    pub retired: usize,
    pub superpositions: usize,
    pub rewritten: usize,
    pub back_rewritten: usize,
    /// Rules made by rewriting others.
    pub new_rules: usize,
    /// Equality lemmas of the refutation.
    pub lemmas: usize,
    pub lemma_terms: usize,
    /// Refutations dropped: the search for the equality lemmas of one of
    /// their steps ran out of its budget, or reached the deadline.
    pub lemma_stops: usize,
    /// Facts the refutation depends on, and its pairs.
    pub proof_facts: usize,
    pub proof_pairs: usize,
}

/// The settings of `unit`, for the usage text.
pub const SETTINGS: &str = "\
unit:wN     heaviest fact kept (64)
unit:vN     most distinct variables in a fact
unit:rN     lightest facts taken per oldest one (4)
unit:q=PLAN queues of facts, as eres:q=, in place of
            rN (default 4w/1age); @neg: only negative
            facts; no class hint nor core
unit:fwN    the weight w of the queues, as eres:fwN;
            also unit:vwN ewN pmN mlN cmN nwcN
unit:seedN  the seed of rnd and rq, as eres:seedN
unit:rq     the queue of each pick is drawn, as
            eres:rq
unit:actN   stop (give up) when N facts have been
            given, after the input facts
unit:lrs    limited resource strategy, as eres:lrs,
            for the unit-resulting steps; unit:lrsN
            as eres:lrsN
unit:deepen when the search runs out of facts after
            wN, vN, actN or lrs dropped some, start
            again from the input with those limits
            doubled
unit:neg    derive negative facts too
unit:lvage  input facts and rules are as deep as their
            level, as eres:lvage
unit:sos    set of support, as eres:sos, for the
            unit-resulting steps (not superposition);
            for unit:neg, else the goal is unused
unit:axioms equality by its axioms
unit:pure   as eres:pure, on the facts and rules
";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options {
    /// The heaviest fact kept.
    pub max_weight: u32,
    /// The most distinct variables in a fact kept.
    pub max_vars: u32,
    /// Lightest facts taken per oldest one (4 if not set).
    pub ratio: Option<usize>,
    /// Derive negative facts too (not only positive ones).
    pub negative: bool,
    /// Reason about equality with its axioms, not natively.
    pub axioms: bool,
    /// The queues of facts, if set: in place of `ratio`.
    pub plan: Option<Plan>,
    /// The seed of the criterion `rnd` of the queues and of `rq`.
    pub seed: u32,
    /// The queue of each pick is drawn at random (`Plan::random`).
    pub rq: bool,
    /// Stop when this many facts have been given (0: never), after the
    /// input facts.
    pub act: u32,
    /// Limited resource strategy (`lrs`), if not 0: the steps whose facts
    /// the search cannot give before its end are dropped; the estimate of
    /// what it can give is multiplied by `lrs` tenths.
    pub lrs: u32,
    /// When the search runs out of facts after a limit (`max_weight`,
    /// `max_vars`, `act`, `lrs`) dropped some, start again from the input
    /// with those limits doubled, rather than give up.
    pub deepen: bool,
    /// The parameters of the weight `w` of the queues.
    pub weights: Weights,
    /// Set of support: only the unit-resulting steps that use a fact or
    /// rule that descends from the goal.
    pub sos: bool,
    /// Input facts and rules are as deep as the level of their input in
    /// the axiom selection (Vampire's `sine_to_age`).
    pub lvage: bool,
    /// Leave out the input clauses with a pure predicate, one that occurs
    /// with one sign only in the clauses left.
    pub pure: bool,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            max_weight: 64,
            max_vars: u32::MAX,
            ratio: None,
            negative: false,
            axioms: false,
            plan: None,
            seed: 0,
            rq: false,
            act: 0,
            lrs: 0,
            deepen: false,
            weights: Weights::default(),
            sos: false,
            lvage: false,
            pure: false,
        }
    }
}

impl Options {
    /// Reads a setting of the strategy string (`neg`, `w48`); false if it
    /// is not one of `unit`, if it mixes `q=` with `rN`, or if the plan
    /// uses the class `hint` or `core`.
    pub fn set(&mut self, s: &str) -> bool {
        // a plan has digits, which `setting` would split at
        if let Some(plan) = s.strip_prefix("q=") {
            // facts are never compared with hints, and depend on no parts
            let unknown = |p: &Plan| p.uses_class(Class::Hint) || p.uses_class(Class::Core);
            self.plan = Plan::parse(plan).filter(|p| self.ratio.is_none() && !unknown(p));
            return self.plan.is_some();
        }
        let (name, n) = crate::strategy::setting(s);
        if let Some(n) = n
            && self.weights.set(name, n)
        {
            return true;
        }
        match (name, n) {
            ("neg", None) => self.negative = true,
            ("axioms", None) => self.axioms = true,
            ("sos", None) => self.sos = true,
            ("lvage", None) => self.lvage = true,
            ("seed", Some(n)) => self.seed = n,
            ("rq", None) => self.rq = true,
            ("act", Some(n)) => self.act = n,
            ("lrs", None) => self.lrs = 10,
            ("lrs", Some(n)) if n > 0 => self.lrs = n,
            ("deepen", None) => self.deepen = true,
            ("pure", None) => self.pure = true,
            ("w", Some(n)) => self.max_weight = n,
            ("r", Some(n)) if self.plan.is_none() => self.ratio = Some(n as usize),
            ("v", Some(n)) => self.max_vars = n,
            _ => return false,
        }
        true
    }

    /// The queues of facts.
    pub fn plan(&self) -> Plan {
        let plan = self.plan.unwrap_or(Plan::unit(self.ratio.unwrap_or(4)));
        Plan { seed: self.seed, random: self.rq, ..plan }
    }

    /// The settings that `set` reads to make these options, the default
    /// ones left out.
    pub fn settings(&self) -> Vec<String> {
        let d = Options::default();
        let mut out = Vec::new();
        if self.max_weight != d.max_weight {
            out.push(format!("w{}", self.max_weight));
        }
        if self.max_vars != d.max_vars {
            out.push(format!("v{}", self.max_vars));
        }
        out.extend(self.ratio.map(|n| format!("r{n}")));
        let flags = [
            (self.negative, "neg"),
            (self.sos, "sos"),
            (self.axioms, "axioms"),
            (self.lvage, "lvage"),
            (self.rq, "rq"),
            (self.deepen, "deepen"),
            (self.pure, "pure"),
        ];
        out.extend(flags.iter().filter(|f| f.0).map(|f| f.1.to_string()));
        let numbers = [(self.seed, "seed"), (self.act, "act")];
        out.extend(numbers.iter().filter(|n| n.0 != 0).map(|n| format!("{}{}", n.1, n.0)));
        out.extend(crate::eres::lrs_setting(self.lrs));
        out.extend(self.plan.map(|plan| format!("q={plan}")));
        out.extend(self.weights.settings());
        out
    }
}

pub struct Units {
    rules: Vec<Rule>,
    gvars: Vec<Vec<(u32, TermId)>>,
    /// Per input formula: is it a goal (`Using::goal`)? Its level
    /// (`Using::input_levels`)?
    goals: Vec<bool>,
    levels: Vec<u32>,
    /// Rule literals by predicate and sign: (rule, position).
    by_lit: FxHashMap<(SymId, bool), Vec<(u32, u32)>>,
    facts: Vec<Fact>,
    fact_of: FxHashMap<(AtomId, bool), u32>,
    /// Active facts by predicate and value: for unification, and for the
    /// generalizations of a new fact.
    index: FxHashMap<(SymId, bool), Index>,
    gens: FxHashMap<(SymId, bool), PDTree>,
    /// Recipes, numbered in the order they are made, and the queues of
    /// those that wait (`given.rs`).
    recipes: Vec<Recipe>,
    rprem: Vec<u32>,
    queues: Queues,
    /// With `lrs`, when to set the limits of the queues.
    lrs: Option<Lrs>,
    /// The weight `w` of recipes for the queues.
    weigher: Weigher,
    /// Which recipes were taken already (from any queue).
    taken: Vec<bool>,
    /// Hashes of the active facts, up to the names of their variables: a
    /// new variant of one is dropped at once, without the index.
    seen: FxHashSet<u64>,
    /// Structural hashes of ground terms by term (0: not known yet), and
    /// scratch variables, for those.
    ghash: Vec<u64>,
    hvars: Vec<(u32, u8)>,
    opts: Options,
    bot: TermId,
    /// Is the size bound on the dag (`under::too_large`)? In a first-order
    /// problem with epsilon terms of its own.
    dag: bool,
    u: Unifier,
    /// Input facts, taken first.
    inputs_left: VecDeque<u32>,
    /// Rules to take at once.
    rules_left: VecDeque<u32>,
    /// Native equality, if the problem has equality.
    eq: Option<Equality>,
    refuted: Option<(Vec<Pair>, Vec<Vec<Lit>>)>,
    /// A refutation was dropped at the deadline, its equality lemmas not
    /// found in time: the search is out of time, so running out of facts
    /// after that is no saturation.
    expired: bool,
    /// The facts the refutation depends on, once there is one.
    proof: Vec<u32>,
    stats: Stats,
}

impl Saturate for Units {
    fn saturate(&mut self, st: &mut Store, until: Instant) -> Status {
        loop {
            if let Some((pairs, lemmas)) = self.refuted.take() {
                return Status::Refuted(pairs, lemmas);
            }
            if let Some(r) = self.rules_left.pop_front() {
                self.given_rule(st, r);
            } else if let Some(f) = self.inputs_left.pop_front() {
                self.given(st, f);
            } else {
                let Some(r) = self.pick() else { return self.no_further() };
                match self.recipes[r as usize] {
                    Recipe::Step { rule, res, size, start } => match self.build(st, rule, res, size, start) {
                        Some(f) => self.given(st, f),
                        None => continue,
                    },
                    Recipe::Fact(f) => self.given(st, f),
                    Recipe::Rule(r) => self.given_rule(st, r),
                }
            }
            if self.refuted.is_none() && Instant::now() >= until {
                return Status::Running;
            }
        }
    }

    fn statistics(&self) -> String {
        format!("{:?}", self.stats)
    }

    /// The derived facts of the refutation, but those with an epsilon
    /// term: a file cannot give them back.
    fn hints(&self, st: &Store) -> Vec<Vec<Lit>> {
        let readable = |x: &&Fact| {
            let args = &st.atoms[x.atom as usize].args;
            matches!(x.origin, Origin::Derived { .. })
                && args.iter().all(|&t| st.terms[t as usize].eps_depth == 0)
        };
        let facts = self.proof.iter().map(|&f| &self.facts[f as usize]);
        facts.filter(readable).map(|x| vec![(x.atom, x.val)]).collect()
    }

    fn stopped(&self) -> &'static str {
        let s = &self.stats;
        if self.opts.act != 0 && s.given >= self.opts.act as usize {
            "at its bound on the given facts"
        } else if s.large_inputs + s.heavy + s.large + s.limited + s.unqueued + s.unsupported + s.lemma_stops
            > 0
        {
            "no fact left to give, but some were left out"
        } else {
            "no fact left to give"
        }
    }

    fn deadline(&mut self, end: Option<Instant>) {
        if let Some(lrs) = &mut self.lrs {
            lrs.end = end;
        }
        if let Some(eq) = &mut self.eq {
            eq.end = end;
        }
    }
}

/// The clauses of a lifted input formula, over its lifted variables as
/// `0..k`; `None` if there are too many.
fn input_clauses(st: &mut Store, l: &Lifted) -> Option<Vec<Vec<Lit>>> {
    let map: FxHashMap<u32, TermId> =
        l.gvars.iter().enumerate().map(|(k, &(v, _))| (v, st.var(k as u32))).collect();
    let env = |v: u32| map.get(&v).copied();
    let f = st.subst_form(l.lifted, &env, &mut FxHashMap::default(), &mut FxHashMap::default());
    distribute(st, f, true, MAX_CLAUSES)
}

impl Units {
    pub fn new(st: &mut Store, lifted: &[Lifted], bot: TermId, opts: Options, using: &Using) -> Self {
        let mut me = Units {
            rules: Vec::new(),
            gvars: Vec::new(),
            goals: using.goal.clone(),
            levels: using.input_levels(),
            by_lit: FxHashMap::default(),
            facts: Vec::new(),
            fact_of: FxHashMap::default(),
            index: FxHashMap::default(),
            gens: FxHashMap::default(),
            recipes: Vec::new(),
            rprem: Vec::new(),
            queues: Queues::new(opts.plan()),
            lrs: (opts.lrs != 0).then(|| Lrs::new(opts.lrs, opts.act)),
            weigher: Weigher::new(opts.weights, None),
            taken: Vec::new(),
            seen: FxHashSet::default(),
            ghash: Vec::new(),
            hvars: Vec::new(),
            opts,
            bot,
            dag: dag_bound(st, using.higher.is_none()),
            u: Unifier::default(),
            inputs_left: VecDeque::new(),
            rules_left: VecDeque::new(),
            eq: using.native.then(|| Equality::new(st.sym("=", 2, true))),
            refuted: None,
            expired: false,
            proof: Vec::new(),
            stats: Stats::default(),
        };
        let out = if opts.pure { me.prune(st, lifted, using) } else { FxHashSet::default() };
        for (i, l) in lifted.iter().enumerate() {
            me.gvars.push(l.gvars.clone());
            let axiom = using.left_out[i];
            if axiom && !opts.negative {
                continue;
            }
            let Some(clauses) = input_clauses(st, l) else {
                me.stats.large_inputs += 1;
                continue;
            };
            for (k, c) in clauses.into_iter().enumerate() {
                if too_large(st, &c, me.dag) {
                    me.stats.large_inputs += 1;
                    continue;
                }
                if axiom {
                    me.disagreement(st, i as u32, c);
                    continue;
                }
                if out.contains(&(i, k)) {
                    continue;
                }
                match c.len() {
                    0 => me.refuted = Some(Default::default()), // the input is false: the SAT solver sees it
                    1 => me.input_fact(st, i as u32, c[0]),
                    _ => me.add_rule(st, i as u32, c),
                }
            }
        }
        me.drop_disagreement(st);
        let rules = me.rules.iter().filter(|r| r.goal).map(|r| &r.lits[..]);
        let facts: Vec<Lit> = me.facts.iter().filter(|f| f.goal).map(|f| (f.atom, f.val)).collect();
        let goal = goal_symbols(st, rules.chain(facts.chunks(1)));
        if opts.sos && goal.is_none() {
            // nothing is given: the search would be plain `unit`
            me.stats.unsupported += me.inputs_left.len() + me.rules_left.len();
            me.inputs_left.clear();
            me.rules_left.clear();
        }
        me.weigher = Weigher::new(opts.weights, goal);
        me
    }

    /// The input clauses to leave out, as the settings say: (input, place
    /// in its clauses). Those of the inputs left out are not counted, nor
    /// the equality axioms that `disagreement` takes.
    fn prune(&mut self, st: &mut Store, lifted: &[Lifted], using: &Using) -> FxHashSet<(usize, usize)> {
        let mut all = Vec::new();
        for (i, l) in lifted.iter().enumerate().filter(|&(i, _)| !using.left_out[i]) {
            let clauses = input_clauses(st, l).unwrap_or_default();
            let kept = clauses.into_iter().enumerate().filter(|(_, c)| !too_large(st, c, self.dag));
            all.extend(kept.map(|(k, c)| ((i, k), c)));
        }
        let clauses: Vec<&[Lit]> = all.iter().map(|x| &x.1[..]).collect();
        let fixed: Vec<bool> = all.iter().map(|x| using.own[x.0.0]).collect();
        let mut out = vec![false; all.len()];
        self.stats.pure = prune::pure(st, &clauses, &fixed, &mut out);
        all.iter().zip(out).filter(|x| x.1).map(|x| x.0.0).collect()
    }

    fn add_rule(&mut self, st: &mut Store, input: u32, lits: Vec<Lit>) {
        let r = self.rules.len() as u32;
        let nvars = self.gvars[input as usize].len() as u32;
        let base = (r, (0..nvars).map(|i| st.var(i)).collect());
        self.count_large(st, &lits);
        let lits = lits.into_boxed_slice();
        let (goal, level) = (self.goals[input as usize], self.levels[input as usize]);
        let eqs = Box::new([]);
        self.rules.push(Rule { input, lits, nvars, base, eqs, only: None, goal, level, dead: false });
        self.stats.rules += 1;
        if self.eq.is_some() {
            self.rules_left.push_back(r);
        } else {
            self.index_rule(st, r);
        }
    }

    /// Count a fact or rule stored that is larger than `MAX_SIZE` as a
    /// tree: a small dag that the bound on the dag keeps.
    fn count_large(&mut self, st: &Store, lits: &[Lit]) {
        if self.dag && tree_size(st, lits) > MAX_SIZE {
            self.stats.kept_large += 1;
        }
    }

    fn index_rule(&mut self, st: &Store, r: u32) {
        let only = self.rules[r as usize].only;
        for (p, &(a, s)) in self.rules[r as usize].lits.iter().enumerate() {
            if only == Some(p as u32) {
                continue;
            }
            self.by_lit.entry((st.atoms[a as usize].pred, s)).or_default().push((r, p as u32));
        }
    }

    /// A unit clause of input `input`: a fact at the input's own terms.
    fn input_fact(&mut self, st: &mut Store, input: u32, (a, s): (AtomId, bool)) {
        // number its variables in order of occurrence
        let mut order: Vec<u32> = Vec::new();
        for &t in st.atoms[a as usize].args.clone().iter() {
            vars_of(st, t, &mut order);
        }
        let map: FxHashMap<u32, TermId> =
            order.iter().enumerate().map(|(j, &v)| (v, st.var(j as u32))).collect();
        let env = |v: u32| map.get(&v).copied();
        let atom = st.subst_atom(a, &env, &mut FxHashMap::default());
        if self.fact_of.contains_key(&(atom, s)) {
            return;
        }
        self.count_large(st, &[(atom, s)]);
        let gv = &self.gvars[input as usize];
        let ids: Box<[u32]> = order.iter().map(|&v| gv[v as usize].0).collect();
        let id = self.facts.len() as u32;
        self.facts.push(Fact {
            atom,
            val: s,
            nvars: order.len() as u32,
            origin: Origin::Input,
            own: gv.clone().into_boxed_slice(),
            ids,
            just: Some(Box::new([])),
            size: 0,
            depth: if self.opts.lvage { self.levels[input as usize] } else { 0 },
            goal: self.goals[input as usize],
            level: self.levels[input as usize],
            active: false,
            dead: false,
        });
        self.fact_of.insert((atom, s), id);
        self.inputs_left.push_back(id);
        self.stats.input_facts += 1;
    }

    /// Unify atom `a` (bank 0) with fact `f` (bank `b`, unless it is
    /// reflexivity).
    fn unify_fact(&mut self, st: &Store, a: AtomId, f: u32, b: u8) -> bool {
        let x = &st.atoms[a as usize].args;
        if f == REFLEXIVITY {
            return self.u.unify(st, x[0], 0, x[1], 0);
        }
        let atom = self.facts[(f & !SWAPPED) as usize].atom;
        if f & SWAPPED == 0 {
            return unify_atoms(st, &mut self.u, a, 0, atom, b);
        }
        let y = &st.atoms[atom as usize].args;
        self.u.unify(st, x[0], 0, y[1], b) && self.u.unify(st, x[1], 0, y[0], b)
    }

    fn fact_vars(&self, f: u32) -> usize {
        if f == REFLEXIVITY { 0 } else { self.facts[(f & !SWAPPED) as usize].nvars as usize }
    }

    /// Build the fact of a recipe: `None` if it is a known fact.
    fn build(&mut self, st: &mut Store, r: u32, res: u32, size: u32, start: u32) -> Option<u32> {
        let m = self.rules[r as usize].lits.len();
        let facts = self.rprem[start as usize..start as usize + m - 1].to_vec();
        let mut banks = vec![self.rules[r as usize].nvars as usize];
        banks.extend(facts.iter().map(|&f| self.fact_vars(f)));
        self.u.reset_banks(&banks);
        let mut prem: Vec<(u32, u32, u8)> = Vec::with_capacity(m - 1);
        let mut j = 0;
        for k in 0..m {
            if k == res as usize {
                continue;
            }
            let a = self.rules[r as usize].lits[k].0;
            let f = facts[j];
            j += 1;
            let ok = self.unify_fact(st, a, f, j as u8);
            debug_assert!(ok, "a recipe's premises unify again");
            if !ok {
                return None;
            }
            prem.push((k as u32, f, j as u8));
        }
        let (a, s) = self.rules[r as usize].lits[res as usize];
        // an instance of an active fact: dropped before it is built, and
        // not counted as a pick (it was not checked when derived)
        {
            let pred = st.atoms[a as usize].pred;
            let Units { gens, facts, u, .. } = self;
            if let Some(dt) = gens.get_mut(&(pred, s)) {
                let u = &*u;
                let hit = dt.any_generalization_by(
                    st,
                    &st.atoms[a as usize].args,
                    0,
                    &|t, b| u.deref(st, t, b),
                    &mut |f| !facts[(f & !SWAPPED) as usize].dead,
                );
                if hit {
                    self.stats.subsumed += 1;
                    self.queues.unpick();
                    return None;
                }
            }
        }
        self.stats.built += 1;
        let mut names = FxHashMap::default();
        let mut memo = FxHashMap::default();
        let atom = resolve_atom(st, &self.u, a, 0, &mut names, &mut memo);
        let n = names.len() as u32;
        if too_large(st, &[(atom, s)], self.dag) {
            self.stats.large += 1;
            return None;
        }
        if self.fact_of.contains_key(&(atom, s)) {
            self.stats.duplicate += 1;
            return None;
        }
        let (rule, prem) = self.premises(st, r, &prem, &mut names, &mut memo);
        self.settle(st, (atom, s), n, Some(rule), prem, size)
    }

    /// The rule and premises of a step with rule `r` (bank 0) and the facts
    /// `prem`, under the unifier.
    fn premises(
        &self,
        st: &mut Store,
        r: u32,
        prem: &[(u32, u32, u8)],
        names: &mut FxHashMap<(u32, u8), u32>,
        memo: &mut FxHashMap<(TermId, u8), TermId>,
    ) -> (Premise, Vec<Premise>) {
        let rule = &self.rules[r as usize];
        let mut at = |st: &mut Store, (p, vals): &Premise| {
            (*p, vals.iter().map(|&t| self.u.resolve_memo(st, t, 0, names, memo)).collect())
        };
        let base: Premise = at(st, &rule.base);
        let mut out: Vec<Premise> = rule.eqs.iter().map(|e| at(st, e)).collect();
        for &(_, f, b) in prem {
            if f == REFLEXIVITY {
                continue;
            }
            let vals = (0..self.fact_vars(f) as u32)
                .map(|j| {
                    let v = st.var(j);
                    self.u.resolve_memo(st, v, b, names, memo)
                })
                .collect();
            out.push((f & !SWAPPED, vals));
        }
        (base, out)
    }

    /// A derived fact over the variables `0..n`, from its premises at
    /// values over those and further ones: simplified and stored, unless it
    /// is known.
    fn settle(
        &mut self,
        st: &mut Store,
        mut lit: Lit,
        mut n: u32,
        mut rule: Option<Premise>,
        mut prem: Vec<Premise>,
        size: u32,
    ) -> Option<u32> {
        if self.eq.is_some() {
            let mut lits = vec![lit];
            if self.simplify(st, &mut lits, &mut prem) {
                return None;
            }
            let Some(&l) = lits.first() else {
                self.refute(st, rule, prem);
                return None;
            };
            lit = self.renumber(st, l, &mut n, &mut rule, &mut prem);
            if too_large(st, &[lit], self.dag) {
                self.stats.large += 1;
                return None;
            }
            if self.fact_of.contains_key(&lit) {
                self.stats.duplicate += 1;
                return None;
            }
        }
        let id = self.facts.len() as u32;
        let age = rule.as_ref().map_or(0, |r| self.rule_age(r.0));
        let depth = 1 + prem.iter().map(|p| self.facts[p.0 as usize].depth).max().unwrap_or(0).max(age);
        let goal = rule.as_ref().is_some_and(|r| self.rules[r.0 as usize].goal)
            || prem.iter().any(|p| self.facts[p.0 as usize].goal);
        let rule_level = rule.as_ref().map(|r| self.rules[r.0 as usize].level);
        let level = prem.iter().map(|p| self.facts[p.0 as usize].level).chain(rule_level).min().unwrap_or(0);
        self.count_large(st, &[lit]);
        self.facts.push(Fact {
            atom: lit.0,
            val: lit.1,
            nvars: n,
            origin: Origin::Derived { rule, prem: prem.into_boxed_slice() },
            own: Box::new([]),
            ids: Box::new([]),
            just: None,
            size,
            depth,
            goal,
            level,
            active: false,
            dead: false,
        });
        self.fact_of.insert(lit, id);
        Some(id)
    }

    /// Take fact `g`.
    fn given(&mut self, st: &mut Store, g: u32) {
        if self.facts[g as usize].dead || self.eq.is_some() && self.resimplify(st, g) {
            return;
        }
        if self.subsumed(st, g) {
            self.facts[g as usize].dead = true;
            self.stats.subsumed += 1;
            return;
        }
        if self.clash(st, g) {
            return;
        }
        self.activate(st, g);
        self.stats.given += 1;
        if self.eq.is_some() {
            self.given_equality(st, g);
        }
        if self.refuted.is_none() {
            self.hyper(st, g);
        }
    }

    /// Is fact `g` an instance of an active fact?
    fn subsumed(&mut self, st: &Store, g: u32) -> bool {
        let (a, v) = (self.facts[g as usize].atom, self.facts[g as usize].val);
        let pred = st.atoms[a as usize].pred;
        let Some(dt) = self.gens.get_mut(&(pred, v)) else { return false };
        let facts = &self.facts;
        dt.any_generalization(st, &st.atoms[a as usize].args, &mut |f| {
            let f = f & !SWAPPED;
            f != g && !facts[f as usize].dead
        })
    }

    /// Does fact `g` clash with an active fact? Then the refutation is
    /// recorded.
    fn clash(&mut self, st: &mut Store, g: u32) -> bool {
        let (a, v, n) =
            (self.facts[g as usize].atom, self.facts[g as usize].val, self.facts[g as usize].nvars);
        let pred = st.atoms[a as usize].pred;
        let Some(ix) = self.index.get(&(pred, !v)) else { return false };
        let mut cands = Vec::new();
        ix.unifiable(&fingerprint::fingerprint(st, &st.atoms[a as usize].args), &mut cands);
        for h in cands {
            if self.facts[(h & !SWAPPED) as usize].dead {
                continue;
            }
            self.u.reset_banks(&[n as usize, self.fact_vars(h)]);
            if self.unify_fact(st, a, h, 1) {
                let (mut names, mut memo) = Default::default();
                let prem = [(g, 0, n), (h & !SWAPPED, 1, self.fact_vars(h) as u32)].map(|(f, b, n)| {
                    let vals = (0..n)
                        .map(|j| {
                            let v = st.var(j);
                            self.u.resolve_memo(st, v, b, &mut names, &mut memo)
                        })
                        .collect();
                    (f, vals)
                });
                self.refute(st, None, prem.to_vec());
                return true;
            }
        }
        false
    }

    /// A refutation is dropped: the search for the equality lemmas of
    /// one of its steps stopped, as `stop` says.
    fn lemmas_stopped(&mut self, stop: NoLemmas) {
        self.stats.lemma_stops += 1;
        self.expired |= stop == NoLemmas::Expired;
    }

    /// What the search says when it can go no further: it has saturated,
    /// unless a refutation was dropped at the deadline; then it is out of
    /// time, as at the end of a slice past the deadline (`Running`, which
    /// becomes a timeout), and more time might find that refutation.
    fn no_further(&self) -> Status {
        if self.expired { Status::Running } else { Status::Saturated }
    }

    /// The pairs of the facts that `roots` depend on, `roots` included;
    /// `lemmas` gets their equality lemmas. Else why the search for those
    /// of a step stopped.
    fn dag_pairs(
        &mut self,
        st: &mut Store,
        roots: &[u32],
        lemmas: &mut Vec<Vec<Lit>>,
    ) -> Result<Vec<Pair>, NoLemmas> {
        let mut seen = FxHashSet::default();
        let mut todo = roots.to_vec();
        let mut out = Vec::new();
        while let Some(f) = todo.pop() {
            if !seen.insert(f) {
                continue;
            }
            let x = &self.facts[f as usize];
            if let Some(j) = &x.just {
                out.extend(j.iter().copied());
            }
            if let Origin::Derived { rule, prem } = &x.origin {
                todo.extend(prem.iter().map(|&(p, _)| p));
                if self.eq.is_some() {
                    let vals = closed_values(st, &x.own);
                    let bot = self.bot;
                    let env = |w: u32| Some(vals.get(w as usize).copied().unwrap_or(bot));
                    lemmas.extend(self.step_lemmas(st, &[(x.atom, x.val)], rule.as_ref(), prem, &env)?);
                }
            }
        }
        self.stats.proof_facts = seen.len();
        self.proof = seen.into_iter().collect();
        self.proof.sort_unstable();
        Ok(out)
    }

    /// Make the facts that `roots` depend on, `roots` included: premises
    /// first (a fact's premises are older, so have smaller numbers). Facts
    /// are made only for a refutation: the search does not need their
    /// epsilon terms.
    fn make_dag(&mut self, st: &mut Store, roots: &[u32]) {
        let mut seen = FxHashSet::default();
        let mut todo = roots.to_vec();
        let mut all = Vec::new();
        while let Some(f) = todo.pop() {
            if !seen.insert(f) {
                continue;
            }
            all.push(f);
            if let Origin::Derived { prem, .. } = &self.facts[f as usize].origin {
                todo.extend(prem.iter().map(|&(p, _)| p));
            }
        }
        all.sort_unstable();
        for f in all {
            self.make(st, f);
        }
    }

    /// Make fact `g`: its own epsilon terms, and the pairs that justify it
    /// there. Its premises must be made.
    fn make(&mut self, st: &mut Store, g: u32) {
        if self.facts[g as usize].just.is_some() {
            return;
        }
        let (atom, val, n) =
            (self.facts[g as usize].atom, self.facts[g as usize].val, self.facts[g as usize].nvars);
        let form = clause_form(st, &[(atom, val)]);
        let own = own_terms(st, form, n);
        self.stats.lemma_terms += own.len();
        let vals = closed_values(st, &own);
        let bot = self.bot;
        let env = |w: u32| Some(vals.get(w as usize).copied().unwrap_or(bot));
        let mut pairs = Vec::new();
        if let Origin::Derived { rule, prem } = &self.facts[g as usize].origin {
            pairs = self.step_pairs(st, rule.as_ref(), prem, &env);
        }
        let x = &mut self.facts[g as usize];
        x.ids = (0..n).collect();
        x.own = own.into_boxed_slice();
        x.just = Some(pairs.into_boxed_slice());
    }

    /// The pairs that take a rule and premises to their instances at the
    /// values `env` of the variables. The premises must be made.
    fn step_pairs(
        &self,
        st: &mut Store,
        rule: Option<&Premise>,
        prem: &[Premise],
        env: &dyn Fn(u32) -> Option<TermId>,
    ) -> Vec<Pair> {
        let mut memo = FxHashMap::default();
        let mut pairs = Vec::new();
        if let Some((r, vals)) = rule {
            let gv = &self.gvars[self.rules[*r as usize].input as usize];
            let mut m: FxHashMap<u32, TermId> = FxHashMap::default();
            for (i, &t) in vals.iter().enumerate() {
                m.insert(gv[i].0, st.subst_term(t, env, &mut memo));
            }
            pairs.extend(chain(st, gv, &m));
        }
        for (p, vals) in prem {
            let x = &self.facts[*p as usize];
            let mut m: FxHashMap<u32, TermId> = FxHashMap::default();
            for (j, &t) in vals.iter().enumerate() {
                m.insert(x.ids[j], st.subst_term(t, env, &mut memo));
            }
            pairs.extend(chain(st, &x.own, &m));
        }
        pairs
    }

    fn activate(&mut self, st: &Store, g: u32) {
        let (a, v) = (self.facts[g as usize].atom, self.facts[g as usize].val);
        let pred = st.atoms[a as usize].pred;
        let fp = fingerprint::fingerprint(st, &st.atoms[a as usize].args);
        // retire the active facts that `g` subsumes
        if let Some(dt) = self.gens.get(&(pred, v)) {
            let mut cands = Vec::new();
            dt.instances(st, &st.atoms[a as usize].args, &mut cands);
            for f in cands {
                let f = f & !SWAPPED;
                if !self.facts[f as usize].dead {
                    self.facts[f as usize].dead = true;
                    self.stats.retired += 1;
                }
            }
        }
        self.index.entry((pred, v)).or_insert_with(Index::new).insert(&fp, g);
        self.u.reset_banks(&[self.facts[g as usize].nvars as usize]);
        let (_, h) = canon_under(st, &self.u, a, v, 0, u32::MAX, &mut self.ghash, &mut self.hvars);
        self.seen.insert(h);
        self.gens
            .entry((pred, v))
            .or_insert_with(|| PDTree::with_large(crate::under::index_large(st)))
            .insert(st, &st.atoms[a as usize].args, g);
        if let Some([x, y]) = self.sides(st, a) {
            let swapped = [y, x];
            let fp = fingerprint::fingerprint(st, &swapped);
            if let Some(ix) = self.index.get_mut(&(pred, v)) {
                ix.insert(&fp, g | SWAPPED);
            }
            if let Some(dt) = self.gens.get_mut(&(pred, v)) {
                dt.insert(st, &swapped, g | SWAPPED);
            }
        }
        self.facts[g as usize].active = true;
    }

    /// The unit-resulting steps that use the given fact `g`: true on a
    /// refutation.
    fn hyper(&mut self, st: &mut Store, g: u32) -> bool {
        let (ga, gv, gn) =
            (self.facts[g as usize].atom, self.facts[g as usize].val, self.facts[g as usize].nvars);
        let pred = st.atoms[ga as usize].pred;
        let Some(occs) = self.by_lit.get(&(pred, !gv)).cloned() else { return false };
        let both = self.sides(st, ga).is_some();
        for (r, o) in occs {
            if self.rules[r as usize].dead {
                continue;
            }
            for f in [g, g | SWAPPED].into_iter().take(1 + both as usize) {
                let rn = self.rules[r as usize].nvars;
                self.u.reset_banks(&[rn as usize, gn as usize]);
                let (ra, _) = self.rules[r as usize].lits[o as usize];
                if !self.unify_fact(st, ra, f, 1) {
                    continue;
                }
                let mut prem = vec![(o, f, 1u8)];
                if self.dfs(st, r, o as usize, g, 0, None, &mut prem, 2) {
                    return true;
                }
            }
        }
        false
    }

    /// Positions `k..` of rule `r` (the given fact `g` at `o`): each is
    /// contradicted by an active fact, but one (`res`), the result.
    #[allow(clippy::too_many_arguments)]
    fn dfs(
        &mut self,
        st: &mut Store,
        r: u32,
        o: usize,
        g: u32,
        k: usize,
        res: Option<usize>,
        prem: &mut Vec<(u32, u32, u8)>,
        bank: u8,
    ) -> bool {
        let m = self.rules[r as usize].lits.len();
        if k == m {
            return self.leaf(st, r, res, prem, bank);
        }
        if k == o {
            return self.dfs(st, r, o, g, k + 1, res, prem, bank);
        }
        let (a, s) = self.rules[r as usize].lits[k];
        let only = self.rules[r as usize].only;
        if only == Some(k as u32) {
            return self.dfs(st, r, o, g, k + 1, Some(k), prem, bank);
        }
        if res.is_none()
            && only.is_none()
            && (self.opts.negative || s)
            && self.dfs(st, r, o, g, k + 1, Some(k), prem, bank)
        {
            return true;
        }
        let pred = st.atoms[a as usize].pred;
        if !s && self.sides(st, a).is_some() {
            let mark = self.u.mark();
            if self.unify_fact(st, a, REFLEXIVITY, 0) {
                prem.push((k as u32, REFLEXIVITY, 0));
                let done = self.dfs(st, r, o, g, k + 1, res, prem, bank);
                prem.pop();
                if done {
                    return true;
                }
            }
            self.u.undo(mark);
        }
        let cands = {
            let Some(ix) = self.index.get(&(pred, !s)) else { return false };
            let u = &self.u;
            let fp =
                fingerprint::fingerprint_by(st, &st.atoms[a as usize].args, 0, &|t, b| u.deref(st, t, b));
            let mut c = Vec::new();
            ix.unifiable(&fp, &mut c);
            c
        };
        for f in cands {
            let id = f & !SWAPPED;
            // a combination is made once: with the given fact at its first place
            if self.facts[id as usize].dead || (k < o && id == g) {
                continue;
            }
            let mark = self.u.mark();
            self.u.set_bank(bank, self.facts[id as usize].nvars as usize);
            if self.unify_fact(st, a, f, bank) {
                prem.push((k as u32, f, bank));
                let done = self.dfs(st, r, o, g, k + 1, res, prem, bank + 1);
                prem.pop();
                if done {
                    return true;
                }
            }
            self.u.undo(mark);
        }
        false
    }

    /// Every position but `res` contradicted: a new fact, or (no `res`, or
    /// a fact that clashes with the result) a refutation.
    fn leaf(
        &mut self,
        st: &mut Store,
        r: u32,
        res: Option<usize>,
        prem: &[(u32, u32, u8)],
        bank: u8,
    ) -> bool {
        self.stats.leaves += 1;
        let Some(p) = res else {
            self.refute_step(st, r, prem);
            return true;
        };
        let (a, s) = self.rules[r as usize].lits[p];
        let (w, h) =
            canon_under(st, &self.u, a, s, 0, self.opts.max_weight, &mut self.ghash, &mut self.hvars);
        if w > self.opts.max_weight || self.hvars.len() as u32 > self.opts.max_vars {
            self.stats.heavy += 1;
            return false;
        }
        self.stats.generated += 1;
        let pred = st.atoms[a as usize].pred;
        // a variant of an active fact: dropped (an instance of one is
        // dropped when picked, before it is built)
        if self.seen.contains(&h) {
            self.stats.variants += 1;
            return false;
        }
        // a clash with an active fact: a refutation
        if let Some(ix) = self.index.get(&(pred, !s)) {
            let u = &self.u;
            let fp =
                fingerprint::fingerprint_by(st, &st.atoms[a as usize].args, 0, &|t, b| u.deref(st, t, b));
            let mut cands = Vec::new();
            ix.unifiable(&fp, &mut cands);
            for h in cands {
                if self.facts[(h & !SWAPPED) as usize].dead {
                    continue;
                }
                let mark = self.u.mark();
                self.u.set_bank(bank, self.fact_vars(h));
                if self.unify_fact(st, a, h, bank) {
                    let mut all = prem.to_vec();
                    all.push((p as u32, h, bank));
                    self.refute_step(st, r, &all);
                    return true;
                }
                self.u.undo(mark);
            }
        }
        // set of support: a step that does not use the goal is dropped
        if self.opts.sos && !self.supported(r, prem.iter().map(|p| p.1)) {
            self.stats.unsupported += 1;
            return false;
        }
        // with `lrs`, so is one whose fact will not be given in time
        if self.queues.limited() && self.beyond(st, r, p as u32, w, prem.iter().map(|p| p.1)) {
            self.stats.limited += 1;
            return false;
        }
        // with equality, a variant of one that waits is dropped as well: the
        // rules made by rewriting others repeat many steps
        if self.eq.is_some() && !self.seen.insert(h) {
            self.stats.variants += 1;
            return false;
        }
        // keep its recipe
        let mut ps: Vec<(u32, u32)> = prem.iter().map(|&(k, f, _)| (k, f)).collect();
        ps.sort_unstable();
        let rstart = self.rprem.len() as u32;
        self.rprem.extend(ps.iter().map(|&(_, f)| f));
        let sizes =
            prem.iter().filter(|p| p.1 != REFLEXIVITY).map(|p| self.facts[(p.1 & !SWAPPED) as usize].size);
        let size = 1 + sizes.sum::<u32>();
        self.enqueue(st, Recipe::Step { rule: r, res: p as u32, size, start: rstart }, w);
        self.stats.kept += 1;
        false
    }

    /// Rule `r` with every literal contradicted by the premises `prem`
    /// under the unifier.
    fn refute_step(&mut self, st: &mut Store, r: u32, prem: &[(u32, u32, u8)]) {
        let (mut names, mut memo) = Default::default();
        let (rule, prem) = self.premises(st, r, prem, &mut names, &mut memo);
        self.refute(st, Some(rule), prem);
    }

    /// The rule and premises, at values whose variables stand for `bot`,
    /// contradict each other: the refutation's pairs. If the search for
    /// the equality lemmas of one of its steps stops, there is none: the
    /// search goes on as if the step had not been found.
    fn refute(&mut self, st: &mut Store, rule: Option<Premise>, prem: Vec<Premise>) {
        let roots: Vec<u32> = prem.iter().map(|&(f, _)| f).collect();
        self.make_dag(st, &roots);
        let bot = self.bot;
        let env = |_: u32| Some(bot);
        let mut pairs = self.step_pairs(st, rule.as_ref(), &prem, &env);
        let mut lemmas = match self.step_lemmas(st, &[], rule.as_ref(), &prem, &env) {
            Ok(lemmas) => lemmas,
            Err(stop) => return self.lemmas_stopped(stop),
        };
        let dag = match self.dag_pairs(st, &roots, &mut lemmas) {
            Ok(dag) => dag,
            Err(stop) => return self.lemmas_stopped(stop),
        };
        pairs.extend(dag);
        self.stats.proof_pairs = pairs.len();
        self.stats.lemmas = lemmas.len();
        self.refuted = Some((pairs, lemmas));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::problem::Problem;
    use crate::refutation::{Config, Refutation};
    use crate::sine::Selection;
    use crate::tptp::{PForm, PTerm};
    use std::time::Duration;

    /// The facts `r(t_i)` for `i < 60`, each `t_i` a constant under 20
    /// times `g`, the clause of every `~r(t_i)`, and `f(b) = c`, which
    /// makes equality native: the step that refutes them has 61 premises,
    /// and the search for its equality lemmas reads the clock (past 16 384
    /// units of work). Once the deadline is past, that refutation is
    /// dropped, and the search runs out of facts: out of time, not
    /// saturated.
    #[test]
    fn a_refutation_dropped_at_the_deadline_is_no_saturation() {
        let t = |i: usize| {
            (0..20).fold(PTerm::App(format!("e{i}"), vec![]), |t, _| PTerm::App("g".into(), vec![t]))
        };
        let r = |i: usize| PForm::Atom("r".into(), vec![t(i)]);
        let mut forms: Vec<PForm> = (0..60).map(r).collect();
        forms.push(PForm::Or((0..60).map(|i| PForm::Not(Box::new(r(i)))).collect()));
        let [b, c] = ["b", "c"].map(|x| PTerm::App(x.into(), vec![]));
        forms.push(PForm::Eq(PTerm::App("f".into(), vec![b]), c));
        let mut st = Store::new();
        let problem = Problem::of_clauses(&mut st, forms);
        let lifted = problem.lift(&mut st).unwrap();
        let config = Config { deadline: None, certify: false, minimize: false, trace: false, cax: false };
        let r = Refutation::new(&mut st, &problem, &config);
        let using = problem.using(r.st, false, false, false, Selection::default());
        let later = Instant::now() + Duration::from_secs(60);
        let mut units = Units::new(r.st, &lifted, r.bot, Options::default(), &using);
        assert!(matches!(units.saturate(r.st, later), Status::Refuted(..)));
        let mut units = Units::new(r.st, &lifted, r.bot, Options::default(), &using);
        units.deadline(Some(Instant::now()));
        assert!(matches!(units.saturate(r.st, later), Status::Running));
        assert!(units.stats.lemma_stops == 1 && units.pick().is_none());
    }
}
