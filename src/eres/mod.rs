//! `eres`: epsilon resolution, ordered resolution with selection.
//!
//! The objects are quantifier-free formulas whose terms may contain epsilon
//! terms, as in `unit`, but now clauses rather than literals. A clause
//! `C(y1..yn)` stands for the closed formula `C(e1..en)`, where
//! `e1 = eps y1. ~(! [y2..yn] : C)`, ... are the epsilon terms of
//! `! [y1..yn] : C` (outer variables first), as the translation makes them
//! (with shared parameters also in a problem with epsilon terms, see
//! `refutation::own_terms`); `C(e)` gives any instance `C(t)` by one chain
//! of critical formulas.
//!
//! The input clauses are the lifted input formulas in clausal form by
//! distribution (no definitions, so every clause follows propositionally
//! from its formula at the same values); they stand at the input's terms.
//! An input of too many clauses, or every input with `nmN`, has its large
//! subformulas named by new atoms `$defN` instead (`clausify_from`): a
//! clause with one stands for the clause with it expanded.
//! Binary resolution: from `C | A` and `D | ~B`, with `s` a most general
//! unifier of `A` and `B`, the clause `(C | D)s`. Factoring: from
//! `C | A | B`, the clause `(C | A)s`. When a derived clause is taken as
//! given, it gets its own epsilon terms `e`, and its justification: the
//! (epsilon term, witness) pairs of the critical formulas that instantiate
//! its premises at `s` with its variables set to `e` (the other variables
//! to `bot`); with those, it follows propositionally. The empty clause's
//! pairs, with those of every clause it depends on, go to the SAT solver
//! as critical formulas, which refute the input.
//!
//! Inferences are restricted by selection and an order (`crate::order`): a
//! clause with negative literals resolves only on one of them, the
//! heaviest; a clause without resolves and factors only on its maximal
//! literals. With `head`, a clause whose positive literal is above and
//! heavier than its other literals resolves on that literal alone instead,
//! as Vampire's selections do: Horn rules whose head is the largest literal
//! then compose, and the goal resolves with the rules. Without selection
//! (`nosel`), every clause resolves and factors on its maximal literals: on
//! Horn rules whose head is the largest literal, that chains backward from
//! the goal. Other selection functions (`sN`, numbered as Vampire's) are in
//! `select`. All this is complete (ordered resolution with selection), up
//! to the weight bound and to the size bound, except the selections that
//! `select` says are not. The size bound leaves out a clause larger than
//! `MAX_SIZE` as a tree, also an input clause. In a first-order problem
//! with epsilon terms of its own, the clauses of a block of alternating
//! quantifiers are such trees (one parameter per occurrence) of a few
//! dozen distinct subterms: there a clause is left out only if it is
//! also large as a dag, with more than `MAX_SIZE` distinct subterms or
//! more than `MAX_SHARED` subterms and argument places together
//! (`under::too_large`), and the walks of the search visit each shared
//! subterm of a large clause once.
//! With `after`, a resolution or factoring on a maximal literal that is no
//! longer maximal (strictly, if positive, for resolution) once the unifier
//! is applied is skipped, as Vampire's maximality aftercheck: ordered
//! resolution needs only those that still are, so this only deletes
//! inferences. The given-clause loop takes the input clauses first,
//! then in every nine picks the oldest clause once (`aN`: N times), the
//! lightest negative clause four times, the lightest other clause four
//! times; with `depth`, the oldest clause is the one fewest inference steps
//! from the input, the lightest of those, as Vampire's age is. Those are
//! queues of a plan, which `q=` replaces (`crate::queues`); with `wait`,
//! the input clauses wait in the queues too; a plan may give first the
//! clauses that subsume a hint (`hints`). With `lrs`, a new clause that
//! the queues will not give before the end of the search (as the picks so
//! far let one estimate) is dropped at once. With `deepen`, a search that
//! runs out of clauses after its limits dropped some starts again from the
//! input clauses with those limits doubled. Forward subsumption against
//! the active clauses (`subsume`). Unit deletion by the active unit clauses
//! (a literal whose complement is an instance of one goes, and the unit
//! counts as a premise); with `udel`, of the given clause too, which may
//! have waited while units became active: the shorter clause is derived
//! again in its place, from its premises and the units; with `kdel`, by
//! the unit clauses that wait too, each made when first used, so that it
//! is a premise as an active one is. With `contractN`, the unit clauses
//! given among the last N given clauses simplify the waiting clauses too,
//! in one pass (`contract`). With `fsr`, subsumption resolution, its
//! generalization to any active clause `D`: a literal goes when `D s` lies
//! in the new clause with that literal complemented, and `D` counts as a
//! premise. With `cond`, condensation: a new clause `C` becomes `C s` when
//! that is a part of `C` (so it subsumes `C`); its premises are those of
//! `C` at their values under `s`. With `bs`, backward subsumption: a clause
//! that becomes active deletes the active clauses it subsumes. With `bsr`,
//! backward subsumption resolution: an active clause `C` that a clause `D`
//! becoming active resolves a literal away from (as `fsr` does) is replaced
//! by `C` without it, from `C` and `D` at its values. With `orphans`, when
//! an active clause is deleted so (or rewritten), the waiting clauses
//! inferred from it are deleted too: what replaces it infers them again if
//! need be. With `pure`, the input clauses with a predicate of one sign
//! only are left out before the search, with `bce` the blocked ones, with
//! `semf` those that the semantic filter takes out (`crate::prune`); with
//! `pe`, the input clauses with a predicate are replaced by their
//! resolvents on it (`elim`); with `prep`, the input clauses simplify each
//! other (`prep`); with `split`, the input clauses whose parts share no
//! variable are split, each part named by a new atom (`split`). With
//! `urr`, unit-resulting resolution (`urr`); with
//! `flr`, literals of new clauses are rewritten by equivalences that pairs
//! of active clauses state (`flr`). With `nores`, no binary resolution: on
//! problems with equality, superposition alone, and unit-resulting
//! resolution with `urr`, as Vampire's `br=off`. With `satcheck`, as E's
//! SAT check, the pairs that give the given clauses with their variables at
//! `bot` go to the SAT solver every so many picks, which then solves: they
//! are critical formulas, so an unsatisfiable answer is a refutation. With
//! `gs`, global subsumption: a new clause loses the literals that unit
//! propagation over the made clauses, variables read as constants, shows
//! unnecessary (`global`); with `gsi` the input clauses do, before the
//! search; with `probe`, the unit clauses that propagation shows the input
//! clauses imply join them. With `avatar`, a given clause that falls into
//! parts without common variables is split, as in Vampire's AVATAR: a
//! second SAT solver, over names of the parts, chooses the parts that
//! hold, and clauses carry the names they depend on (`avatar`). On
//! problems with equality, superposition and rewriting (`equality`); with
//! `tgt`, the closed terms of the goal clauses are first named by epsilon
//! terms, constants that they rewrite to, and with `insN` the heavy closed
//! sides of the inequations of the input clauses (`names`).

mod abstraction;
mod ac;
mod avatar;
mod beta;
mod contract;
mod elim;
mod equality;
mod flr;
mod fsd;
mod given;
mod global;
mod hints;
mod names;
mod prep;
mod prune;
mod select;
mod split;
mod subsume;
mod urr;

use crate::clausify::{
    Defs, InputClause, Lit, NAME_ABOVE, Shared, clause_form, clausify_from, distribute, expand_defs,
};
use crate::euf::NoLemmas;
use crate::hol::Lambda;
use crate::index::dtree::DTree;
use crate::index::fingerprint::{Index, fingerprint};
use crate::index::pdtree::PDTree;
use crate::order::{self, lit_gt, maximal};
use crate::problem::Using;
use crate::queues::{Class, Lrs, Plan, Queues};
use crate::refutation::{Pair, chain, own_terms};
use crate::rewrite::{Premise, closed_values, tidy};
use crate::store::{AtomId, Store, SymId, TermId};
use crate::strategy::{Saturate, Status};
use crate::subsume::{clause_mask, features, match_atom, match_term};
use crate::translate::Lifted;
use crate::under::{MAX_SIZE, dag_bound, resolve_atom, too_large, tree_size, unify_atoms, vars_of};
use crate::unify::Unifier;
use crate::weights::{Weigher, Weights, goal_symbols};
use abstraction::Abstraction;
use ac::Ac;
use avatar::Avatar;
use beta::Beta;
use equality::{Equality, Simplified};
use global::Ground;
use hints::Hints;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;
use std::time::Instant;

const NONE: u32 = u32::MAX;

/// The most clauses that the clausal form of one input formula may have.
const MAX_CLAUSES: usize = 256;

/// What a primitive substitution adds to the weight of a clause when it is
/// picked.
const GUESS_COST: u32 = 5;

/// The most conflicts of the SAT solver in one check of `satcheck`.
const SAT_CONFLICTS: i32 = 10_000;

/// The most watches that global subsumption visits for one clause.
const GS_BUDGET: usize = 20_000;

/// The most premises that global subsumption adds to a clause: each is a
/// chain of critical formulas in the proof.
const GS_CONE: usize = 64;

/// The most watches that the search for implied units (`probe`) visits.
const PROBE_BUDGET: usize = 1_000_000;

enum Origin {
    /// A clause of an input formula: it stands at the input's terms. Or
    /// the naming clause of a closed term (`names`), a critical formula:
    /// its pair is its justification.
    Input,
    /// The premises at the values of their variables, over the clause's
    /// variables (`0..nvars`) and further ones, which stand for `bot`.
    Derived { prem: Box<[(u32, Box<[TermId]>)]> },
    /// With `avatar`, a part of a split clause, assumed: it stands at its
    /// own terms, which its name stands for.
    Component,
}

struct Clause {
    lits: Box<[Lit]>,
    nvars: u32,
    weight: u32,
    /// Predicates with signs and function symbols, hashed to bits: a clause
    /// can only subsume clauses whose mask contains its own.
    mask: u64,
    /// Literal counts by predicate and sign, and symbol counts, hashed into
    /// buckets: a clause can only subsume clauses with at least as many in
    /// every bucket.
    fv: [u8; 32],
    /// The selected literals: the clause infers on them alone. Empty when
    /// none is selected: it infers on its maximal literals. Of a
    /// definition, the literal it defines. Chosen when the clause is made,
    /// or with lookahead (`eres:s11`) when it is given; every literal of an
    /// input clause outside the support with `sost`.
    sel: Box<[u32]>,
    /// Does it define its selected literal (see `beta`)?
    definition: bool,
    /// The most primitive substitutions on a path of its derivation.
    guesses: u32,
    /// Inference steps from the input on the longest path of its derivation.
    depth: u32,
    /// It descends from the goal: it is a clause of a goal input, or one
    /// of its premises descends from the goal.
    goal: bool,
    /// The level of its input in the axiom selection, or the least of its
    /// premises (`Using::input_levels`).
    level: u32,
    origin: Origin,
    /// The epsilon terms it stands at, outer first, each with the variable
    /// it replaces (outer variables free in it), as `chain` takes them.
    own: Box<[(u32, TermId)]>,
    /// `ids[j]`: the variable of `own` that variable `j` of the clause is.
    ids: Box<[u32]>,
    /// The pairs that justify it at its own terms, once it is made.
    just: Option<Box<[Pair]>>,
    active: bool,
    /// Replaced by a simplified clause: no more inferences.
    dead: bool,
    /// With `avatar`, the names of the parts it depends on, sorted: it
    /// follows from the input with those parts. Empty without `avatar`.
    deps: Box<[u32]>,
}

#[derive(Default, Debug)]
struct Stats {
    pub input_clauses: usize,
    /// Input clauses left out: they are too large (`under::too_large`), or
    /// (the definition of a lambda) they are more than `MAX_CLAUSES`.
    pub large_inputs: usize,
    /// Atoms `$defN` that name subformulas of the input (`nmN`, or inputs
    /// of too many clauses), and with `nmN` the subformulas that got a name
    /// made before for the same clauses.
    pub names: usize,
    pub shared_names: usize,
    pub given: usize,
    pub generated: usize,
    pub tautologies: usize,
    pub heavy: usize,
    pub subsumed: usize,
    /// Given clauses subsumed by an active clause.
    pub subsumed_given: usize,
    /// Kept clauses that no queue takes: never given.
    pub unqueued: usize,
    /// Inferences dropped by the set of support; without a goal, every
    /// input.
    pub unsupported: usize,
    /// New clauses dropped by `lrs`: beyond the limits of the queues.
    pub limited: usize,
    /// Waiting clauses deleted by `keepN`.
    pub pruned: usize,
    /// Times the search started again from the input with larger limits
    /// (`deepen`): these statistics are those of the last start.
    pub deepened: usize,
    /// Clauses put in the queues that subsume a hint not met yet.
    pub hinted: usize,
    /// Hints met: subsumed by a given clause.
    pub hints_met: usize,
    /// Literals deleted by unit clauses.
    pub deleted_lits: usize,
    /// Literals deleted by subsumption resolution (`fsr`).
    pub resolved_lits: usize,
    /// Condensation steps (`cond`).
    pub condensed: usize,
    /// Active clauses subsumed by a new active clause (`bs`).
    pub back_subsumed: usize,
    /// Active clauses that a new active clause resolved a literal away
    /// from (`bsr`).
    pub back_cut: usize,
    /// Waiting clauses deleted with the active clause they were inferred
    /// from (`orphans`).
    pub orphans: usize,
    /// With `udel`, given clauses replaced when picked by a shorter clause
    /// (with equality, also by one rewritten).
    pub given_cut: usize,
    /// With `kdel`, literals deleted by unit clauses that wait, and those
    /// units made before they are given, to be premises.
    pub kept_deleted: usize,
    pub kept_made: usize,
    /// With `contractN`: passes over the waiting clauses, those deleted as
    /// subsumed by a unit clause, those derived again shorter, and the
    /// time (µs) of the passes.
    pub contract_passes: usize,
    pub contract_subsumed: usize,
    pub contract_cut: usize,
    pub us_contract: u64,
    /// Input clauses left out before the search: with a pure predicate
    /// (`pure`), blocked (`bce`), by the semantic filter (`semf`).
    pub pure: usize,
    pub blocked: usize,
    pub filtered: usize,
    /// Predicates eliminated (`pe`), the clauses left out with them, and
    /// the resolvents in their place.
    pub elim_preds: usize,
    pub elim_clauses: usize,
    pub elim_resolvents: usize,
    /// Clauses that `prep` deleted as subsumed, and those it replaced by
    /// a simpler clause.
    pub prep_subsumed: usize,
    pub prep_simplified: usize,
    /// Input clauses split into parts that share no variable (`split`),
    /// and the clauses made for the parts' names.
    pub split_clauses: usize,
    pub split_parts: usize,
    /// Unit-resulting resolutions (`urr`), and the given clauses whose
    /// search for them ran out of steps.
    pub urr: usize,
    pub urr_out: usize,
    /// Literals rewritten by forward literal rewriting (`flr`).
    pub flr: usize,
    pub kept: usize,
    /// Clauses stored (input or derived) that are larger than `MAX_SIZE`
    /// as trees: small dags, which the bound on the dag keeps
    /// (`under::too_large`).
    pub kept_large: usize,
    pub res_tries: usize,
    pub res_unified: usize,
    pub factors: usize,
    pub sup_tries: usize,
    pub superpositions: usize,
    /// Clauses whose selection was decided by counting the partners of
    /// their candidate literals (`eres:s11`, `eres:s1011`).
    pub lookahead: usize,
    /// Clauses left without selection by `smaxN` or `sposN`.
    pub unselected: usize,
    /// Resolutions and factorings skipped by `after`: the literal, maximal
    /// in its clause, is no longer maximal under the unifier.
    pub after_blocked: usize,
    /// Clauses with literals unfolded by their definitions.
    pub unfolded: usize,
    /// Lambda terms made.
    pub lambdas: usize,
    /// Rewrite steps, and active clauses rewritten.
    pub rewritten: usize,
    pub back_rewritten: usize,
    /// Equality lemmas of the refutation.
    pub lemmas: usize,
    pub lemma_terms: usize,
    /// Refutations dropped: the search for the equality lemmas of one of
    /// their steps ran out of its budget, or reached the deadline.
    pub lemma_stops: usize,
    /// Time (µs) making given clauses (epsilon terms, justification), and
    /// in forward subsumption (and subsumption resolution).
    pub us_make: u64,
    pub us_subsume: u64,
    /// Time (µs) leaving input clauses out (`pure`, `bce`, `semf`),
    /// eliminating predicates (`pe`), simplifying the input (`prep`),
    /// splitting it (`split`).
    pub us_prune: u64,
    /// Full subsumption tests, after the prefilters.
    pub sub_tests: u64,
    /// New clauses of at most `PAIR_MAX` literals subsumed by a unit or
    /// two-literal clause, found exactly.
    pub sub_short: u64,
    /// Full tests of recent subsumers (part of `sub_tests`).
    pub sub_recent: u64,
    /// Clauses the indexes return to forward and backward subsumption and
    /// subsumption resolution, before the stamps and the prefilters.
    pub sub_cands: u64,
    /// Literal matches of the full tests.
    pub sub_steps: usize,
    /// Full tests whose search, once each literal has the literals it
    /// matches, took more than `HARD` matches.
    pub sub_hard: u64,
    /// Clauses the refutation depends on, and its pairs.
    pub proof_clauses: usize,
    pub proof_pairs: usize,
    /// Calls of the SAT solver on the given clauses at `bot` (`satcheck`).
    pub sat_checks: usize,
    /// New clauses that global subsumption tried to shorten (`gs`), the
    /// literals it cut, and the clauses it holds.
    pub global_tries: usize,
    pub global_cut: usize,
    pub ground_clauses: usize,
    /// Time (µs) in global subsumption.
    pub us_global: u64,
    /// Input clauses that global subsumption shortened (`gsi`).
    pub gsi_cut: usize,
    /// Unit clauses that the input clauses imply by propagation (`probe`).
    pub probe_units: usize,
    /// With `avatar`: clauses split, their parts, empty clauses that
    /// depend on parts, calls of the solver of the names, and clauses
    /// deleted because a part they depend on no longer holds.
    pub splits: usize,
    pub avatar_parts: usize,
    pub conflicts: usize,
    pub models: usize,
    pub retracted: usize,
    /// With `avatar`: the clauses of the solver of the parts that its
    /// refutation uses, whose pairs go to the main SAT problem.
    pub split_core: usize,
    /// With `avsoft`: calls of that solver under the parts chosen before,
    /// those that failed (they give the parts of the class `core`), and
    /// the clauses put in the queues in that class.
    pub soft: usize,
    pub soft_failed: usize,
    pub core_kept: usize,
    /// New clauses deleted as they hold modulo associativity and
    /// commutativity (`ac`).
    pub ac_tautologies: usize,
    /// New clauses deleted as valid in logic with equality (`etr`).
    pub deep_tautologies: usize,
    /// Literals rewritten by an inequation of their clause (`irw`).
    pub inner_rewritten: usize,
    /// Subsumption demodulations (`fsd`): new or given clauses with a
    /// literal rewritten by an active clause with an equation.
    pub fsd: usize,
    /// Closed terms named by epsilon terms (`tgt`, `insN`), and those left
    /// without a name: the order does not put them above it, or their unit
    /// is not kept.
    pub named: usize,
    pub unnamed: usize,
}

/// The settings of `eres`, for the usage text.
pub const SETTINGS: &str = "\
eres:wN     heaviest clause kept (1000)
eres:aN     oldest clauses given, of every nine (1)
eres:nosel  no literal selection
eres:sN     literal selection N, numbered as in
            Vampire; a clause infers on its selected
            literals, else on its maximal ones:
            22 the heaviest negative literal (default)
            21 the same if several literals are
               maximal
            20 none (as nosel)
            1  a negative literal maximal among the
               negative ones
            0  every literal
            2, 3, 4, 10: the best negative literal,
               or the maximal ones if all are better
               than it; better is, until one differs:
            2  heavier
            3  not a positive equation, fewer
               variables as arguments, fewer
               distinct variables
            4  not a positive equation, fewer
               variables as arguments, fewer
               variable occurrences, heavier
            10 a negative equation, heavier, negative
            1002, 1003, 1004, 1010: the best literal
               alone, as 2, 3, 4, 10 rank them; not
               complete
            11 the negative literal that resolves with
               the fewest active literals when the
               clause is given (or the maximal one,
               if alone and positive), ties as 3
            1011 the same among all literals; not
               complete
            -N as N, positive literals in place of
               negative ones (not equations);
               complete without equality if N is
eres:smaxN  no selection in clauses of more than N
            literals: they infer on maximal ones
eres:sposN  selection only in clauses with at least
            N positive literals
eres:head   a positive literal greater than the
            others is the only one resolved on
eres:after  no resolution or factoring on a maximal
            literal that is no longer maximal once
            the unifier is applied
eres:depth  the age picks take the shallowest
            clause, the lightest of them
eres:q=PLAN queues of given clauses, in place of aN
            and depth (default 1age/4w@neg/4w@-neg):
            queues joined by /, each with its picks
            per round, its order (criteria joined
            by .; -: largest first), maybe @C or
            @-C: only the clauses of class C, or
            only the others. Criteria: age w sym
            (symbols, whatever fw..nwc) depth lits
            plits (positive literals) vars maxlit
            (heaviest literal) far (symbols that no
            goal clause has) rnd (random, by seedN)
            level (the round of the axiom selection,
            NAME:sine..., that reaches its input,
            even if nothing is left out: 0 for the
            goal, one more than the last if none
            does; of a derived clause, the least of
            its premises), or a class: 0 in it, 1
            out. Classes: neg pos (no positive, no
            negative literal) unit ground horn goal
            (descends from the negated conjecture)
            hint (subsumes a clause of --hints that
            no given clause subsumes yet) lvK (of
            level K at most) core (depends on a part
            that avsoft last failed to keep)
eres:seedN  the seed of rnd and rq (0)
eres:rq     the queue of each pick is drawn at
            random, with the odds of its picks
eres:actN   stop (give up) when N clauses have been
            given, after the input clauses
eres:lrs    limited resource strategy: new clauses
            that the search cannot give before the
            time limit (or actN), from the rate of
            the picks so far, are dropped
            (incomplete)
eres:lrsN   lrs, with N/10 times that estimate (lrs5
            drops more, lrs20 less)
eres:keepN  when more than N clauses wait, the
            derived ones that the next N/2 picks
            would not take are deleted (incomplete)
eres:deepen when the search runs out of clauses
            after wN, actN, lrs or keepN dropped
            some, start again from the input with
            those limits doubled
eres:fwN    in the weight w of the queues, function
            and predicate symbols weigh N (1)
eres:vwN    variables weigh N in w (1)
eres:ewN    epsilon symbols weigh N in w (as fw)
eres:pmN    positive literals weigh N/10 in w (10)
eres:mlN    the heaviest literal weighs N/10 in w
            (10); wN still limits the symbols
eres:cmN    symbols that no goal clause has weigh
            N/10 in w (10)
eres:nwcN   clauses that do not descend from the
            goal weigh N/10 in w (10)
eres:wait   the input clauses wait in the queues as
            derived ones do, instead of being given
            first
eres:lvage  an input clause is as deep as its level:
            depth puts first what is near the goal
eres:sos    set of support: every inference has a
            premise that descends from the goal
            (incomplete; gives up without a goal)
eres:sost   sos, where the input clauses outside
            the support infer on all their literals
eres:axioms equality by its axioms
eres:ac     with native equality, delete a new
            clause with an equation whose sides are
            equal modulo the commutative and the
            associative symbols of the input (unit
            clauses state their laws, which stay),
            as E's AC handling
eres:etr    with native equality, delete a new
            clause that is valid in logic with
            equality, as congruence closure shows,
            as Vampire's equational tautology
            removal
eres:irw    with native equality, inner rewriting:
            an inequation s != t of a clause, s
            greater than t, rewrites s to t in the
            other literals, as Vampire's inner
            rewriting
eres:fsd    with native equality, subsumption
            demodulation: an active clause l = r | C
            whose C lies in a new or given clause at
            some values rewrites l to r, at those
            values, in another literal of it, as
            Vampire's forward subsumption
            demodulation (not in higher-order
            problems)
eres:tgt    name the closed subterms of the goal
            clauses (not constants) by epsilon
            terms: the name e of t is eps x. x = t,
            a constant; its critical formula at t
            gives t = e, which rewrites t to e, as
            Vampire's tgt=ground (with native
            equality, not in higher-order problems)
eres:insN   name alike the closed sides of at least
            N symbols (10 without N; not constants)
            of the inequations of the input clauses:
            s != t | C becomes s != e | C, and t is
            rewritten apart, in t = e, as with
            Vampire's inequality splitting
eres:fsr    subsumption resolution: a literal of a
            new clause goes when an active clause
            resolves it away
eres:cond   condensation: a new clause becomes an
            instance of it with fewer literals
eres:bs     backward subsumption: a clause that
            becomes active deletes the active
            clauses it subsumes
eres:bsr    backward subsumption resolution: a
            clause that becomes active cuts a
            literal from active clauses, as fsr
            does from new ones
eres:orphans
            when bs, bsr or rewriting deletes an
            active clause, the waiting clauses
            inferred from it go too
eres:idx=fv a new clause of more than six literals
            looks for the active clauses that
            subsume it in a trie of feature
            vectors (literal counts by predicate
            and sign, symbol counts), not in a
            tree by one literal. The same search:
            faster with many predicates, slower
            with few (default idx=trees)
eres:udel   unit deletion of the given clause: the
            literals that active unit clauses delete
            go when it is picked (always so with
            equality)
eres:kdel   unit deletion by the unit clauses that
            wait too, each made when first used
eres:contractN
            every N given clauses, the unit clauses
            among them simplify the waiting clauses:
            those they subsume go, those with a
            literal they delete are derived again
            without it
eres:nmN    name the subformulas of more than N
            clauses in every input (else only in
            inputs of more than 256 clauses, N 16);
            equal subformulas share their name
eres:pure   leave out the input clauses with a
            predicate of one sign only in the
            clauses left (not equality)
eres:bce    leave out the blocked input clauses,
            those with a literal whose resolvents
            are all tautologies (not with native
            equality)
eres:semf   semantic filter: read as false every
            predicate that no kept input clause
            needs true, and leave out the input
            clauses that this makes true
eres:pe     predicate elimination: the input clauses
            with a predicate that each has once are
            replaced by their resolvents on it, when
            these are no more than they (peN: at
            most N more); not with native equality
eres:prep   simplify the input clauses by each other
            before the search: subsumption, unit
            deletion, subsumption resolution and
            condensation
eres:split  split the input clauses whose literals
            with variables fall into parts that
            share no variable: each part gets a new
            atom without arguments, which stands for
            it in the clause (iProver's ground
            splitting); not with native equality
eres:urr    unit-resulting resolution: a clause and
            unit clauses that resolve away all its
            literals but one give that one, at once
            (not in higher-order problems)
eres:flr    forward literal rewriting: active clauses
            L | M and ~L | ~M rewrite an instance of
            ~L in a new clause to M (L to ~M), if
            smaller; not complete, not on equations
            nor in higher-order problems
eres:nores  no binary resolution: superposition (and
            urr, if set) alone; may give up where
            predicates must be resolved
eres:lcm=M  how literals compare, as Vampire's
            literal_comparison_mode: standard (the
            default: by their atoms), predicate (by
            the precedence of their predicates first,
            equations lowest), reverse (as predicate,
            and of one predicate the negative literals
            below the positive ones and in reverse
            order; not complete)
eres:satcheckN
            SAT check: every N given clauses (500
            without N), the SAT problem gets the
            given clauses so far with every variable
            set to one constant, and is solved (at
            most 10000 conflicts): unsatisfiable,
            it is a refutation
eres:gs     global subsumption: a new clause loses
            the literals that unit propagation over
            the input and given clauses, their
            variables read as constants, shows
            unnecessary (not in higher-order
            problems)
eres:gsi    the same on the input clauses, before
            the search
eres:probe  the unit clauses that the input clauses
            imply by unit propagation, their
            variables read as constants, literal by
            literal, join them before the search
eres:avatar a given clause that falls into parts
            without common variables is split: a
            second SAT solver chooses the parts that
            hold, and clauses carry the parts they
            depend on (first order without native
            equality)
eres:avsoft with avatar: the solver keeps the parts
            it chose before when it can
";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options {
    /// The heaviest clause kept.
    pub max_weight: u32,
    /// The selection function, numbered as Vampire's (`select`): 22, the
    /// heaviest negative literal, by default; 20, nothing, with `nosel`.
    pub selection: u32,
    /// No selection in a clause of more than this many literals (`smaxN`):
    /// it infers on its maximal literals, which is always allowed.
    pub select_max: u32,
    /// No selection in a clause with fewer than this many positive literals
    /// (`sposN`), as E's `--selection-pos-min`.
    pub select_pos: u32,
    /// A negative selection number (`s-N`): the selection takes positive
    /// literals for negative ones and the converse, except equations.
    pub reversed: bool,
    /// Unless a positive literal is greater and heavier than every other
    /// one: then nothing is selected and the clause resolves on that literal
    /// alone, as Vampire's complete selections do (greater by precedence
    /// alone does not count, so that `p(X) | ~q(X)` consumes `q` facts).
    pub head: bool,
    /// Skip a resolution or factoring on a maximal literal (nothing
    /// selected) that is no longer maximal under the unifier.
    pub after: bool,
    /// Reason about equality with its axioms, not natively.
    pub axioms: bool,
    /// With native equality, delete the new clauses that hold modulo the
    /// commutative and associative symbols of the input (`ac`).
    pub ac: bool,
    /// With native equality, delete the new clauses that are valid in
    /// logic with equality (`etr`).
    pub etr: bool,
    /// With native equality, an inequation `s != t` of a clause, `s > t`,
    /// rewrites `s` to `t` in its other literals (`irw`).
    pub irw: bool,
    /// With native equality, an active clause `l = r | C` rewrites `l` to
    /// `r` in a clause that contains `C`, at the values that put it
    /// there: subsumption demodulation (`fsd`).
    pub fsd: bool,
    /// Name the closed subterms of the goal clauses by epsilon terms,
    /// which they rewrite to (`names`), as Twee's goal transformation.
    pub tgt: bool,
    /// Name alike the closed sides of at least this many symbols of the
    /// inequations of the input clauses (0: none), as Vampire's inequality
    /// splitting does with new predicates.
    pub ins: u32,
    /// Make lambda terms in the search (`abstraction`).
    pub pattern: bool,
    /// Of every nine clauses given, this many (1 if not set) are the
    /// oldest; the others are the lightest, half of them with a negative
    /// literal.
    pub age: Option<u64>,
    /// The age picks take the shallowest clause (fewest inference steps
    /// from the input), the lightest of them, instead of the oldest, as
    /// Vampire's age does.
    pub depth: bool,
    /// The queues of given clauses, if set: in place of `age` and `depth`.
    pub plan: Option<Plan>,
    /// The seed of the criterion `rnd` of the queues and of `rq`.
    pub seed: u32,
    /// The queue of each pick is drawn at random (`Plan::random`).
    pub rq: bool,
    /// Stop when this many clauses have been given (0: never), after the
    /// input clauses: a bound on the search that does not depend on the
    /// speed of the machine.
    pub act: u32,
    /// Limited resource strategy (`lrs`), if not 0: new clauses that the
    /// search cannot give before its end are dropped; the estimate of
    /// what it can give is multiplied by `lrs` tenths.
    pub lrs: u32,
    /// At most this many waiting clauses (0: no bound): when more wait,
    /// the derived ones that the next `keep / 2` picks would not take are
    /// deleted, as E's `--delete-bad-limit` does. A bound on the memory.
    pub keep: u32,
    /// When the search runs out of clauses after a limit (`max_weight`,
    /// `act`, `lrs`, `keep`) dropped some, start again from the input
    /// clauses with those limits doubled, rather than give up: iterative
    /// deepening, as iProver's `--sup_iter_deepening`.
    pub deepen: bool,
    /// The input clauses (but the definitions of a higher-order problem)
    /// wait in the queues, instead of being given before any other, as in
    /// Vampire and E.
    pub wait: bool,
    /// An input clause is as deep as the level of its input in the axiom
    /// selection (Vampire's `sine_to_age`).
    pub lvage: bool,
    /// The parameters of the weight `w` of the queues.
    pub weights: Weights,
    /// Set of support: only inferences with a premise that descends from
    /// the goal.
    pub sos: Sos,
    /// Forward subsumption resolution: a literal of a new clause goes when
    /// an active clause and the rest of the new clause resolve it away.
    pub fsr: bool,
    /// Condensation: a new clause becomes an instance of itself with fewer
    /// literals, which subsumes it.
    pub cond: bool,
    /// Backward subsumption: a clause that becomes active deletes the
    /// active clauses it subsumes.
    pub bs: bool,
    /// Backward subsumption resolution: an active clause that a clause
    /// becoming active resolves a literal away from is replaced by the
    /// clause without it.
    pub bsr: bool,
    /// Orphan deletion: when backward simplification deletes an active
    /// clause, the waiting clauses inferred from it go too.
    pub orphans: bool,
    /// Forward subsumption of a new clause of more than six literals asks
    /// a feature vector index (`idx=fv`), in place of the tree by one
    /// literal: the same answers, other work.
    pub fv: bool,
    /// Unit deletion of the given clause: a clause that waited while unit
    /// clauses became active loses the literals they delete when it is
    /// picked, as with equality, where it is also rewritten.
    pub udel: bool,
    /// Unit deletion by the unit clauses that wait as well as by the active
    /// ones, as in Vampire's Otter loop: such a unit is made when first
    /// used, so that it is a premise as an active one is.
    pub kdel: bool,
    /// Every this many given clauses (0: never), the unit clauses among
    /// them simplify the waiting clauses: those they subsume go, those
    /// with literals they delete are derived again shorter.
    pub contract: u32,
    /// Name the subformulas of more than this many clauses in every input
    /// (`nmN`), as Vampire's `naming`; without it, only the inputs of more
    /// than `MAX_CLAUSES` clauses are named, at `NAME_ABOVE`.
    pub naming: Option<u32>,
    /// Leave out the input clauses with a pure predicate, one that occurs
    /// with one sign only in the clauses left.
    pub pure: bool,
    /// Leave out the blocked input clauses: those with a literal on which
    /// every resolvent is a tautology.
    pub bce: bool,
    /// Leave out the input clauses that the semantic filter makes true.
    pub semf: bool,
    /// Predicate elimination: replace the input clauses with a predicate by
    /// their resolvents on it, if these are at most this many more.
    pub pe: Option<u32>,
    /// Simplify the input clauses by each other before the search.
    pub prep: bool,
    /// Split the input clauses whose parts share no variable, each part
    /// named by a new atom (`split`).
    pub split: bool,
    /// Unit-resulting resolution, beside resolution.
    pub urr: bool,
    /// Forward literal rewriting by the equivalences of active clauses.
    pub flr: bool,
    /// No binary resolution, as Vampire's `br=off`: superposition and
    /// unit-resulting resolution (`urr`) do the work. Equations are never
    /// resolved on with native equality, so this matters only where
    /// predicates are.
    pub nores: bool,
    /// How literals compare in the order (`lcm=`), for the maximal
    /// literals and the selections that use them.
    pub literals: order::Literals,
    /// Every this many given clauses (0: never), the SAT problem gets the
    /// clauses given since the last time with their variables at `bot`,
    /// and is solved, as E's `--satcheck`.
    pub satcheck: u32,
    /// Global subsumption: a new clause loses the literals that unit
    /// propagation over the input and given clauses, variables read as
    /// constants, shows unnecessary.
    pub gs: bool,
    /// The same on the input clauses, before the search.
    pub gsi: bool,
    /// The unit clauses that the input clauses imply by unit propagation,
    /// variables read as constants, join them before the search.
    pub probe: bool,
    /// Split given clauses into parts without common variables, which a
    /// second SAT solver chooses, as Vampire's AVATAR.
    pub avatar: bool,
    /// With `avatar`, that solver keeps the parts it chose before when it
    /// can (soft assumptions).
    pub avsoft: bool,
}

/// The set of support of `eres`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sos {
    Off,
    On,
    /// With the input clauses that do not descend from the goal eligible
    /// on all their literals (Vampire's total selection for the set of
    /// support), so that the goal reaches literals that selection hides.
    Total,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            max_weight: 1000,
            selection: 22,
            select_max: u32::MAX,
            select_pos: 0,
            reversed: false,
            head: false,
            after: false,
            axioms: false,
            ac: false,
            etr: false,
            irw: false,
            fsd: false,
            tgt: false,
            ins: 0,
            pattern: false,
            age: None,
            depth: false,
            plan: None,
            seed: 0,
            rq: false,
            act: 0,
            lrs: 0,
            keep: 0,
            deepen: false,
            wait: false,
            lvage: false,
            weights: Weights::default(),
            sos: Sos::Off,
            fsr: false,
            cond: false,
            bs: false,
            bsr: false,
            orphans: false,
            fv: false,
            udel: false,
            kdel: false,
            contract: 0,
            naming: None,
            pure: false,
            bce: false,
            semf: false,
            pe: None,
            prep: false,
            split: false,
            urr: false,
            flr: false,
            nores: false,
            literals: order::Literals::Standard,
            satcheck: 0,
            gs: false,
            gsi: false,
            probe: false,
            avatar: false,
            avsoft: false,
        }
    }
}

impl Options {
    /// Reads a setting of the strategy string (`nosel`, `w48`, `s10`);
    /// false if it is not one of `eres`, or if it mixes `q=` with `aN` or
    /// `depth`.
    pub fn set(&mut self, s: &str) -> bool {
        // a plan has digits, which `setting` would split at
        if let Some(plan) = s.strip_prefix("q=") {
            self.plan = Plan::parse(plan).filter(|_| self.age.is_none() && !self.depth);
            return self.plan.is_some();
        }
        if let Some(mode) = s.strip_prefix("lcm=") {
            let Some(&(m, _)) = order::LITERALS.iter().find(|x| x.1 == mode) else { return false };
            self.literals = m;
            return true;
        }
        if let Some(index) = s.strip_prefix("idx=") {
            self.fv = match index {
                "trees" => false,
                "fv" => true,
                _ => return false,
            };
            return true;
        }
        let (name, n) = crate::strategy::setting(s);
        if let Some(n) = n
            && self.weights.set(name, n)
        {
            return true;
        }
        match (name, n) {
            ("nosel", None) => self.selection = 20,
            ("s", Some(n)) if select::SELECTIONS.contains(&n) => (self.selection, self.reversed) = (n, false),
            ("s-", Some(n)) if select::SELECTIONS.contains(&n) => (self.selection, self.reversed) = (n, true),
            ("smax", Some(n)) => self.select_max = n,
            ("spos", Some(n)) => self.select_pos = n,
            ("head", None) => self.head = true,
            ("after", None) => self.after = true,
            ("depth", None) if self.plan.is_none() => self.depth = true,
            ("pattern", None) => self.pattern = true,
            ("axioms", None) => self.axioms = true,
            ("ac", None) => self.ac = true,
            ("etr", None) => self.etr = true,
            ("irw", None) => self.irw = true,
            ("fsd", None) => self.fsd = true,
            ("tgt", None) => self.tgt = true,
            ("ins", None) => self.ins = 10,
            ("ins", Some(n)) if n > 0 => self.ins = n,
            ("wait", None) => self.wait = true,
            ("lvage", None) => self.lvage = true,
            ("seed", Some(n)) => self.seed = n,
            ("rq", None) => self.rq = true,
            ("act", Some(n)) => self.act = n,
            ("lrs", None) => self.lrs = 10,
            ("lrs", Some(n)) if n > 0 => self.lrs = n,
            ("keep", Some(n)) if n > 0 => self.keep = n,
            ("deepen", None) => self.deepen = true,
            ("sos", None) => self.sos = Sos::On,
            ("sost", None) => self.sos = Sos::Total,
            ("fsr", None) => self.fsr = true,
            ("cond", None) => self.cond = true,
            ("bs", None) => self.bs = true,
            ("bsr", None) => self.bsr = true,
            ("orphans", None) => self.orphans = true,
            ("udel", None) => self.udel = true,
            ("kdel", None) => self.kdel = true,
            ("contract", Some(n)) if n > 0 => self.contract = n,
            ("nm", Some(n)) if n >= 1 => self.naming = Some(n),
            ("pure", None) => self.pure = true,
            ("bce", None) => self.bce = true,
            ("semf", None) => self.semf = true,
            ("pe", n) => self.pe = Some(n.unwrap_or(0)),
            ("prep", None) => self.prep = true,
            ("split", None) => self.split = true,
            ("urr", None) => self.urr = true,
            ("flr", None) => self.flr = true,
            ("nores", None) => self.nores = true,
            ("satcheck", None) => self.satcheck = 500,
            ("satcheck", Some(n)) if n > 0 => self.satcheck = n,
            ("gs", None) => self.gs = true,
            ("gsi", None) => self.gsi = true,
            ("probe", None) => self.probe = true,
            ("avatar", None) => self.avatar = true,
            ("avsoft", None) => self.avsoft = true,
            ("w", Some(n)) => self.max_weight = n,
            ("a", Some(n)) if self.plan.is_none() => self.age = Some((n as u64).min(9)),
            _ => return false,
        }
        true
    }

    /// The queues of given clauses.
    pub fn plan(&self) -> Plan {
        let plan = self.plan.unwrap_or(Plan::eres(self.age.unwrap_or(1), self.depth));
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
        match (self.selection, self.reversed) {
            (n, false) if n == d.selection => {}
            (20, false) => out.push("nosel".to_string()),
            (n, reversed) => out.push(format!("s{}{n}", if reversed { "-" } else { "" })),
        }
        if self.select_max != d.select_max {
            out.push(format!("smax{}", self.select_max));
        }
        if self.select_pos != d.select_pos {
            out.push(format!("spos{}", self.select_pos));
        }
        let flags = [
            (self.head, "head"),
            (self.after, "after"),
            (self.depth, "depth"),
            (self.wait, "wait"),
            (self.sos == Sos::On, "sos"),
            (self.sos == Sos::Total, "sost"),
            (self.axioms, "axioms"),
            (self.ac, "ac"),
            (self.etr, "etr"),
            (self.irw, "irw"),
            (self.fsd, "fsd"),
            (self.tgt, "tgt"),
            (self.pattern, "pattern"),
            (self.fsr, "fsr"),
            (self.cond, "cond"),
            (self.bs, "bs"),
            (self.bsr, "bsr"),
            (self.orphans, "orphans"),
            (self.udel, "udel"),
            (self.kdel, "kdel"),
            (self.lvage, "lvage"),
            (self.rq, "rq"),
            (self.deepen, "deepen"),
            (self.pure, "pure"),
            (self.bce, "bce"),
            (self.semf, "semf"),
            (self.prep, "prep"),
            (self.split, "split"),
            (self.urr, "urr"),
            (self.flr, "flr"),
            (self.nores, "nores"),
            (self.gs, "gs"),
            (self.gsi, "gsi"),
            (self.probe, "probe"),
            (self.avatar, "avatar"),
            (self.avsoft, "avsoft"),
            (self.fv, "idx=fv"),
        ];
        out.extend(flags.iter().filter(|f| f.0).map(|f| f.1.to_string()));
        let numbers = [
            (self.seed, "seed"),
            (self.act, "act"),
            (self.keep, "keep"),
            (self.satcheck, "satcheck"),
            (self.contract, "contract"),
            (self.ins, "ins"),
        ];
        out.extend(numbers.iter().filter(|n| n.0 != 0).map(|n| format!("{}{}", n.1, n.0)));
        out.extend(lrs_setting(self.lrs));
        out.extend(self.naming.map(|n| format!("nm{n}")));
        out.extend(self.pe.map(|n| if n == 0 { "pe".to_string() } else { format!("pe{n}") }));
        out.extend(self.age.map(|n| format!("a{n}")));
        out.extend(self.plan.map(|plan| format!("q={plan}")));
        out.extend(self.weights.settings());
        if let Some(x) = order::LITERALS.iter().find(|x| x.0 == self.literals && x.0 != d.literals) {
            out.push(format!("lcm={}", x.1));
        }
        out
    }
}

/// `lrs` or `lrsN` as `set` reads it, if `lrs` is on.
pub fn lrs_setting(lrs: u32) -> Option<String> {
    match lrs {
        0 => None,
        10 => Some("lrs".to_string()),
        n => Some(format!("lrs{n}")),
    }
}

/// An inference queued by `given`.
#[derive(Clone, Copy)]
enum Task {
    /// Clause, literal, partner, literal.
    Resolve(u32, u32, u32, u32),
    /// Clause, literals: the second goes.
    Factor(u32, u32, u32),
    /// From a clause, literal and side, into a clause, literal and subterm.
    Superpose(u32, u32, u32, u32, u32, TermId),
    /// Equality resolution: clause, literal.
    Reflect(u32, u32),
    /// Equality factoring: clause, literals.
    EqFactor(u32, u32, u32),
}

pub struct Eres {
    gvars: Vec<Vec<(u32, TermId)>>,
    /// The atoms `$defN(vars)` of inputs too large to put in clausal form by
    /// distribution (of every input with `nmN`), named by definitions, and
    /// those of the parts of split clauses (`split`): what each stands for.
    /// A clause with one stands for the clause with it expanded, so its
    /// epsilon terms and critical formulas never mention it.
    defs: Defs,
    ndefs: usize,
    clauses: Vec<Clause>,
    /// The literals inferences use, of active clauses: the selected ones,
    /// and the maximal ones of clauses without selection. Slots into
    /// `slots`: (clause, literal).
    act: FxHashMap<(SymId, bool), Index>,
    slots: Vec<(u32, u32)>,
    /// Every active clause by one literal, for forward subsumption of long
    /// new clauses: its heaviest, and of those the one whose predicate and
    /// sign new clauses had least often so far, so that it is retrieved for
    /// few of them.
    by_lit: FxHashMap<(SymId, bool), DTree>,
    /// Every active clause again, for short new clauses, in perfect
    /// discrimination trees: unit clauses by their literal, the others by
    /// two literals at once (their argument lists one after the other, the
    /// two in the order of predicate and sign). A clause found in `sub1` or
    /// `sub2` (two literals) subsumes the query, with no matching left; one
    /// found in `subs` (three literals or more, by its two heaviest, chosen
    /// as for `by_lit`) has two literals that match two of the query's at
    /// once, and is then matched whole.
    sub1: FxHashMap<(SymId, bool), PDTree>,
    sub2: FxHashMap<(SymId, bool, SymId, bool), PDTree>,
    subs: FxHashMap<(SymId, bool, SymId, bool), PDTree>,
    /// With `idx=fv`, every active clause by its features, for long new
    /// clauses, in place of `by_lit`.
    fv_index: Option<subsume::FvIndex>,
    pbuf: Vec<TermId>,
    /// How many literals of each predicate and sign new clauses had.
    queries: FxHashMap<(SymId, bool), u64>,
    /// Active unit clauses, for unit deletion.
    units: FxHashMap<(SymId, bool), DTree>,
    /// With `kdel`, the unit clauses that wait (input and derived), by
    /// their literal, for unit deletion too. Those given or deleted since
    /// stay, and are skipped.
    kept_units: FxHashMap<(SymId, bool), PDTree>,
    /// With `bs` or `bsr`, the active clauses under each of their
    /// literals, by predicate and sign, with the number of entries, for
    /// backward simplification. Dead ones stay, and are skipped.
    back: FxHashMap<(SymId, bool), (usize, DTree)>,
    inputs_left: VecDeque<u32>,
    /// The kept clauses that wait to be given (`given.rs`), and their
    /// weight `w` for the queues.
    queues: Queues,
    /// With `lrs`, when to set the limits of the queues.
    lrs: Option<Lrs>,
    /// The hints, if a queue uses the class `hint`.
    hints: Hints,
    weigher: Weigher,
    opts: Options,
    bot: TermId,
    /// Is the size bound on the dag (`under::too_large`)? In a first-order
    /// problem with epsilon terms of its own.
    dag: bool,
    u: Unifier,
    tasks: VecDeque<Task>,
    /// Native equality, if the problem has equality.
    eq: Option<Equality>,
    /// With `ac`, the commutative and associative symbols of the input.
    ac: Option<Ac>,
    /// Definitions, in a higher-order problem.
    beta: Option<Beta>,
    /// Is the inference being made a primitive substitution?
    guess: bool,
    /// Lambda terms made in the search.
    abstraction: Option<Abstraction>,
    refuted: Option<(Vec<Pair>, Vec<Vec<Lit>>)>,
    /// A refutation was dropped at the deadline, its equality lemmas not
    /// found in time: the search is out of time, so running out of
    /// clauses after that is no saturation.
    expired: bool,
    cand: Vec<u32>,
    /// Per clause, the last subsumption test it took part in (`round`): each
    /// candidate is tested once per new clause.
    stamp: Vec<u32>,
    round: u32,
    /// The clauses that subsumed new ones last, most recent first, each
    /// once: tested before the index (on new clauses of three literals or
    /// more), as consecutive new clauses (from one given clause) are often
    /// subsumed by the same one.
    recent: Vec<u32>,
    mbind: Vec<Option<TermId>>,
    mtrail: Vec<u32>,
    /// Per literal of a subsuming candidate: the literals it matches, as a
    /// bit set, and its index.
    mcands: Vec<(u64, u8)>,
    /// With `orphans`, the clauses inferred from each clause (by
    /// resolution, factoring, superposition), for orphan deletion.
    children: FxHashMap<u32, Vec<u32>>,
    /// The clauses the refutation depends on, once there is one.
    proof: Vec<u32>,
    /// Clauses derived now are derived before the search (`pe`, `prep`):
    /// they join the input clauses, given first, instead of the queues.
    preprocessing: bool,
    /// With `urr`, the active unit clauses by their literal, and the
    /// literals of the other active clauses (slots into `urr_slots`:
    /// clause, literal), for unit-resulting resolution.
    urr_units: FxHashMap<(SymId, bool), Index>,
    urr_lits: FxHashMap<(SymId, bool), Index>,
    urr_slots: Vec<(u32, u32)>,
    /// With `flr`, the active clauses of two literals by their literals
    /// with variables renamed (`flr::variant_key`), those whose literals
    /// are rules, and the rules (clause, literal) by left side.
    flr_keys: FxHashMap<[Lit; 2], Vec<u32>>,
    flr_ruled: FxHashSet<u32>,
    flr_rules: Vec<(u32, u8)>,
    flr_index: FxHashMap<(SymId, bool), DTree>,
    /// With `fsd`, the active clauses of two literals or more with a
    /// positive equation, once per such equation (slots into `fsd_slots`:
    /// clause, literal), each under another of its literals; and how many
    /// subsumption demodulations made the clause that `derive` has now.
    fsd_by: FxHashMap<(SymId, bool), DTree>,
    fsd_slots: Vec<(u32, u32)>,
    fsd_chain: u32,
    /// With `satcheck`, the pairs of the clauses given since the last
    /// check, at `bot`.
    sat_pending: Vec<Pair>,
    /// With `contractN`, the unit clauses made active since the last pass,
    /// and how many clauses had been given at that pass.
    fresh: Vec<u32>,
    contracted: usize,
    /// With `gs`, the made clauses for global subsumption.
    ground: Option<Ground>,
    /// With `avatar`, the names of parts and their solver.
    avatar: Option<Avatar>,
    stats: Stats,
}

fn lit_weight(st: &Store, a: AtomId) -> u32 {
    st.atoms[a as usize].args.iter().fold(1u32, |w, &t| w.saturating_add(st.terms[t as usize].weight))
}

fn clause_weight(st: &Store, lits: &[Lit]) -> u32 {
    lits.iter().fold(0u32, |w, &(a, _)| w.saturating_add(lit_weight(st, a)))
}

/// The clausal form of the input formulas that a strategy uses.
pub struct InputClauseSet {
    /// The clauses, each with its input formula, in the order of the
    /// inputs; their variables are lifted variables (`vmap`).
    pub clauses: Vec<(u32, InputClause)>,
    /// Per input formula: is its clausal form made with definitions?
    pub named: Vec<bool>,
    /// What the atoms `$defN` of those definitions stand for.
    pub defs: Defs,
    /// The number of the next definition.
    pub ndefs: usize,
    /// Is an input clause empty? The input is then false.
    pub refuted: bool,
    /// The number of clauses left out for their size (`too_large`).
    pub dropped: usize,
    /// The definitions made, and the subformulas that got a name already
    /// made for an equal one (`naming`).
    pub names: usize,
    pub shared_names: usize,
}

/// The clauses of the lifted input formulas that `using` keeps: by
/// distribution, so that each clause follows propositionally from its
/// formula, or with definitions numbered from `start` when that would make
/// over `MAX_CLAUSES` clauses. Clauses too large are left out: over
/// `MAX_SIZE` as trees, and with `dag` (`under::dag_bound`) too large as
/// dags as well (`under::too_large`); the searches that walk the clauses
/// as trees (fmb, `--print-clauses`) ask for the bound on the tree. With
/// `naming` (`nmN`), every input is clausified with definitions, which name
/// its subformulas above that size and share the names of equal ones (but
/// in higher-order problems).
pub fn input_clause_set(
    st: &mut Store,
    lifted: &[Lifted],
    using: &Using,
    start: usize,
    naming: Option<u32>,
    dag: bool,
) -> InputClauseSet {
    let mut set = InputClauseSet {
        clauses: Vec::new(),
        named: Vec::new(),
        defs: Defs::default(),
        ndefs: start,
        refuted: false,
        dropped: 0,
        names: 0,
        shared_names: 0,
    };
    let named = naming.filter(|_| using.higher.is_none());
    let mut shared = Shared::default();
    for (i, l) in lifted.iter().enumerate() {
        set.named.push(false);
        if using.left_out[i] {
            continue;
        }
        // the lifted variables, as 0..k
        let map: FxHashMap<u32, TermId> =
            l.gvars.iter().enumerate().map(|(k, &(v, _))| (v, st.var(k as u32))).collect();
        let env = |v: u32| map.get(&v).copied();
        let f = st.subst_form(l.lifted, &env, &mut FxHashMap::default(), &mut FxHashMap::default());
        let distributed = if named.is_some() { None } else { distribute(st, f, true, MAX_CLAUSES) };
        let clauses = match distributed {
            Some(clauses) => {
                let mut out = Vec::new();
                // (a large clause is left out before it is renumbered)
                for lits in clauses {
                    if too_large(st, &lits, dag) {
                        set.dropped += 1;
                        continue;
                    }
                    // the variables in order of occurrence, as `input_clause`
                    let (lits, order) = numbered(st, &lits);
                    let vmap = order.iter().map(|&v| l.gvars[v as usize].0).collect();
                    out.push(InputClause { lits, nvars: order.len() as u32, vmap });
                }
                out
            }
            None => {
                // too many clauses, or `naming`: name subformulas by
                // definitions
                let above = named.map_or(NAME_ABOVE, |n| n as usize);
                let share = named.map(|_| &mut shared);
                let (mut cs, defs, n) = clausify_from(st, std::slice::from_ref(l), set.ndefs, above, share);
                set.names += n - set.ndefs;
                set.ndefs = n;
                set.defs.extend(defs);
                set.named[i] = true;
                // as `distribute` does: no repeated literal, no tautology
                if named.is_some() {
                    cs.retain_mut(|c| !tidy(&mut c.lits));
                }
                cs
            }
        };
        for c in clauses {
            if c.lits.is_empty() {
                set.refuted = true;
            } else if !too_large(st, &c.lits, dag) {
                set.clauses.push((i as u32, c));
            } else {
                set.dropped += 1;
            }
        }
    }
    set.shared_names = shared.hits;
    set
}

/// The literals `lits` with their variables numbered `0..` in order of
/// occurrence, and those variables in that order.
fn numbered(st: &mut Store, lits: &[Lit]) -> (Vec<Lit>, Vec<u32>) {
    let mut order: Vec<u32> = Vec::new();
    for &(a, _) in lits {
        for &t in st.atoms[a as usize].args.clone().iter() {
            vars_of(st, t, &mut order);
        }
    }
    let map: FxHashMap<u32, TermId> = order.iter().enumerate().map(|(j, &v)| (v, st.var(j as u32))).collect();
    let env = |v: u32| map.get(&v).copied();
    let mut memo = FxHashMap::default();
    let lits = lits.iter().map(|&(a, s)| (st.subst_atom(a, &env, &mut memo), s)).collect();
    (lits, order)
}

/// Renumber the variables of a derived clause after some of its literals
/// went: those left in `lits` in order, the others (in `pv` only) for
/// `bot`. Their number.
fn renumber(st: &mut Store, lits: &mut [Lit], pv: &mut [(u32, Box<[TermId]>)]) -> u32 {
    let mut order: Vec<u32> = Vec::new();
    for &(a, _) in lits.iter() {
        for &t in st.atoms[a as usize].args.clone().iter() {
            vars_of(st, t, &mut order);
        }
    }
    let n = order.len() as u32;
    let rho: FxHashMap<u32, TermId> = order.iter().enumerate().map(|(i, &v)| (v, st.var(i as u32))).collect();
    let extra = st.var(n);
    let env = |v: u32| Some(rho.get(&v).copied().unwrap_or(extra));
    let mut m = FxHashMap::default();
    for l in lits.iter_mut() {
        l.0 = st.subst_atom(l.0, &env, &mut m);
    }
    for (_, vals) in pv.iter_mut() {
        for t in vals.iter_mut() {
            *t = st.subst_term(*t, &env, &mut m);
        }
    }
    n
}

/// Is the clause valid in logic with equality (`etr`)? As Vampire's
/// equational tautology removal: only a clause with a negative equation,
/// and a positive one or two literals of a predicate with opposite signs,
/// can be, and only those literals take part in the congruence closure.
/// Its variables count as constants: a clause valid so is valid at all its
/// instances.
fn valid_with_equality(st: &Store, eq: SymId, lits: &[Lit]) -> bool {
    let pred = |a: AtomId| st.atoms[a as usize].pred;
    let has = |p: SymId, s: bool| lits.iter().any(|&(a, t)| t == s && pred(a) == p);
    if !has(eq, false) {
        return false;
    }
    let kept: Vec<Lit> = lits
        .iter()
        .copied()
        .filter(|&(a, _)| pred(a) == eq || has(pred(a), true) && has(pred(a), false))
        .collect();
    (has(eq, true) || kept.iter().any(|&(a, _)| pred(a) != eq)) && crate::euf::valid(st, eq, &kept)
}

/// With `avatar` (`under` is then the parts that a clause depends on):
/// may clause `x` simplify that clause? Only if it is live and depends on
/// no part that clause does not: else the clause simplified would be lost
/// when those parts are no longer chosen. Always without `avatar` (`under`
/// is `None`).
fn usable(x: &Clause, under: Option<&[u32]>) -> bool {
    under.is_none_or(|deps| !x.dead && x.deps.iter().all(|d| deps.binary_search(d).is_ok()))
}

impl Saturate for Eres {
    fn saturate(&mut self, st: &mut Store, until: Instant) -> Status {
        let mut ticks = 0u32;
        loop {
            if let Some((pairs, lemmas)) = self.refuted.take() {
                return Status::Refuted(pairs, lemmas);
            }
            ticks = ticks.wrapping_add(1);
            if ticks.is_multiple_of(16) && Instant::now() >= until {
                return Status::Running;
            }
            if let Some(t) = self.tasks.pop_front() {
                let dead = |c: u32| self.clauses[c as usize].dead;
                match t {
                    Task::Resolve(a, _, b, _) | Task::Superpose(a, _, _, b, _, _) if dead(a) || dead(b) => {}
                    Task::Factor(c, ..) | Task::Reflect(c, _) | Task::EqFactor(c, ..) if dead(c) => {}
                    Task::Resolve(a, i, b, j) => {
                        self.guess = self.definition(a) || self.definition(b);
                        self.resolve(st, a, i as usize, b, j as usize);
                        self.guess = false;
                    }
                    Task::Factor(c, i, j) => self.factor(st, c, i as usize, j as usize),
                    Task::Superpose(f, i, k, c, j, t) => {
                        self.guess = self.definition(f);
                        self.superpose(st, f, i as usize, k as usize, c, j as usize, t);
                        self.guess = false;
                    }
                    Task::Reflect(c, i) => self.reflect(st, c, i as usize),
                    Task::EqFactor(c, i, j) => self.eq_factor(st, c, i as usize, j as usize),
                }
                continue;
            }
            // with `avatar`, the parts that hold, once the given clause's
            // inferences are done
            if self.avatar.as_ref().is_some_and(|a| a.dirty) {
                if let Some(status) = self.choose_parts(st) {
                    return status;
                }
                continue;
            }
            if self.contract_due() {
                self.contract(st);
                continue;
            }
            let Some(g) = self.pick() else {
                // the clauses given since the last check, before giving up
                return self.check().unwrap_or(self.no_further());
            };
            self.given(st, g);
            if self.opts.sos != Sos::Off && !self.clauses[g as usize].goal {
                self.keep_supported();
            }
            if self.opts.satcheck > 0
                && self.stats.given.is_multiple_of(self.opts.satcheck as usize)
                && let Some(check) = self.check()
            {
                return check;
            }
        }
    }

    fn statistics(&self) -> String {
        format!("{:?}", self.stats)
    }

    /// The derived clauses of the refutation, but those with an epsilon
    /// term or a named subformula (`defs`): a file cannot give them back.
    fn hints(&self, st: &Store) -> Vec<Vec<Lit>> {
        let derived = |&&c: &&u32| matches!(self.clauses[c as usize].origin, Origin::Derived { .. });
        let readable = |&(a, _): &Lit| {
            let x = &st.atoms[a as usize];
            !self.defs.contains_key(&x.pred) && x.args.iter().all(|&t| st.terms[t as usize].eps_depth == 0)
        };
        let clauses = self.proof.iter().filter(derived).map(|&c| &self.clauses[c as usize].lits);
        clauses.filter(|lits| lits.iter().all(readable)).map(|lits| lits.to_vec()).collect()
    }

    fn deadline(&mut self, end: Option<Instant>) {
        if let Some(lrs) = &mut self.lrs {
            lrs.end = end;
        }
        if let Some(eq) = &mut self.eq {
            eq.end = end;
        }
        if let Some(a) = &mut self.avatar {
            a.deadline(end);
        }
    }

    fn lambdas(&self) -> &[Lambda] {
        self.abstraction.as_ref().map_or(&[], |x| &x.lambdas)
    }

    fn stopped(&self) -> &'static str {
        let s = &self.stats;
        if self.opts.act != 0 && s.given >= self.opts.act as usize {
            "at its bound on the given clauses"
        } else if s.large_inputs + s.heavy + s.limited + s.pruned + s.unqueued + s.unsupported + s.lemma_stops
            > 0
        {
            "no clause left to give, but some were left out"
        } else {
            "no clause left to give"
        }
    }
}

impl Eres {
    /// The search on the input, with `end` the deadline of the search: the
    /// preprocessing heeds it too, as the equality lemmas of a refutation
    /// of the input by global subsumption may take long to find.
    pub fn new(
        st: &mut Store,
        lifted: &[Lifted],
        bot: TermId,
        opts: Options,
        using: &Using,
        end: Option<Instant>,
    ) -> Self {
        st.literals = opts.literals;
        let mut me = Eres {
            gvars: Vec::new(),
            defs: Defs::default(),
            ndefs: 0,
            clauses: Vec::new(),
            act: FxHashMap::default(),
            slots: Vec::new(),
            by_lit: FxHashMap::default(),
            subs: FxHashMap::default(),
            sub1: FxHashMap::default(),
            sub2: FxHashMap::default(),
            fv_index: None,
            pbuf: Vec::new(),
            queries: FxHashMap::default(),
            units: FxHashMap::default(),
            kept_units: FxHashMap::default(),
            back: FxHashMap::default(),
            inputs_left: VecDeque::new(),
            queues: Queues::new(opts.plan()),
            lrs: (opts.lrs != 0).then(|| Lrs::new(opts.lrs, opts.act)),
            hints: Hints::default(),
            weigher: Weigher::new(opts.weights, None),
            opts,
            bot,
            dag: dag_bound(st, using.higher.is_none()),
            u: Unifier::default(),
            tasks: VecDeque::new(),
            eq: using.native.then(|| Equality::new(st.sym("=", 2, true))),
            ac: None,
            guess: false,
            abstraction: using.higher.as_ref().filter(|_| opts.pattern).map(|h| Abstraction::new(h.0)),
            beta: using.higher.as_ref().map(|(sorts, _)| Beta::new(st, sorts)),
            refuted: None,
            expired: false,
            cand: Vec::new(),
            stamp: Vec::new(),
            round: 0,
            recent: Vec::new(),
            mbind: Vec::new(),
            mtrail: Vec::new(),
            mcands: Vec::new(),
            children: FxHashMap::default(),
            proof: Vec::new(),
            preprocessing: false,
            urr_units: FxHashMap::default(),
            urr_lits: FxHashMap::default(),
            urr_slots: Vec::new(),
            flr_keys: FxHashMap::default(),
            flr_ruled: FxHashSet::default(),
            flr_rules: Vec::new(),
            flr_index: FxHashMap::default(),
            fsd_by: FxHashMap::default(),
            fsd_slots: Vec::new(),
            fsd_chain: 0,
            sat_pending: Vec::new(),
            fresh: Vec::new(),
            contracted: 0,
            ground: None,
            avatar: (opts.avatar && !using.native && using.higher.is_none())
                .then(|| Avatar::new(opts.avsoft)),
            stats: Stats::default(),
        };
        me.deadline(end);
        let levels = using.input_levels();
        let set = input_clause_set(st, lifted, using, me.ndefs, opts.naming, me.dag);
        me.gvars = lifted.iter().map(|l| l.gvars.clone()).collect();
        (me.defs, me.ndefs) = (set.defs, set.ndefs);
        me.stats.large_inputs = set.dropped;
        if set.refuted {
            me.refuted = Some(Default::default()); // an input is false: the SAT solver sees it
        }
        // per input clause: does it stay, whatever the settings?
        let mut fixed = Vec::new();
        for (i, c) in set.clauses {
            let i = i as usize;
            let own = me.gvars[i].clone().into_boxed_slice();
            let id = me.push(st, c.lits, c.nvars, Origin::Input, own, c.vmap, Some(Box::new([])));
            me.mark_input(id, using.goal[i], levels[i]);
            me.inputs_left.push_back(id);
            me.stats.input_clauses += 1;
            let head = using.higher.as_ref().and_then(|h| h.1[i].as_ref());
            if let (false, Some(head)) = (set.named[i], head) {
                me.define(st, id, head);
            }
            fixed.push(using.own[i]);
        }
        (me.stats.names, me.stats.shared_names) = (set.names, set.shared_names);
        if let (true, Some(eq)) = (opts.ac, me.eq_pred()) {
            me.ac = Ac::of_inputs(st, eq, me.clauses.iter().map(|c| &c.lits[..]));
        }
        // with `idx=fv`, its features, from the input clauses, before the
        // preprocessing below indexes any clause
        if opts.fv {
            me.fv_index = Some(subsume::FvIndex::new(st, &me.clauses));
        }
        if opts.pure || opts.bce || opts.semf {
            me.prune(st, &fixed);
        }
        if opts.pe.is_some() {
            me.eliminate_predicates(st, &fixed);
        }
        if opts.prep {
            me.interreduce(st, &fixed);
        }
        if opts.split {
            me.split_inputs(st);
        }
        if (opts.gs || opts.gsi || opts.probe) && me.beta.is_none() && me.refuted.is_none() {
            me.ground_inputs(st);
            if opts.gsi {
                me.shorten_inputs(st, &fixed);
            }
            if opts.probe {
                me.probe_inputs(st);
            }
            if !opts.gs {
                me.ground = None;
            }
        }
        // before the symbols of the goal clauses are read: the names of
        // their terms are among them, as the terms they name
        if (opts.tgt || opts.ins > 0) && me.eq.is_some() && me.beta.is_none() && me.refuted.is_none() {
            me.name_closed_terms(st);
        }
        let goal = me.clauses.iter().filter(|c| c.goal && !c.dead).map(|c| &c.lits[..]);
        me.weigher = Weigher::new(opts.weights, goal_symbols(st, goal));
        // the definitions first
        me.inputs_left.make_contiguous().sort_by_key(|&c| !me.clauses[c as usize].definition);
        if opts.sos != Sos::Off {
            me.support();
        }
        if opts.plan().uses_class(Class::Hint) {
            me.hints = Hints::new(st, using.hints);
        }
        if opts.kdel {
            for c in me.inputs_left.clone() {
                let x = &me.clauses[c as usize];
                if !x.dead && !x.definition && x.lits.len() == 1 {
                    me.keep_unit(st, c);
                }
            }
        }
        if opts.wait {
            me.wait_inputs(st);
        }
        me
    }

    /// With `satcheck`: the pairs that give clause `g`, made, at `bot` (each
    /// variable set to `bot`) from the closed forms of its premises, which
    /// are input formulas or given clauses whose pairs went before: its
    /// justification, and the chain from its own terms to `bot`.
    fn check_later(&mut self, st: &mut Store, g: u32) {
        let x = &self.clauses[g as usize];
        self.sat_pending.extend(x.just.iter().flatten().copied());
        let m: FxHashMap<u32, TermId> = x.ids.iter().map(|&v| (v, self.bot)).collect();
        let own = x.own.clone();
        self.sat_pending.extend(chain(st, &own, &m));
    }

    /// With `gs`, `gsi` or `probe`, before the search: global subsumption
    /// starts from the input clauses, made (those that `pe` and `prep`
    /// derived, too).
    fn ground_inputs(&mut self, st: &mut Store) {
        self.ground = Some(Ground::default());
        let live: Vec<u32> =
            self.inputs_left.iter().copied().filter(|&c| !self.clauses[c as usize].dead).collect();
        for c in live {
            self.make(st, c);
            self.ground_add(st, c);
        }
    }

    /// With `gs`, `gsi` or `probe`: clause `c`, made, joins the clauses of
    /// global subsumption; if they are then unsatisfiable by unit
    /// propagation, those it used refute the input at `bot`.
    fn ground_add(&mut self, st: &mut Store, c: u32) {
        let Some(g) = &mut self.ground else { return };
        let t0 = Instant::now();
        let x = &self.clauses[c as usize];
        debug_assert!(x.just.is_some(), "only made clauses are premises of global subsumption");
        let cone = g.add(&x.lits, c);
        self.stats.ground_clauses = g.len();
        self.stats.us_global += t0.elapsed().as_micros() as u64;
        if let Some(cone) = cone {
            let pv = cone.iter().map(|&p| (p, self.identity(st, p))).collect();
            self.empty(st, pv, &[]);
        }
    }

    /// With `gsi`, before the search: each input clause loses the literals
    /// that the input clauses, itself among them, show unnecessary (as a
    /// new clause does with `gs`). The shorter clause is derived from the
    /// clause and those used, all at the values of their own variables, and
    /// joins the input clauses in its place; it is made at once and joins
    /// global subsumption. `fixed[c]`: input clause `c` stays (an axiom of
    /// εpic's own), as with `prep`.
    fn shorten_inputs(&mut self, st: &mut Store, fixed: &[bool]) {
        let todo: Vec<u32> = self.inputs_left.iter().copied().collect();
        self.preprocessing = true;
        for c in todo {
            let x = &self.clauses[c as usize];
            // a clause too heavy for the search stays as it is: a shorter
            // one might be dropped
            if self.refuted.is_some()
                || x.dead
                || x.definition
                || x.weight > self.opts.max_weight
                || fixed.get(c as usize).copied().unwrap_or(false)
            {
                continue;
            }
            let Some(g) = &mut self.ground else { break };
            let t0 = Instant::now();
            let cut = g.shorten(&x.lits, GS_BUDGET, GS_CONE);
            self.stats.us_global += t0.elapsed().as_micros() as u64;
            let Some(cut) = cut else { continue };
            let x = &mut self.clauses[c as usize];
            (x.dead, x.active) = (true, true);
            let mut lits: Vec<Lit> = cut.keep.iter().map(|&k| x.lits[k]).collect();
            self.stats.gsi_cut += 1;
            let mut pv = Vec::new();
            for p in std::iter::once(c).chain(cut.cone) {
                let vals = self.identity(st, p);
                pv.push((p, vals));
            }
            let n = renumber(st, &mut lits, &mut pv);
            self.derive_made(st, lits, pv, n);
        }
        self.preprocessing = false;
        let clauses = &self.clauses;
        self.inputs_left.retain(|&c| !clauses[c as usize].dead);
    }

    /// With `probe`, before the search (after `gsi`): the unit clauses that
    /// the input clauses imply by unit propagation, variables read as
    /// constants, join them, as iProver's implied units. First each literal
    /// whose complement propagates to a conflict, each unit added at once,
    /// so that it propagates for the next ones; then each literal that
    /// holds without assumptions and is no unit clause yet. A unit is
    /// derived from the clauses used, at the values of their own variables:
    /// they imply it at every value of its variables.
    fn probe_inputs(&mut self, st: &mut Store) {
        let t0 = Instant::now();
        let mut budget = PROBE_BUDGET;
        let vars = self.ground.as_ref().map_or(0, |g| g.vars());
        self.preprocessing = true;
        'vars: for v in 0..vars {
            for sign in [true, false] {
                let Some(g) = &mut self.ground else { break 'vars };
                if self.refuted.is_some() || budget == 0 {
                    break 'vars;
                }
                if let Some((lit, cone)) = g.probe(v, sign, &mut budget) {
                    self.implied_unit(st, lit, cone);
                }
            }
        }
        let units = match &mut self.ground {
            Some(g) if self.refuted.is_none() => g.root_units(GS_CONE),
            _ => Vec::new(),
        };
        for (lit, cone) in units {
            if self.refuted.is_some() {
                break;
            }
            self.implied_unit(st, lit, cone);
        }
        self.preprocessing = false;
        self.stats.us_global += t0.elapsed().as_micros() as u64;
    }

    /// With `probe`: the unit clause `lit` that the clauses `cone` imply,
    /// variables read as constants.
    fn implied_unit(&mut self, st: &mut Store, lit: Lit, cone: Vec<u32>) {
        if cone.len() > GS_CONE {
            return;
        }
        let mut lits = vec![lit];
        let mut pv = Vec::new();
        for p in cone {
            let vals = self.identity(st, p);
            pv.push((p, vals));
        }
        let n = renumber(st, &mut lits, &mut pv);
        self.stats.probe_units += self.derive_made(st, lits, pv, n);
    }

    /// Before the search: derive a clause, as `derive` does, and make the
    /// clauses it keeps at once: they join global subsumption, and later
    /// clauses may use them as premises. How many it kept.
    fn derive_made(&mut self, st: &mut Store, lits: Vec<Lit>, pv: Vec<Premise>, n: u32) -> usize {
        let start = self.clauses.len() as u32;
        self.derive(st, lits, pv, n);
        for d in start..self.clauses.len() as u32 {
            self.make(st, d);
            self.ground_add(st, d);
        }
        (self.clauses.len() as u32 - start) as usize
    }

    /// The variables of clause `p`, as the values of its own variables.
    fn identity(&self, st: &mut Store, p: u32) -> Box<[TermId]> {
        (0..self.clauses[p as usize].nvars).map(|j| st.var(j)).collect()
    }

    /// With `satcheck`: a check of the pairs of the clauses given since the
    /// last one, if there are any.
    fn check(&mut self) -> Option<Status> {
        if self.sat_pending.is_empty() {
            return None;
        }
        self.stats.sat_checks += 1;
        Some(Status::Check(std::mem::take(&mut self.sat_pending), SAT_CONFLICTS))
    }

    /// Clause `id` is one of an input: its marks are those of the input,
    /// whether it is a goal and its level; with `lvage` it is as deep as
    /// its level, as if the inputs of the further rounds of the axiom
    /// selection came later.
    fn mark_input(&mut self, id: u32, goal: bool, level: u32) {
        let c = &mut self.clauses[id as usize];
        (c.goal, c.level) = (goal, level);
        if self.opts.lvage {
            c.depth = level;
        }
    }

    /// A clause of input `input` (literals over its lifted variables
    /// `0..k`): it stands at the input's own terms.
    fn input_clause(&mut self, st: &mut Store, input: u32, lits: Vec<Lit>) -> Option<u32> {
        if too_large(st, &lits, self.dag) {
            self.stats.large_inputs += 1;
            return None;
        }
        let (lits, order) = numbered(st, &lits);
        let gv = &self.gvars[input as usize];
        let ids: Box<[u32]> = order.iter().map(|&v| gv[v as usize].0).collect();
        let own = gv.clone().into_boxed_slice();
        let id = self.push(st, lits, order.len() as u32, Origin::Input, own, ids, Some(Box::new([])));
        self.inputs_left.push_back(id);
        self.stats.input_clauses += 1;
        Some(id)
    }

    /// Store a clause, indexed for forward subsumption.
    #[allow(clippy::too_many_arguments)]
    fn push(
        &mut self,
        st: &Store,
        lits: Vec<Lit>,
        nvars: u32,
        origin: Origin,
        own: Box<[(u32, TermId)]>,
        ids: Box<[u32]>,
        just: Option<Box<[Pair]>>,
    ) -> u32 {
        let weight = clause_weight(st, &lits);
        let sel = if self.unselectable(st, &lits) {
            self.stats.unselected += 1;
            Box::new([])
        } else {
            self.select(st, &lits)
        };
        let id = self.clauses.len() as u32;
        let mask = clause_mask(st, &lits);
        let fv = features(st, &lits);
        if self.dag && tree_size(st, &lits) > MAX_SIZE {
            self.stats.kept_large += 1;
        }
        self.clauses.push(Clause {
            lits: lits.into_boxed_slice(),
            nvars,
            weight,
            mask,
            fv,
            sel,
            definition: false,
            guesses: 0,
            depth: 0,
            goal: false,
            level: 0,
            origin,
            own,
            ids,
            just,
            active: false,
            dead: false,
            deps: Box::new([]),
        });
        id
    }

    /// Take clause `g`: make it, index the literals it infers on, and
    /// queue its inferences with the active clauses.
    fn given(&mut self, st: &mut Store, g: u32) {
        if self.clauses[g as usize].dead {
            return;
        }
        if !self.clauses[g as usize].definition
            && (self.eq.is_some() || self.beta.is_some() || self.opts.udel)
            && self.resimplify(st, g)
        {
            self.stats.given_cut += self.opts.udel as usize;
            return;
        }
        if self.opts.flr && self.beta.is_none() && self.rewrite_given(st, g) {
            return;
        }
        if self.opts.fsd && self.demodulate_given(st, g) {
            return;
        }
        // forward subsumption of the given clause by the active ones: new
        // clauses were only tested against those active at the time
        let c = &self.clauses[g as usize];
        let (lits, weight, mask, fv) = (c.lits.clone(), c.weight, c.mask, c.fv);
        let deps = c.deps.clone();
        let under = self.avatar.is_some().then_some(&deps[..]);
        let t0 = Instant::now();
        let subsumed = self.forward_subsumed(st, &lits, weight, mask, &fv, under);
        self.stats.us_subsume += t0.elapsed().as_micros() as u64;
        if subsumed {
            self.stats.subsumed_given += 1;
            self.clauses[g as usize].dead = true;
            self.clauses[g as usize].active = true; // not to be picked again
            return;
        }
        if self.avatar.is_some() && self.split_given(st, g) {
            return;
        }
        self.index_subsumer(st, g);
        if self.opts.fsd {
            self.index_demodulator(st, g);
        }
        let t0 = Instant::now();
        self.make(st, g);
        self.stats.us_make += t0.elapsed().as_micros() as u64;
        self.stats.given += 1;
        self.clauses[g as usize].active = true;
        if self.opts.satcheck > 0 {
            self.check_later(st, g);
        }
        // global subsumption holds only what follows from the input
        if deps.is_empty() {
            self.ground_add(st, g);
        }
        if !self.hints.is_empty() {
            let c = &self.clauses[g as usize];
            self.stats.hints_met += self.hints.meet(st, &c.lits, c.nvars, c.weight, c.mask, &c.fv);
        }
        let lits = self.clauses[g as usize].lits.clone();
        if lits.len() == 1 {
            let (a, s) = lits[0];
            let pred = st.atoms[a as usize].pred;
            self.units
                .entry((pred, s))
                .or_insert_with(|| DTree::with_large(crate::under::index_large(st)))
                .insert(st, &st.atoms[a as usize].args, g);
            if self.opts.contract > 0 {
                self.fresh.push(g);
            }
        }
        // backward subsumption, and subsumption resolution, of the active
        // clauses
        if self.opts.bs || self.opts.bsr {
            let (subsumed, cut) = self.backward(st, g, self.opts.bs, self.opts.bsr);
            self.stats.back_subsumed += subsumed;
            self.stats.back_cut += cut;
        }
        // a rule simplifies, so it must follow from the input
        if self.opts.flr && self.beta.is_none() && lits.len() == 2 && deps.is_empty() {
            self.literal_rules(st, g);
        }
        if self.opts.urr && self.beta.is_none() {
            self.unit_resulting(st, g);
        }
        let c = &self.clauses[g as usize];
        if self.opts.selection % 1000 == 11
            && !c.definition
            && c.sel.is_empty()
            && !self.unselectable(st, &c.lits)
        {
            self.clauses[g as usize].sel = self.lookahead(st, g);
        }
        let eq = self.eq_pred();
        let elig = self.eligible(st, g);
        self.abstract_given(st, g, &elig);
        if self.clauses[g as usize].definition && !self.clauses[g as usize].sel.is_empty() {
            self.given_definition(st, g);
            return;
        }
        if !self.single_negative(st, g) {
            for &i in &elig {
                let (pi, si) = (st.atoms[lits[i].0 as usize].pred, lits[i].1);
                for j in 0..lits.len() {
                    if j == i
                        || Some(pi) == eq
                        || lits[j].1 != si
                        || st.atoms[lits[j].0 as usize].pred != pi
                        || (j < i && elig.contains(&j))
                    {
                        continue;
                    }
                    self.tasks.push_back(Task::Factor(g, i as u32, j as u32));
                }
            }
        }
        for &i in &elig {
            let (a, s) = lits[i];
            if Some(st.atoms[a as usize].pred) == eq || self.opts.nores {
                continue;
            }
            for (c, j) in self.partners(st, a, !s) {
                self.tasks.push_back(Task::Resolve(g, i as u32, c, j));
            }
        }
        // a variable applied to arguments may be a lambda term
        for i in 0..lits.len() {
            let (a, s) = lits[i];
            if !self.flexible(st, a) {
                continue;
            }
            if let Some(b) = &mut self.beta {
                b.variables.push((g, i as u32));
            }
            if !elig.contains(&i) {
                for (c, j) in self.partners(st, a, !s) {
                    if self.clauses[c as usize].definition {
                        self.tasks.push_back(Task::Resolve(g, i as u32, c, j));
                    }
                }
            }
        }
        for &i in &elig {
            if Some(st.atoms[lits[i].0 as usize].pred) != eq {
                self.index_lit(st, g, i as u32, lits[i].0, lits[i].1);
            }
        }
        if eq.is_some() {
            self.given_equality(st, g, &elig);
        }
    }

    fn index_lit(&mut self, st: &Store, c: u32, i: u32, a: AtomId, sign: bool) {
        let slot = self.slots.len() as u32;
        self.slots.push((c, i));
        let pred = st.atoms[a as usize].pred;
        let fp = fingerprint(st, &st.atoms[a as usize].args);
        self.act.entry((pred, sign)).or_insert_with(Index::new).insert(&fp, slot);
    }

    /// Active literals of sign `sign` that may unify with `a`.
    fn partners(&mut self, st: &Store, a: AtomId, sign: bool) -> Vec<(u32, u32)> {
        let pred = st.atoms[a as usize].pred;
        let Some(idx) = self.act.get(&(pred, sign)) else { return Vec::new() };
        self.cand.clear();
        idx.unifiable(&fingerprint(st, &st.atoms[a as usize].args), &mut self.cand);
        let live = |&(c, _): &(u32, u32)| !self.clauses[c as usize].dead;
        self.cand.iter().map(|&s| self.slots[s as usize]).filter(live).collect()
    }

    fn resolve(&mut self, st: &mut Store, a: u32, i: usize, b: u32, j: usize) {
        self.stats.res_tries += 1;
        let (na, nb) = (self.clauses[a as usize].nvars as usize, self.clauses[b as usize].nvars as usize);
        let (xa, xb) = (self.clauses[a as usize].lits[i].0, self.clauses[b as usize].lits[j].0);
        self.u.reset(na, nb);
        if !unify_atoms(st, &mut self.u, xa, 0, xb, 1) {
            return;
        }
        self.stats.res_unified += 1;
        let mut names = FxHashMap::default();
        let mut memo = FxHashMap::default();
        let mut lits = Vec::new();
        let (la, lb) = (self.clauses[a as usize].lits.clone(), self.clauses[b as usize].lits.clone());
        for (k, &(x, s)) in la.iter().enumerate() {
            if k != i {
                lits.push((resolve_atom(st, &self.u, x, 0, &mut names, &mut memo), s));
            }
        }
        for (k, &(x, s)) in lb.iter().enumerate() {
            if k != j {
                lits.push((resolve_atom(st, &self.u, x, 1, &mut names, &mut memo), s));
            }
        }
        // not with a definition: that is a primitive substitution
        let (ca, cb) = (self.checks_after(st, a, i), self.checks_after(st, b, j));
        if !self.guess && (ca || cb) {
            // the atom resolved on, both sides, its variables named as the
            // resolvent's (others after them)
            let x = resolve_atom(st, &self.u, xa, 0, &mut names.clone(), &mut memo.clone());
            let (sa, sb) = lits.split_at(la.len() - 1);
            if ca && !self.maximal_after(st, (x, la[i].1), sa, true)
                || cb && !self.maximal_after(st, (x, lb[j].1), sb, true)
            {
                self.stats.after_blocked += 1;
                return;
            }
        }
        self.add(st, lits, names, memo, &[(a, 0), (b, 1)]);
    }

    /// With `after`: does clause `c` infer on literal `i` as a maximal
    /// literal (nothing is selected), with other literals? Then an
    /// inference on it needs it still maximal under the unifier
    /// (`maximal_after`). A unit clause always passes: not checked.
    fn checks_after(&self, st: &Store, c: u32, i: usize) -> bool {
        let x = &self.clauses[c as usize];
        self.opts.after && x.sel.is_empty() && x.lits.len() > 1 && maximal(st, self.eq_pred(), &x.lits, i)
    }

    /// Is literal `x`, under the unifier, still maximal among `others`,
    /// the other literals of its clause under the unifier? Strictly, if
    /// `strict` and it is positive for the selection: ordered resolution
    /// resolves on a positive literal only if it is strictly maximal.
    /// Comparing with all of them is comparing with the maximal ones, the
    /// order being stable and transitive.
    fn maximal_after(&self, st: &Store, x: Lit, others: &[Lit], strict: bool) -> bool {
        let eq = self.eq_pred();
        let strict = strict && !self.negative(st, x);
        others.iter().all(|&y| !lit_gt(st, eq, y, x) && !(strict && y == x))
    }

    fn factor(&mut self, st: &mut Store, c: u32, i: usize, j: usize) {
        let n = self.clauses[c as usize].nvars as usize;
        let lits = self.clauses[c as usize].lits.clone();
        if lits[i].1 != lits[j].1 {
            return;
        }
        self.u.reset(n, 0);
        if !unify_atoms(st, &mut self.u, lits[i].0, 0, lits[j].0, 0) {
            return;
        }
        self.stats.factors += 1;
        let mut names = FxHashMap::default();
        let mut memo = FxHashMap::default();
        let mut out = Vec::new();
        for (k, &(x, s)) in lits.iter().enumerate() {
            if k != j {
                out.push((resolve_atom(st, &self.u, x, 0, &mut names, &mut memo), s));
            }
        }
        if self.checks_after(st, c, i) {
            // literal `i` is at `k` in `out`
            let k = i - (j < i) as usize;
            let mut others = out.clone();
            let x = others.remove(k);
            if !self.maximal_after(st, x, &others, false) {
                self.stats.after_blocked += 1;
                return;
            }
        }
        self.add(st, out, names, memo, &[(c, 0)]);
    }

    /// A derived clause, its literals under the unifier (variables named
    /// in `names`), from the premises (clause, bank).
    fn add(
        &mut self,
        st: &mut Store,
        mut lits: Vec<Lit>,
        mut names: FxHashMap<(u32, u8), u32>,
        mut memo: FxHashMap<(TermId, u8), TermId>,
        prem: &[(u32, u8)],
    ) {
        self.stats.generated += 1;
        // duplicates and tautologies
        if tidy(&mut lits) {
            self.stats.tautologies += 1;
            return;
        }
        let n0 = names.len() as u32;
        // the premises at the values of their variables, over the names of
        // the clause's variables (and further ones, which stand for `bot`)
        let pv: Vec<(u32, Box<[TermId]>)> = prem
            .iter()
            .map(|&(p, b)| {
                let vals: Box<[TermId]> = (0..self.clauses[p as usize].nvars)
                    .map(|j| {
                        let v = st.var(j);
                        self.u.resolve_memo(st, v, b, &mut names, &mut memo)
                    })
                    .collect();
                (p, vals)
            })
            .collect();
        let first = self.clauses.len() as u32;
        self.derive(st, lits, pv, n0);
        // the clauses kept (several if it was unfolded) are its children
        if self.opts.orphans {
            for &(p, _) in prem {
                self.children.entry(p).or_default().extend(first..self.clauses.len() as u32);
            }
        }
    }

    /// A derived clause from its premises at the values of their variables,
    /// over its variables `0..n0`, all in `lits`, and further ones. With
    /// native equality any of them may be missing from `lits`.
    fn derive(&mut self, st: &mut Store, mut lits: Vec<Lit>, mut pv: Vec<(u32, Box<[TermId]>)>, n0: u32) {
        // with `avatar`, the parts it depends on: those of its premises; a
        // clause simplifies it only if it depends on no other parts (it
        // would be lost with them)
        let deps = self.deps_of(&pv);
        let under = self.avatar.is_some().then_some(&deps[..]);
        if let Simplified::Tautology = self.simplify(st, &mut lits, &mut pv) {
            self.stats.tautologies += 1;
            return;
        }
        if let (Some(ac), Some(eq)) = (&self.ac, self.eq_pred())
            && ac.holds(st, eq, &lits)
        {
            self.stats.ac_tautologies += 1;
            return;
        }
        if self.opts.etr
            && let Some(eq) = self.eq_pred()
            && valid_with_equality(st, eq, &lits)
        {
            self.stats.deep_tautologies += 1;
            return;
        }
        if let Some(parts) = self.unfold(st, &lits, &pv) {
            for (lits, pv) in parts {
                self.derive(st, lits, pv, n0);
            }
            return;
        }
        // unit deletion: a literal whose complement is an instance of an
        // active unit clause goes, and the unit is a premise
        let mut deleted = self.eq.is_some() || self.beta.is_some();
        // forward literal rewriting, before unit deletion, which may then
        // delete a rewritten literal
        if self.opts.flr && !self.flr_index.is_empty() && self.rewrite_literals(st, &mut lits, &mut pv) {
            deleted = true;
            if tidy(&mut lits) {
                self.stats.tautologies += 1;
                return;
            }
        }
        let mut k = 0;
        while k < lits.len() {
            let (a, s) = lits[k];
            let m = match self.unit_match(st, a, !s, under) {
                None if self.opts.kdel => self.kept_unit_match(st, a, !s, under),
                m => m,
            };
            match m {
                Some(m) => {
                    lits.remove(k);
                    pv.push(m);
                    deleted = true;
                    self.stats.deleted_lits += 1;
                }
                None => k += 1,
            }
        }
        // condensation: an instance of the clause with fewer literals that
        // subsumes it replaces it
        if self.opts.cond {
            while self.condense(st, &mut lits, &mut pv) {
                deleted = true;
                self.stats.condensed += 1;
            }
        }
        let mut n = if deleted { renumber(st, &mut lits, &mut pv) } else { n0 };
        if lits.is_empty() {
            self.empty(st, pv, &deps);
            return;
        }
        let weight = clause_weight(st, &lits);
        if weight > self.opts.max_weight || too_large(st, &lits, self.dag) {
            self.stats.heavy += 1;
            return;
        }
        // with `lrs`, a clause that will not be given in time costs no
        // subsumption test (it is seen before subsumption resolution)
        if self.queues.limited() && self.beyond(st, &lits, n, &pv) {
            self.stats.limited += 1;
            return;
        }
        // forward subsumption
        let t0 = Instant::now();
        for &(a, s) in &lits {
            *self.queries.entry((st.atoms[a as usize].pred, s)).or_insert(0) += 1;
        }
        let (mask, fv) = (clause_mask(st, &lits), features(st, &lits));
        let subsumed = self.forward_subsumed(st, &lits, weight, mask, &fv, under);
        self.stats.us_subsume += t0.elapsed().as_micros() as u64;
        if subsumed {
            self.stats.subsumed += 1;
            return;
        }
        // forward subsumption resolution: a literal that an active clause
        // resolves away goes, and that clause is a premise; after forward
        // subsumption, as a clause not subsumed has no part subsumed
        if self.opts.fsr {
            let t0 = Instant::now();
            let mut cut = false;
            while let Some((k, m)) = self.resolved_literal(st, &lits, under) {
                lits.remove(k);
                pv.push(m);
                cut = true;
                self.stats.resolved_lits += 1;
            }
            if cut {
                n = renumber(st, &mut lits, &mut pv);
            }
            self.stats.us_subsume += t0.elapsed().as_micros() as u64;
        }
        // subsumption demodulation: an active clause `l = r | C` whose `C`
        // lies in the clause at some values rewrites `l` to `r` there in
        // another literal, and is a premise; the rewritten clause is
        // simplified in its turn
        if self.opts.fsd
            && self.fsd_chain < fsd::FSD_CHAIN
            && let Some((new, m)) = self.subsumption_demodulated(st, &lits, under)
        {
            self.stats.fsd += 1;
            pv.push(m);
            self.fsd_chain += 1;
            self.derive(st, new, pv, n);
            self.fsd_chain -= 1;
            return;
        }
        // global subsumption: the literals that the made clauses, variables
        // read as constants, show unnecessary go, and the clauses used are
        // premises at the values of their own variables, as the clause's
        if self.opts.gs
            && let Some(g) = &mut self.ground
        {
            let t0 = Instant::now();
            self.stats.global_tries += 1;
            let cut = g.shorten(&lits, GS_BUDGET, GS_CONE);
            self.stats.us_global += t0.elapsed().as_micros() as u64;
            if let Some(cut) = cut {
                for &p in &cut.cone {
                    let vals = self.identity(st, p);
                    pv.push((p, vals));
                }
                self.stats.global_cut += lits.len() - cut.keep.len();
                lits = cut.keep.iter().map(|&k| lits[k]).collect();
                // no active clause subsumes a part of a clause it does not
                // subsume: no second test
                n = renumber(st, &mut lits, &mut pv);
                if lits.is_empty() {
                    self.empty(st, pv, &deps);
                    return;
                }
            }
        }
        let guesses = pv.iter().map(|p| self.clauses[p.0 as usize].guesses).max().unwrap_or(0);
        let guesses = guesses + self.guess as u32;
        let depth = pv.iter().map(|p| self.clauses[p.0 as usize].depth).max().unwrap_or(0) + 1;
        let goal = pv.iter().any(|p| self.clauses[p.0 as usize].goal);
        let level = pv.iter().map(|p| self.clauses[p.0 as usize].level).min().unwrap_or(0);
        debug_assert!(self.deps_of(&pv) == deps, "simplifiers depend on no other parts");
        let id = self.push(
            st,
            lits,
            n,
            Origin::Derived { prem: pv.into_boxed_slice() },
            Box::new([]),
            Box::new([]),
            None,
        );
        self.clauses[id as usize].guesses = guesses;
        self.clauses[id as usize].depth = depth;
        self.clauses[id as usize].goal = goal;
        self.clauses[id as usize].level = level;
        self.depend(id, deps);
        if self.preprocessing {
            self.inputs_left.push_back(id);
        } else {
            if self.opts.kdel && self.clauses[id as usize].lits.len() == 1 {
                self.keep_unit(st, id);
            }
            self.enqueue(st, id, GUESS_COST * guesses);
        }
        self.stats.kept += 1;
    }

    /// With `kdel`: unit clause `c`, which waits, may delete literals of new
    /// clauses.
    fn keep_unit(&mut self, st: &Store, c: u32) {
        let (a, s) = self.clauses[c as usize].lits[0];
        let info = &st.atoms[a as usize];
        self.kept_units.entry((info.pred, s)).or_insert_with(PDTree::new).insert(st, &info.args, c);
    }

    /// With `kdel`, when no active unit clause deletes the literal of atom
    /// `a`: a unit clause of sign `s` that waits, whose atom generalizes
    /// `a`, and the values of its variables. It must be neither given nor
    /// deleted, and with `avatar` it must depend on no part outside `under`
    /// (`usable`), as an active one. It is made first if it is not yet, so
    /// that it is a premise as an active one is: its own premises are made,
    /// and a made clause is never freed (`drop_worst`).
    fn kept_unit_match(
        &mut self,
        st: &mut Store,
        a: AtomId,
        s: bool,
        under: Option<&[u32]>,
    ) -> Option<Premise> {
        let (pred, args) = (st.atoms[a as usize].pred, st.atoms[a as usize].args.clone());
        let mut u = self.kept_unit_args(st, pred, &args, s, under);
        if u.is_none()
            && let Some([x, y]) = self.sides(st, a)
        {
            u = self.kept_unit_args(st, pred, &[y, x], s, under);
        }
        let u = u?;
        let bot = self.bot;
        let vals = self.mbind.iter().map(|b| b.unwrap_or(bot)).collect();
        if self.clauses[u as usize].just.is_none() {
            let t0 = Instant::now();
            self.make(st, u);
            self.stats.us_make += t0.elapsed().as_micros() as u64;
            self.stats.kept_made += 1;
        }
        self.stats.kept_deleted += 1;
        Some((u, vals))
    }

    /// A unit clause of `kept_units` that `kept_unit_match` may use, of
    /// predicate `pred` and sign `s`, whose arguments match onto `args`;
    /// the values of its variables are left in `mbind`.
    fn kept_unit_args(
        &mut self,
        st: &Store,
        pred: SymId,
        args: &[TermId],
        s: bool,
        under: Option<&[u32]>,
    ) -> Option<u32> {
        let tree = self.kept_units.get_mut(&(pred, s))?;
        let (clauses, mbind, mtrail) = (&self.clauses, &mut self.mbind, &mut self.mtrail);
        let mut hit = None;
        tree.any_generalization(st, args, &mut |d| {
            let x = &clauses[d as usize];
            if x.active || x.dead || !usable(x, under) {
                return false;
            }
            mbind.clear();
            mbind.resize(x.nvars as usize, None);
            mtrail.clear();
            let atom = &st.atoms[x.lits[0].0 as usize];
            let found = atom.args.iter().zip(args).all(|(&p, &t)| match_term(st, p, t, mbind, mtrail));
            if found {
                hit = Some(d);
            }
            found
        });
        hit
    }

    /// An active unit clause of sign `s` whose atom generalizes `a`, and
    /// the values of its variables; with `avatar`, one that may simplify a
    /// clause that depends on the parts `under` (`usable`).
    fn unit_match(
        &mut self,
        st: &Store,
        a: AtomId,
        s: bool,
        under: Option<&[u32]>,
    ) -> Option<(u32, Box<[TermId]>)> {
        let pred = st.atoms[a as usize].pred;
        let found = self.unit_match_args(st, pred, &st.atoms[a as usize].args, s, under);
        match self.sides(st, a) {
            Some([x, y]) if found.is_none() => self.unit_match_args(st, pred, &[y, x], s, under),
            _ => found,
        }
    }

    fn unit_match_args(
        &mut self,
        st: &Store,
        pred: SymId,
        args: &[TermId],
        s: bool,
        under: Option<&[u32]>,
    ) -> Option<(u32, Box<[TermId]>)> {
        let dt = self.units.get_mut(&(pred, s))?;
        self.cand.clear();
        dt.generalizations(st, args, &mut self.cand);
        for &uc in &self.cand {
            let x = &self.clauses[uc as usize];
            if !usable(x, under) {
                continue;
            }
            self.mbind.clear();
            self.mbind.resize(x.nvars as usize, None);
            self.mtrail.clear();
            let atom = &st.atoms[x.lits[0].0 as usize];
            let (mbind, mtrail) = (&mut self.mbind, &mut self.mtrail);
            if atom.args.iter().zip(args).all(|(&p, &t)| match_term(st, p, t, mbind, mtrail)) {
                let bot = self.bot;
                return Some((uc, self.mbind.iter().map(|b| b.unwrap_or(bot)).collect()));
            }
        }
        None
    }

    /// The empty clause from the premises at their values (variables
    /// standing for `bot`): the refutation's pairs. If the search for the
    /// equality lemmas of one of its steps stops, there is none: the
    /// search goes on as if the empty clause had not been derived.
    fn refute(&mut self, st: &mut Store, pv: Vec<(u32, Box<[TermId]>)>) {
        let bot = self.bot;
        let env = |_: u32| Some(bot);
        let mut pairs = self.bot_pairs(st, &pv);
        let roots: Vec<u32> = pv.iter().map(|&(p, _)| p).collect();
        let mut lemmas = match self.step_lemmas(st, &[], &pv, &env) {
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

    /// The pairs that give the premises `pv` at their values, the
    /// variables left in them at `bot`, from their own terms.
    fn bot_pairs(&self, st: &mut Store, pv: &[Premise]) -> Vec<Pair> {
        let bot = self.bot;
        let env = |_: u32| Some(bot);
        let mut memo = FxHashMap::default();
        let mut pairs = Vec::new();
        for (p, vals) in pv {
            let x = &self.clauses[*p as usize];
            let mut m: FxHashMap<u32, TermId> = FxHashMap::default();
            for (j, &t) in vals.iter().enumerate() {
                m.insert(x.ids[j], st.subst_term(t, &env, &mut memo));
            }
            pairs.extend(chain(st, &x.own, &m));
        }
        pairs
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

    /// The pairs of the clauses that `roots` depend on, `roots` included;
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
        while let Some(c) = todo.pop() {
            if !seen.insert(c) {
                continue;
            }
            let x = &self.clauses[c as usize];
            if let Some(j) = &x.just {
                out.extend(j.iter().copied());
            }
            if let Origin::Derived { prem } = &x.origin {
                todo.extend(prem.iter().map(|&(p, _)| p));
                if self.eq.is_some() {
                    let vals = closed_values(st, &x.own);
                    let bot = self.bot;
                    let env = |w: u32| Some(vals.get(w as usize).copied().unwrap_or(bot));
                    lemmas.extend(self.step_lemmas(st, &x.lits, prem, &env)?);
                }
            }
        }
        self.stats.proof_clauses = seen.len();
        self.proof = seen.into_iter().collect();
        self.proof.sort_unstable();
        Ok(out)
    }

    /// Make clause `g`: its own epsilon terms, and the pairs that justify
    /// it there.
    fn make(&mut self, st: &mut Store, g: u32) {
        if self.clauses[g as usize].just.is_some() {
            return;
        }
        let n = self.clauses[g as usize].nvars;
        let mut form = clause_form(st, &self.clauses[g as usize].lits);
        if !self.defs.is_empty() {
            form = expand_defs(st, &self.defs, form, &mut FxHashMap::default());
        }
        let own = own_terms(st, form, n);
        self.stats.lemma_terms += own.len();
        // the closed values of its variables
        let vals = closed_values(st, &own);
        let bot = self.bot;
        let env = |w: u32| Some(vals.get(w as usize).copied().unwrap_or(bot));
        let mut memo = FxHashMap::default();
        let mut pairs = Vec::new();
        if let Origin::Derived { prem } = &self.clauses[g as usize].origin {
            for (p, pv) in prem.iter() {
                let x = &self.clauses[*p as usize];
                let mut m: FxHashMap<u32, TermId> = FxHashMap::default();
                for (j, &t) in pv.iter().enumerate() {
                    m.insert(x.ids[j], st.subst_term(t, &env, &mut memo));
                }
                pairs.extend(chain(st, &x.own, &m));
            }
        }
        let x = &mut self.clauses[g as usize];
        x.ids = (0..n).collect();
        x.own = own.into_boxed_slice();
        x.just = Some(pairs.into_boxed_slice());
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

    /// `etr` deletes the clauses valid in logic with equality, with a
    /// negative equation, and a positive one or a predicate of both signs.
    #[test]
    fn valid_clauses_with_equality() {
        let mut st = Store::new();
        let eq = st.sym("=", 2, true);
        let (f, p) = (st.sym("f", 1, false), st.sym("p", 1, true));
        let [a, b, c] = ["a", "b", "c"].map(|n| {
            let s = st.sym(n, 0, false);
            st.app(s, vec![])
        });
        let (fa, fb, fc) = (st.app(f, vec![a]), st.app(f, vec![b]), st.app(f, vec![c]));
        let (ab, fab, fac) = (st.atom(eq, vec![a, b]), st.atom(eq, vec![fa, fb]), st.atom(eq, vec![fa, fc]));
        let (pa, pb) = (st.atom(p, vec![a]), st.atom(p, vec![b]));
        assert!(valid_with_equality(&st, eq, &[(ab, false), (fab, true)]));
        assert!(valid_with_equality(&st, eq, &[(pa, true), (ab, false), (pb, false)]));
        assert!(!valid_with_equality(&st, eq, &[(ab, false), (fac, true)]));
        assert!(!valid_with_equality(&st, eq, &[(ab, true), (fab, false)]));
        assert!(!valid_with_equality(&st, eq, &[(ab, false), (pb, false)]));
    }

    /// The clauses `r(t_0)`, `~r(t_i) | r(t_i+1)` for `i < n` and
    /// `~r(t_n)`, each `t_i` a constant under `depth` times `g`, and
    /// `f(b) = c`, which makes equality native: unit propagation refutes
    /// them, through every clause but the equation.
    fn chain_problem(st: &mut Store, n: usize, depth: usize) -> Problem {
        let t = |i: usize| {
            (0..depth).fold(PTerm::App(format!("e{i}"), vec![]), |t, _| PTerm::App("g".into(), vec![t]))
        };
        let r = |i: usize, s: bool| {
            let a = PForm::Atom("r".into(), vec![t(i)]);
            if s { a } else { PForm::Not(Box::new(a)) }
        };
        let mut forms = vec![r(0, true), r(n, false)];
        forms.extend((0..n).map(|i| PForm::Or(vec![r(i, false), r(i + 1, true)])));
        let [b, c] = ["b", "c"].map(|x| PTerm::App(x.into(), vec![]));
        forms.push(PForm::Eq(PTerm::App("f".into(), vec![b]), c));
        Problem::of_clauses(st, forms)
    }

    /// The search for the equality lemmas of a refutation found before the
    /// search heeds the deadline: with `gs`, unit propagation refutes the
    /// input at once, and the lemmas of that refutation are not found once
    /// the deadline is past (a search past 16 384 units of work reads the
    /// clock). The search, which `nores` keeps from refuting the input
    /// again, then runs out of clauses: out of time, not saturated.
    #[test]
    fn the_preprocessing_stops_at_the_deadline() {
        let mut st = Store::new();
        let problem = chain_problem(&mut st, 60, 20);
        let lifted = problem.lift(&mut st).unwrap();
        let config = Config { deadline: None, certify: false, minimize: false, trace: false, cax: false };
        let r = Refutation::new(&mut st, &problem, &config);
        let using = problem.using(r.st, false, false, false, Selection::default());
        let mut o = Options::default();
        assert!(o.set("gs") && o.set("nores"));
        let eres = Eres::new(r.st, &lifted, r.bot, o, &using, None);
        assert!(eres.refuted.is_some() && eres.stats.lemma_stops == 0);
        let mut eres = Eres::new(r.st, &lifted, r.bot, o, &using, Some(Instant::now()));
        assert!(eres.refuted.is_none() && eres.stats.lemma_stops == 1);
        let later = Instant::now() + Duration::from_secs(60);
        assert!(matches!(eres.saturate(r.st, later), Status::Running));
        assert!(eres.stats.given > 0 && eres.pick().is_none());
    }
}
