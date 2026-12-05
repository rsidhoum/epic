# epic — a SAT-based prover for the epsilon calculus

`epic` proves first-order problems (TPTP FOF and CNF; equality through its
axioms, see below), and recognizes some satisfiable function-free ones, by
translating them into **quantifier-free epsilon formulas** and searching for
the **critical instances** that make them propositionally unsatisfiable. The
input may also contain epsilon terms directly, written with the TPTP choice
binder `@+[X] : phi`. Every proof is printed as a TSTP derivation from the
problem's formulas, through critical formulas `A(t) => A(eps x. A)`, to a
propositional refutation re-checked by an independent unit-propagation
checker.

It is written from scratch in Rust. The only dependency besides a hash map is
the CaDiCaL SAT solver, used through the `cadical` crate.

```
cargo build --release
target/release/epic -t 60 problem.p
```

## The method

**Translation.** `exists x. A` becomes `A[x := eps x. A]`, and `forall x. A`
becomes `A[x := eps x. ~A]`, inside out. An epsilon term is stored through
its canonical *type*: the distinct maximal subterms without `x` become
parameters `X1..Xn`, and `x` becomes `X0`. So the term is an ordinary
application `eps_k(s1,..,sn)`, alpha-equivalent terms are the same object,
and substitution needs no renaming (`src/store.rs`). Polarity is tracked:
a quantifier of existential force yields a Skolem-like term that never needs
critical instances.

**Search** (`src/search.rs`). The refutation set and the critical instances
found so far are encoded incrementally into CaDiCaL (Plaisted–Greenbaum
encoding, `src/cnf.rs`). Given a model M, an epsilon term `e = eps x. A` is
*active* when `A(e)` is false in M: then M relies on `forall x. ~A(x)`.
Each such term heads a *schema*: the atoms of `A`, where `x` and the nested
epsilon terms of the same quantifier block become variables. *Instances* of
a schema are substitutions that may keep variables. Each one is added to the
SAT problem as its grounding: a chain of critical formulas, one per
variable, each replaced by its value. Whether a nested term acts as a
variable or as a witness depends on M (the *variants* of an instance).

For every instance of an active schema we select literals that justify its
matrix in M, and likewise for the input formulas and the bodies of inactive
terms. Two selected literals of opposite sign that unify are a *conflict*,
which asks for a more specific instance. This is the Inst-Gen idea, with
epsilon terms in the role of Skolem terms and critical formulas in the role
of ground clauses.

Which literals unify is computed once per literal, through a fingerprint
index (`src/index.rs`). Newly selected literals wait in a queue and are
expanded into pending conflicts only when the pool runs low; a pending
conflict becomes an instance only when it is taken. Each round takes a
batch from the pool, alternating the cheapest and the oldest; the batch
starts at 16 and doubles every round, up to `--batch`.

The order in which queued literals are expanded matters more than it
seems, and no order wins everywhere. So there are two Inst-Gen strategies:
`fifo` expands literals in the order they were selected, `cost` alternates
the cheapest and the oldest.

**Lemmas from conflicts** (`--learn N`, off by default; `learn` in
`src/search.rs`). A conflict can also teach a lemma, as one teaches a
clause in CDCL. One instance selects `P = v` and the other `P = ~v`, at
atoms that unify. Under the unifier, the non-clausal resolvent
`Ma[P := ~v] | Mb[P := v]` of their matrices (Murray's rule, on whole
formulas) holds for all values of its variables: where the atom is `~v`
the first disjunct is `Ma`, elsewhere the second is `Mb`. The lemma gets
epsilon terms of its own, outer variables first, as a derived clause does
with `--lemma-terms`, and its root term heads a block like an input
formula's. Nothing is asserted. The critical formulas from the two roots
to the lemma's own terms make its matrix true there, and so the lemma
active, whenever the two roots are active. Each instance of the lemma is
then one chain from its terms, and no longer carries `P`. Lemmas come
from the instances themselves, not from their variants (a witness that a
variant puts back stays a variable), at most 32 a round, of at most N atom
occurrences, and never about an epsilon term of universal force. Without
that rule, on `examples/epr-sat.p` each lemma about a witness (`eps3(d)`,
then `eps3(eps3(d))`, ...) led to the next: `fifo` learned 2,262 lemmas
and built 192,188 terms in 5 s, where without lemmas it gives up at once.
On satisfiable problems with equality the learning still goes on to the
time limit (`epr-countersat-eq.p`, from N = 3), as resolution on the
equality axioms does not end.

Measured at 5 s, one strategy, on the 300 random problems: the 37 that
`res` or `sos` proves and neither `fifo` nor `cost` does, and the 63 that
`fifo` proves. `fifo --learn 4` proves 2 of the 37: LCL893+1 in 0.8 s
(checked; 4 of the 33 critical formulas of its core are of lemma terms;
`sos` takes 11 ms) and CAT003-1, past the limit and unchecked. It keeps 62
of the 63 (MGT055-1, at 4.8 s without lemmas, times out). Lemmas reach the
core on 14 of them, and the median time grows by a quarter (21 twice as
slow, 2 twice as fast). With N = 2 it proves none of the 37 and loses 3 of
the 63, which took 0.26–1.6 s. On LCL017-1 (condensed detachment) the
lemmas are long, run backward from the goal, and some are only about the
grounding constant. An Inst-Gen conflict is a pair of literals that unify,
not a contradiction, so learning from every conflict is resolution in the
order the model happens to offer. `res` needs 749 given clauses and
320,000 generated ones for LCL017-1, more than 32 lemmas a round can
match.

**Epsilon resolution on unit lemmas** (`unit`, `src/unit.rs`). A search
whose objects are quantifier-free formulas with epsilon terms, and whose
proof is made as it goes. A *fact* is a literal `L(y1..yn)` whose
variables are shorthand for its own epsilon terms: it stands for the
closed formula `L(e1..en)`, where `e1 = eps y1. ~(! [y2..yn] : L)`, ...
are the terms of `! [y1..yn] : L` as the translation makes them, and
`L(e)` gives any instance `L(t)` by one chain of critical formulas. The
rules are the input formulas, lifted (their epsilon terms of universal
force read as variables) and put in clausal form by distribution, without
definitions, so that every clause follows propositionally from its
formula at the same values. A unit-resulting step takes a rule clause and
facts that contradict all of its literals but one, under a most general
unifier, and gives the remaining literal as a new fact. A fact's
justification is the list of critical formulas that instantiate the rule
and each premise at the unifier, the fact's variables set to its epsilon
terms (the other variables to the grounding constant): from those, `L(e)`
follows propositionally. A refutation is a rule clause with every literal
contradicted, or two facts that clash; its critical formulas, with those
of every fact it depends on, go to the SAT solver, which refutes the input
with them. The search never reads a fact's epsilon terms, so they and the
justifications are made only for the facts a refutation depends on,
premises first (GEO255+3 with `unit:neg`: 2 lemma terms instead of 2036;
LCL191-1 with `unit:v5`, 16434 given facts: proved in 7.4 s in the
preset, where it was not in 19 s alone before). The derived facts are not in the certificate: it is, as for
every strategy, the input formulas and critical formulas. The search is
the given-clause loop of hyperresolution on unit facts: the lightest fact
first, one oldest fact every `--unit-ratio` picks (4), facts heavier than
`--unit-weight` (64) dropped, forward subsumption (below), back
subsumption, and positive facts only unless `--unit-neg`. It is complete for Horn problems (they are unit
refutable) and gives up on others: `nonunit.p` (two-literal clauses, no
unit) has no step. On the 272 of the 1522 equality-free rating-0 TPTP
theorems that `fifo` and `cost` miss at 10 s, `unit` alone proves 178 at
10 s, 138 of them among the 161 condensed-detachment problems. LCL002-1
in 4.0 s (3039 given facts, 2.8 million generated, 55 in the proof),
LCL017-1 1.9 s, LCL085-1 3.0 s (481 critical formulas in the proof, which
`tools/check-proof.py` accepts), LCL389-1 2.1 s. Vampire 5.0.1
`--mode casc` at 10 s on the same laptop times out on LCL002-1, LCL085-1,
LCL099-1 and LCL389-1 (in these runs 33 to 35 of its strategy runs per
problem end with SIGSEGV). Before the discrimination tree, forward
subsumption retrieved candidates by fingerprint (unifiable, a superset) and
took half the time; LCL017-1 then took 6.9 s. A derived fact is now kept
as a recipe (the rule, the literal it yields and the premises) and built
only when picked: of the 8.9 million facts LCL374-1 derives, 22000 are
built. A new fact that is a variant of an active one is dropped by a hash
of it up to the names of its variables (5.4 million on LCL374-1). The
others wait as recipes; when one is picked, before it is built, forward
subsumption asks a perfect discrimination tree (`src/pdtree.rs`: a
variable of a stored fact keeps its identity, a repeated one must meet
equal subterms, so every fact found generalizes the new one) and stops at
the first. Checking when picked instead of when derived took the check
out of the inner loop (LCL005-1 with `unit:v5`: 4373 picks against 2.4
million derived facts; 2.7 s to 1.6 s alone). A pick dropped as subsumed
does not count toward the ratio of oldest facts, which changes the search
slightly. The same tree finds the active facts that a new active fact
subsumes, to retire them: a variable of the query skips one stored term
(its keys kept on a stack) and a repeated one must meet the same keys
again. Before, every active fact whose fingerprint was unifiable was
matched in turn: 60% of the time on LCL191-1 (`unit:v5`), for 46 facts
retired in 16602 activations; now 2.9 s to 0.8 s, the same search.
Variants of facts still waiting are kept:
a fact derived in several ways waits in the queues several times, and
dropping those copies changed the search for the worse (LCL374-1 no longer
proved in 30 s). Against `2022e75` (`unit:w32:r8` alone, 30 s): LCL019-1
from 15.5 s to 1.5 s, LCL005-1 14.9 to 6.3, LCL123-1 8.1 to 1.6, LCL113-1
7.4 to 2.2, and LCL374-1 from a timeout to 7.6 s. With `unit:lazy`, a new
fact is checked for subsumption only when picked, which changes the
search: LCL123-1 in 0.03 s (170 given facts), but neither LCL019-1 nor
LCL374-1 in 30 s. The unifier counts, for each bank of variables, the
bindings that lead into it: a variable of a bank that none leads into
cannot occur in a term of another bank, so binding it needs no occurs check
(in condensed detachment, the rule's result variable meeting the major
premise's consequent). Same search; with a sweep running alongside,
LCL005-1 (`unit:w32:r8`) went from 10.8 s to 7.5 s and LCL374-1 (`unit`)
from 4.8 s to 2.8 s. `unit:vN` drops facts with more than N distinct
variables, as Otter's `max_distinct_vars` in McCune and Wos's experiments
with condensed detachment: `unit:v5` proves LCL005-1 in 5.5 s and LCL374-1
in 2.4 s alone (same conditions), `v3` and `v4` neither.

**Epsilon resolution on clauses** (`eres`, `src/eres.rs`). The same idea
for whole clauses: a clause `C(y1..yn)` stands for `C(e1..en)`, the
epsilon terms of `! [y1..yn] : C`. The input clauses are those of `unit`'s
rules, standing at their input's terms. Binary resolution and factoring
give new clauses; a clause taken as given gets its epsilon terms and the
critical formulas that instantiate its premises at the unifier with its
variables set to them, from which it follows propositionally; the empty
clause's critical formulas, with those of every clause it depends on, go
to the SAT solver. The calculus is ordered resolution with selection: a
clause with negative literals resolves only on the heaviest of them, a
clause without only on its maximal literals in a Knuth-Bendix order
(`src/order.rs`: every symbol weighs 1, precedence by arity then symbol),
and factors on them. Unit deletion: a literal whose complement is an
instance of an active unit clause goes, and the unit is one more premise.
Forward subsumption against every kept clause: a candidate must pass a
filter of feature counts (literals by predicate and sign, symbol
occurrences, hashed into 32 buckets; a subsuming clause has no more in
any), then each of its literals gets the literals of the new clause it
matches alone, and the search binds the most constrained first. The last
eight subsumers are tried first: the new clauses of one given clause are
often subsumed by the same clause (on LCL640+1.005, 544000 of 644000
subsumed clauses fall at the first test, against 18000 in index order).
Against `2022e75` (`eres` alone, 30 s): LCL640+1.005 from 9.2 s to 3.0 s,
GEO255+3 19.6 to 9.9, SYN849-1 2.5 to 1.2. The candidates come from two
indexes. A new clause of at most six literals asks perfect
discrimination trees that hold every kept clause under two of its
literals at once (their argument lists one after the other; a unit clause
under its literal): a unit or two-literal clause found there subsumes it
with no matching left, and a longer one, filed under its two heaviest
literals, has two literals that match two of the new clause's under one
substitution before it is matched whole. A longer new clause asks a
discrimination tree of every kept clause by its heaviest literal, since
the pairs grow as the square of the length: with pairs at every length,
LCL640+1.005 (new clauses of five literals or more) took 5.4 s instead of
2.7 s. Before, every new clause asked the tree by one literal. On
LCL376-1 (`eres:nosel`), that tree gave 510 candidates per new clause of
three literals or more, 42 million in all, of which 4.9 million matched
literal by literal and 44773 subsumed; with pairs, 1.5 million tests in
all, and the run takes 1.3 s instead of 2.6 s, the same search. Both
trees keep the keys of a path down to its next branching point in one
node, not one node per key: with that, SYN603-1 (`eres`, 932666 kept
clauses) needs 1.0 GB instead of 1.9 GB and 2.4 s instead of 3.3 s (the
pair trees alone, uncompressed, had taken it to 3.6 GB). On the 327
targets that `eres` or `eres:nosel` proved first in the preset, and 12 of
the misses, each alone (10 s, 4 runs at a time) makes the same search on
every problem that both builds prove (316 for each), 11% and 9% faster in
all; `eres:nosel` also proves LCL686+1.020 (5.9 s, a timeout before). In
the preset, on the 97 hard targets: the same 82, LCL376-1 in 3.4 s
instead of 6.8 s.
The loop picks as `res`:
input clauses first, then in nine picks the oldest once, the lightest
negative clause four times and the lightest other clause four times;
clauses heavier than `--eres-weight` (1000) are dropped. On the 96 of the
1522 equality-free rating-0 TPTP theorems that `fifo`, `cost` and `unit`
together miss at 10 s, `eres` alone proves 54 at 10 s: the 35 modal QBF
translations (SYN819-1 to SYN900-1, clauses of 24 to 44 literals and up to
20 variables), 10 of the 12 GEO FOF problems, 4 of the 6 LCL FOF ones,
and MSC, NUM, SET. Without the order on clauses without negative literals,
`res` times out on SYN834-1 (21722 given clauses); with it, 0.6 s (1008).
Unit deletion took `eres` on SYN849-1 from 11099 given clauses (9.5 s)
to 1923 (2.8 s, 1.6 s of it certifying the proof). The proof of GEO209+3
(18 critical formulas) passes `tools/check-proof.py`. With `eres:nosel`
there is no literal selection: every clause infers on its maximal
literals, which on Horn rules whose head is the largest literal chains
backward from the goal; it proves the five PLA planning problems among
those misses in 3 to 7 ms (forward, the states multiply). An input whose
clausal form by distribution has more than 256 clauses is put in clausal
form with definitions, as for `res`: an atom `$defN(vars)` names a
subformula, and a clause with one stands for the clause with it expanded,
so its epsilon terms and critical formulas never mention it (the
definition clauses expand to tautologies). LCL636+1.005, one formula of
719 atoms, is then proved in 0.3 s.

Every strategy of `--strategies` may carry settings of its own, which
override the global ones: `unit:neg:size:w48:r8` (`neg`, `size`, `wN`, `rN`
as `--unit-neg`, `--unit-size`, `--unit-weight`, `--unit-ratio`; `vN` at
most N distinct variables per fact), `eres:w500:nosel`. Different `unit` settings prove different
condensed-detachment problems: of the 30 that the portfolio and `eres`
miss at 10 s, `unit` alone proves LCL003, 024, 116, 166; `unit:neg`
LCL024, 113, 123, 224, 225; `unit:w48:r8` LCL003, 021, 114, 116, 127, 166;
`unit:size` (facts by derivation size, then weight) LCL024 and 042.
`--strategies epsilon` runs the strategies whose proofs are found with
epsilon terms alone, none of them read back from a resolution refutation:
`fifo`, `cost`, `eres`, `eres:nosel`, `unit:w32:r8`, `unit:neg`,
`unit:r16` and `unit:v5`, each on a thread of its own (`unit:v5` took the
place of `unit:size`, which alone proves none of the 97 hardest targets
that no other strategy proves faster; results below). Once one of them
has a refutation, the others print no answer of their own while it is
certified (the first answer printed used to be a timeout of another
strategy).

**Resolution refutations as critical formulas** (`src/resolution.rs`).
Resolution can find the critical instances too. `res` and `sos` are
ordinary resolution provers: the SAT solver takes no part until resolution
finds the empty clause, and the whole refutation is then read back at once
(only `mix` couples the two searches, below). The refutation set is clausified a second time with
the variables of universal force left free (`translate::lift`): a clause
variable stands for an epsilon term `eps x. ~A`, and the epsilon terms of
existential force play the part of Skolem terms. A resolution refutation of
these clauses fixes ground values for the variables of the input clauses it
uses. Each value `t` of a variable that stands for `e` is the witness of the
critical formula `A(t) => A(e)`, outer variables first, so the refutation
turns into critical formulas, which the SAT solver checks like any others,
and the proof is made of critical formulas whichever strategy finds it. Two
strategies work this way:

- `res`: positive resolution with selection (a clause with negative
  literals resolves only on its heaviest one), and positive hyperresolution
  when every clause is Horn. It works forward from the axioms.
- `sos`: binary resolution and factoring with a *set of support*, the
  clauses of the negated conjecture: every inference has a parent that
  descends from the goal. It works backward, and is skipped when there is
  no conjecture.
- `mix`: `fifo` and `res` in one search that share
  the SAT solver. The two alternate. Each resolution slice gets as much work
  as the last model round did, measured in counted operations and not in
  time, so a run does not depend on the machine's load: up to the time
  limit, the same problem gives the same search. (Resolution work: generated
  clauses, subsumption and unit tests, unification attempts, and one per
  128 literal matches a subsumption test backtracks through. Model work:
  items visited when the literals are selected, SAT variables per solver
  call, a quarter of the scans, unifications and instances, and a
  sixteenth of the match steps of the lemma joins. These weights make work
  per millisecond the most even across 165 sample problems, and 195 and
  183 more for the two step counts. 3/2 units of resolution per unit of
  model work give the two about equal time on the median problem; a slice
  is at least 10000 units, about 10 ms.) Without the step counts, a
  subsumption test on SYN917+1 (423 matches) counted as little as one that
  fails at once, and every lemma scan bought up to 150000 units of
  resolution: `mix` took 1.5–3 s on problems `fifo` alone proves in 10–300
  ms, and the default portfolio on one core lost 19 problems at 5 s that
  it had proved before. With them it proves 12 of the 19 (4 without), and
  the same number as without on two other samples (236 of 300, 213 of
  268); `mix` alone, 5 s, is even (+5 −4 of 629). A unit clause that
  `res` derives is a lemma. When a ground atom of the SAT problem matches a lemma and the model
  makes the lemma false there, the lemma's critical formulas at that instance
  go to the solver, at most 256 a round. So resolution's lemmas correct the
  model, and the model chooses which instances of them matter. With
  `--lemma-lits N`, derived clauses of up to N literals are lemmas too: an
  instance whose literals are all atoms of the SAT problem, all false in
  the model, is found by a join over the literals. Unit lemmas are scanned
  first; the longer ones only when the units give nothing, and their
  instances do not replace the round's batch. On a sample of 387 problems
  (5 s), with the slices still timed, N = 2, 3 and 5 solved between 259 and
  264, against 264 for units alone. With work slices, N = 3 changes the
  search on about 100 of them and gains PLA031-1.004 and SYN457-1, both
  near the limit, with no loss. Too little to change the default, which is
  1. With `--mix-hints N`, the model also steers resolution: every round,
  waiting derived clauses that the model makes false (found by the same
  join, under its own budget) go to a queue of their own, lightest first,
  and one given clause in N comes from it. On the same sample, hints fired
  on 89 problems; there, against a control that scans but never uses the
  hints, they solved the same 61, with a median time ratio of 0.99. The
  scan itself cost 5 problems. Default 0 (off).

  With `--lemma-terms`, a lemma's instance costs one chain instead of the
  expansion of its derivation. The lemma, and each derived clause behind
  it that has none yet, gets epsilon terms of its own, as a step of a
  proof with lemmas does (`! [X1..Xn] : C`, outer variables first). Once,
  the critical formulas from which it follows at those terms go to the
  solver: a chain per parent, from the parent's own terms (an input
  formula's or a lemma's) to the instance the inference used. Then each
  instance of the lemma is one chain from its terms. These critical
  formulas are of terms that are not in the input; a certificate that
  needs them prints and checks them like the others (each from the choice
  axiom of its symbol). Measured by work, which does not depend on the
  load: on LCL017-1 the model needs half the work (13 lemma instances
  against 42 expansions, which also stop at 10,000 input instances), but
  the proof still comes from resolution; on LCL3xx+2 nothing changes; with
  `--lemma-lits 3` it costs much more work on NLP011+1 (74.5M units of
  resolution against 2.7M, with 1321 lemma critical formulas in the
  certificate) and much less on PUZ035-7 (1.1M against 13.2M). On the
  300-problem sample (5 s) `mix` proves 88 without and 90 with (units
  only), 88 and 86 with `--lemma-lits 3`, but the two gains take the same
  work either way: the machine was loaded. No gain, so it is off by
  default; `examples/lattice-lemma.p` uses it.

Both keep Prover9's given-clause discipline: the input clauses first, then
in every nine picks the oldest clause once, the lightest negative clause
four times and the lightest other clause four times. Derived clauses
heavier than 100 symbols are dropped, the waiting set holds at most 20000
clauses (a lighter newcomer displaces the heaviest), and a new unit clause
that unifies with a complementary unit closes the refutation at once.
Forward subsumption and unit deletion find their candidates in
discrimination trees (`src/dtree.rs`). Parent substitutions are kept as the
unifier's bindings and turned into terms only for clauses of the final
refutation.

**Inst-Gen on the clauses** (`src/ground.rs`, strategy `epr`). When every
argument of every atom of the lifted clauses is a variable or a ground term
(the problem is in EPR, or near it: ground terms act as constants), epic
also runs Inst-Gen (Ganzinger and Korovin) on the clauses themselves. An
instance is an input clause under a substitution, and the SAT solver gets
its ground instance with every variable replaced by one constant, the first
of the problem. Each instance selects a literal that the model makes true;
two selected literals of opposite signs that unify are a conflict, and
their most general unifier gives the two instances to add. When the
instances become unsatisfiable, those of the unsatisfiable core, grounded
the same way, turn into critical formulas exactly as a resolution
refutation's ground instances do, and the main solver and the checker take
them from there. When no conflict is left, the clauses are satisfiable:
every instance selects a literal true in a model of the grounded
instances, and every conflict between selected literals has its instances
made, which is Inst-Gen's saturation (Ganzinger and Korovin). The clauses
are the clausal form of the problem, with Skolem constants for the
epsilon terms of existential force, so epic answers **Satisfiable**
(**CounterSatisfiable** when there is a conjecture), without printing the
model. Not on raw epsilon input, where the clauses do not carry all that
the input's own epsilon terms ask of a model, nor on a problem with
numbers and equality (TPTP interprets numbers, so `1 != 2` is implicit,
and arithmetic is out of scope here). `epr` alone, 5 s, one core: of
TPTP's 2560 Satisfiable and CounterSatisfiable FOF and CNF problems it
runs on the 429 that are function-free and answers 354 (304 in under 0.1
s); on the 894 unsatisfiable problems of TPTP's EPR and propositional
classes it runs on 664, refutes 484 and never answers Satisfiable (a first
version did, on SYO561+1, for lack of the distinct-object axioms). On the
100 EPS problems of CASC-30 (30 s) it answers 58, all within 4.3 s. The solver prefers false
(CaDiCaL's `phase` 0), so models are near-minimal and clauses mostly
select negative literals: on the 100 EPU problems of CASC-30 (30 s, `epr`
alone) that gives 29 proofs, against 18 with the default. Conflicts are found when a
literal becomes selected: a fingerprint index (sampling, per predicate, the
argument positions where the input clauses have constants, as
`MSC015-1.025`'s are in the last of 25) gives the selected literals it may
unify with, and the new instances wait in a queue, oldest first, with
duplicates dropped. If the queue overflows (a million instances), every
selected literal is looked at again before saturation is claimed. The
model-guided strategies do not do this well: they instantiate the epsilon
formulas, whose witnesses nest, where `epr` keeps every instance flat. A
first try that enumerated ground instances over all the constants blew up
(1.7 million ground atoms on SYN837-1 in 30 s, without a proof).

The strategies run side by side in one process, each on its own copy of
the problem, and the first proof wins. By default they are `mix`, `sos`
and `res`, plus `cost` and then `fifo` when there are cores to spare (at
most five), each on a thread of its own, up to the number of cores. On a
problem whose clauses are function-free, `epr` comes first, on a thread of
its own as well (the check clausifies the problem once more), and where it
shares a thread it gets three times the time of each other strategy. That
is the order of what each adds on TPTP (5 s, each strategy alone): `mix`
solves 2277 problems, `sos` adds 102, `res` 56, `cost` 7 and `fifo` 2.
(`fifo` and `res` are both inside `mix`, so on their own they add little.
`sos` is the one that works backward from the goal.) With `--cores N`,
strategy k runs on thread k mod N; strategies that share a thread take
turns, the one furthest behind its share of the time taking the next step
(`--shares`, equal by default but 3 for `epr`; one core,
`epr,mix,sos,res` with `epr`'s share 1, 3 and 9: CNF_UNS_EPR_NEQ 423, 429
and 423 of 535 at 5 s, CASC-30 EPU 24, 27 and 28 of 100 at 30 s; `epr`
alone 406 and 34). `epr` alone is no substitute for the portfolio on
function-free problems: on the 775 TPTP problems where it runs (5 s, one
core), it proves 641, misses 30 that the portfolio proves (7 of them in
under a second, by `mix` or `res`, most of the rest SYN8xx that `mix`
proves in 1 to 5 s) and gains 9. On problems with function symbols it
stops at once. CASC lets a system use all the cores of its
CPU (eight in CASC-J13). A spot check on the random 300 equality-free
problems of the samples (5 s): the defaults on this 16-thread laptop (five
threads) solve 242, the earlier four strategies on four threads 240, with
no loss. On one core, `mix`, `sos` and `res` interleaved solve 233 and the
earlier four 230 (SYN616-1 lost: `fifo` alone proves it in 0.2 s, `mix`
does not).

If the SAT problem becomes unsatisfiable, the input is refuted. If `epr`
saturates, the problem is satisfiable. If another search runs out of
conflicts, that proves nothing (the weight bound and the selection make it
incomplete): it stops, and the other strategies go on. When every strategy
has stopped, epic answers **GaveUp**; on a problem with function symbols,
it never claims that a formula is not a theorem. (Until 2026-12-04 the
first model-guided search to run out of conflicts ended the whole run with
GaveUp, even while resolution was still working.)

Both run in slices, between the strategies of a thread or, in `mix`, with
the model rounds. A given clause only queues its inferences (factors,
resolvents, hyperresolution nuclei), and they are made one at a time: a
slice stops between two of them when its time or work is up, and the next
one goes on from there. The search for the satellites of a nucleus resumes
the same way. So one given clause with a million partners cannot hold the
thread for seconds or run past the time limit, and the inferences come in
the same order as when a given clause was processed whole (the given and
generated counts of every problem refuted on a 300-problem sample are
unchanged).

**Certification** (`src/check.rs`). A core of the input formulas and
critical instances is extracted with solver assumptions, then made smaller
for up to a second: the core of the core, then without each member that
the refutation can do without. Each critical instance of the core is
rebuilt by the single trusted constructor `Store::critical`, and the core is
re-encoded from scratch. A small CDCL solver proposes lemmas, and a
reverse-unit-propagation checker accepts the refutation only if every lemma
it uses follows by unit propagation. The proof reports whether it was
checked. Certification stops at the deadline, and the proof is then reported
unchecked rather than lost. The lemma solver keeps its variables in a heap
by activity and decides each in its last phase, positive at first: on the
59000 clauses of SYN885-1 it proposes its lemmas in 0.2 s (94 s when each
decision scanned every variable). It is far slower than CaDiCaL on cores
that need many conflicts over many variables. MSC015-1.015, a 15-bit
counter (32767 rule instances, each a chain of 15 critical formulas), took
26 s: the consequent of each critical formula, the antecedent of the next,
was flattened into its literals, so each link needed a case split. The
encoding (`src/cnf.rs`) now writes an implication as one clause over its
two sides' definitions, and asserts a disjunction through its definition,
a unit; unit propagation then follows the chains, and MSC015-1.015 is
certified with no lemma in 1.3 s (CaDiCaL needs no conflict either). With
`--no-certify` the core is still extracted, and the proof is the same.
Without proof output (`--no-proof`) no core is extracted and every
instance goes to the check: on SWV424-1.500 the core took 1.9 s and
making it smaller 1 s more, for no smaller core, and the check 0.2 s.

**Staged cuts** (`--cuts FILE`, `staged` in `src/main.rs`). Some problems
have short proofs only with cuts: the cut-free proofs of Orevkov's formulas
(TPTP SYN986+1, `examples/orevkov.p`) grow as a tower of exponentials. In
the epsilon calculus a cut on `A` becomes the tautology `A -> A` (Baaz and
Lolić, "Epsilon calculus provides shorter cut-free proofs", arXiv
2401.09183): the translation is a function, so both copies of `A` are the
same formula with the same epsilon terms, and the tautology only brings
those terms in. Added to the problem as tautologies, the cut formulas gain
nothing, with any strategy: nothing makes the search use their terms. With
`--cuts`, the file's formulas are proved in order: each from the axioms and
the cuts proved before it, then the problem from the axioms and all the
cuts proved, each stage in its share of the time left; a cut that is not
proved is dropped. A cut is the same propositional formula in every stage,
so what a stage proves is what the later ones assume, and the critical
instances of all the stages together refute the problem itself. They make
one flat proof of it, certified as any other, in which the cuts no longer
occur. Each stage runs on copies of one lean store, which keeps the
problem, the stages' formulas and the terms of the critical instances found
so far, imported from the store of the strategy that found them
(`Store::import_term`). Carrying the winner's whole store from stage to
stage instead made memory compound: on SYN986+1.006 a run reached 10 GB.

With the cuts `L_0`..`L_{k-1}` of Troelstra and Schwichtenberg, where
`L_i = D_i(zero) & ! [X] : (D_i(X) => D_i(succ(X)))`,
`D_0(x) = ! [Y] : ? [Z] : r(Y,x,Z)` and
`D_{i+1}(x) = ! [Y] : (D_i(Y) => ? [Z] : (D_i(Z) & r(Y,x,Z)))`, epic
proves SYN986+1.004 in 2.4 s and SYN986+1.005, of rating 1.00, in 2.7 s,
with 62 critical instances (5 threads, measured on the commit that added
`--cuts`); `tools/check-proof.py` checks every step of the proof of .005
with Vampire. Vampire 5.0.1 (`--mode casc`, 10 s), given the stages as
problems of their own (each `L_i` from the axioms and `L_{i-1}`, each
`C_k` from the axioms and `L_0`..`L_{k-1}`), proves `L_0`..`L_2` but none
of `L_3`..`L_6`, and `C_k` only for k <= 4. On SYN986+1.006 (rating
1.00) epic proves the six cuts `L_0`..`L_5` in 3.5 s, but the last stage,
`C_6` from them, outgrows 5 GB (as a problem of its own it also times out
at 60 s). Chain cuts that split that stage into short steps,
`G_i = ! [X] : (D_i(X) => ? [W_i,...,W_0] : (r(zero,X,W_i) & ... &
r(zero,W_1,W_0)))`, do not help: every stage sees all the cuts before it,
and their large formulas crowd the search, so that `G_5`, and the last
stage of .005 too, outgrow 5 GB.

A cut can therefore name the cuts its stage uses, as the parents of an
`inference` annotation, as in a TSTP derivation:
`fof(g3, lemma, G_3, inference(cut, [], [l2, g2])).` A cut that names
none uses all the cuts before it, and the problem's stage uses the cuts
that no cut names (the ends of the chains), or all of them when no cut
names any (`examples/orevkov-cuts-named.p`). On .005, with `L_i` from
`L_{i-1}` and `G_i` from `L_{i-1}` and `G_{i-1}`, the stages of `G_2` and
`G_3` drop from 0.97 s and 4.3 s to 24 ms and 0.2 s, but `G_4` takes
54 s instead of 11 s, and the problem's stage, from `L_4` and `G_4` only,
times out after 58 s (from all the `L_i`, without the `G_i`, it takes
1.4 s). The obstacle is not the number of premises but the size of
`D_4`: an instance of `L_4` or `G_4` brings in its many inner quantifiers,
and the model's conflicts instantiate them all. Finding the cuts is left
to the user.

## Usage

```
epic [options] FILE
  -t, --time SECONDS    time limit (default 300, 0 = none)
  --batch N             most instances added between two SAT calls (default 2048)
  --age-ratio N         cheapest candidates taken per oldest one (default 1)
  --max-weight N        largest witness term considered (default 400)
  --strategies LIST     strategies run side by side, among fifo, cost, res,
                        sos, mix, epr, unit and eres (default mix,sos,res,
                        then cost and fifo when there are cores to spare: one per
                        core, at most 5; epr first on function-free
                        problems); a strategy may carry settings of its
                        own, which override the global ones:
                        unit:neg:size:w48:r8 (neg, size, wN, rN as
                        --unit-neg, --unit-size, --unit-weight,
                        --unit-ratio; lazy: subsumption only when a fact
                        is picked), eres:w500:nosel (nosel: no literal
                        selection, ordered resolution alone); epsilon
                        stands for the pure epsilon portfolio fifo,cost,
                        eres,eres:nosel,unit:w32:r8,unit:neg,unit:r16,
                        unit:size
  --shares LIST         relative time of each strategy, as 2,1,1,1 (default
                        equal, but 3 for epr in the default portfolio)
  --cores N             threads; strategy k runs on thread k mod N and the
                        strategies of a thread share it (default: one per
                        strategy, at most the cores available)
  --learn N             fifo, cost, mix: learn lemmas from conflicts, the
                        resolvent of the two instances, of at most N atom
                        occurrences (default 0: none)
  --cuts FILE           cut formulas (TPTP, in order, roles ignored): each
                        is proved from the axioms and the cuts before it,
                        then the problem from them all, each stage in its
                        share of the time left; the critical instances of
                        all the stages make one flat proof of the problem,
                        in which the cuts no longer occur. A cut may name
                        the cuts its stage uses, as the parents of an
                        inference() annotation; the problem's stage then
                        uses the cuts that no cut names
  --res-max-weight N    heaviest clause kept by res and sos (default 100)
  --lemma-lits N        mix: longest derived clause used as a lemma (default 1)
  --lemma-terms         mix: a lemma gets epsilon terms of its own, and an
                        instance of it costs one chain of critical
                        formulas from them (default: the expansion of its
                        derivation down to the input formulas)
  --mix-hints N         mix: one given clause in N is one the SAT model
                        makes false (default 0: none)
  --unit-weight N       unit: heaviest fact kept (default 64)
  --unit-ratio N        unit: lightest facts taken per oldest one (default 4)
  --unit-neg            unit: derive negative facts too (default: only
                        positive ones, as hyperresolution)
  --unit-size           unit: take facts by derivation size, then weight
                        (default: by weight)
  --eres-weight N       eres: heaviest clause kept (default 1000)
  --print-tptp          print the problem, includes expanded and fully
                        parenthesized, and stop
  --print-clauses       print the lifted clauses that res and sos start
                        from, in TPTP (epsilon terms as function
                        symbols), and stop
  --tptp-root DIR       where include() files are looked up (also $TPTP)
  --no-certify          do not re-check the propositional refutation
  --no-proof            do not print the proof
  --proof-form F        the form of a proof that comes from resolution
                        (res, sos, mix): flat (default), one propositional
                        step from the input formulas and the critical
                        instances; lemmas, one step per derived clause,
                        at epsilon terms of its own; compact, steps only
                        for the derived clauses where a step costs less
                        than expanding the clause at each of its uses
  -v, --verbose         print statistics
  --trace               print every critical instance as it is added (stderr)
```

Output follows the SZS conventions: `Theorem` / `Unsatisfiable` with a proof,
`Satisfiable` / `CounterSatisfiable` (function-free problems, no model
printed), `GaveUp`, `Timeout`, `Inappropriate` (typed formulas) or
`SyntaxError`. The search aims to stop at 95% of the time limit, and the
answer is printed before the memory of the search is freed (that can take a
few hundred milliseconds), then the process exits. A watchdog thread prints
`Timeout` and exits at the time limit whatever the prover is doing, for
instance during a long translation, which does not watch the clock.

## Proofs

A proof is a TSTP derivation from the problem's formulas to `$false`
(`src/proof.rs`), written to the TPTP guidelines for derivations:

- the problem's formulas that the refutation uses, cited by `file()`, and
  the conjecture, negated (`negate_conjecture`, status `cth`);
- for each epsilon symbol a step relies on, its choice axiom
  `! [X1..Xn] : ((? [X0] : A) => A[X0 := epsK(X1..Xn)])`, the
  Skolemization (`esa`, `new_symbols(skolem,[epsK])`) of the tautology
  `! [X1..Xn] : ? [Y] : ((? [X0] : A) => A[X0 := Y])`;
- definitions `tN(X..) = term` of large terms: nested epsilon terms share
  subterms, and their trees can be exponentially larger than their graphs.
  A term is named when the copies that its name saves outweigh its
  definition: when `(n-1)(s-a) > a+v+16`, where `n` is the number of
  times it would be printed (once for each time a formula or an unnamed
  term containing it is), `s` its printed size in symbols (a named
  subterm counting as its name applied to its variables), `v` its number
  of variables and `a = v+1` the size of its name applied to them; 16
  symbols stand for the rest of a definition record. As `n` and `s` depend
  on what else is named, the terms are decided from the root terms down,
  three times, each time with the sizes of the last;
- for each formula used, its translation (`epsilon_translation`, `thm`)
  from the formula and the choice axioms of its quantifiers of existential
  force (a quantifier of universal force only instantiates);
- for each critical instance used, `A(t) => A(epsK(..))`
  (`critical_instance`, `thm`) from the choice axiom of `epsK`;
- `$false` (`propositional_refutation`, `thm`) from the translations and
  the critical instances, the refutation that the RUP checker re-checked.

Example (`examples/drinker.p`):

```
% SZS status Theorem for drinker
% SZS output start Proof for drinker
fof(goal,conjecture,(? [X] : (d(X) => (! [Y] : d(Y)))),file('drinker.p',goal)).
fof(f1,negated_conjecture,~ (? [X] : (d(X) => (! [Y] : d(Y)))),inference(negate_conjecture,[status(cth)],[goal])).
fof(f2,plain,! [X1] : ? [Y] : ((? [X0] : (d(X0) => d(X1))) => (d(Y) => d(X1))),introduced(tautology,[],[])).
fof(f3,plain,! [X1] : ((? [X0] : (d(X0) => d(X1))) => (d(eps1(X1)) => d(X1))),inference(skolemize,[status(esa),new_symbols(skolem,[eps1]),skolemize(Y,eps1(X1))],[f2])).
fof(f4,plain,? [Y] : ((? [X0] : ~ d(X0)) => ~ d(Y)),introduced(tautology,[],[])).
fof(f5,plain,((? [X0] : ~ d(X0)) => ~ d(eps0)),inference(skolemize,[status(esa),new_symbols(skolem,[eps0]),skolemize(Y,eps0)],[f4])).
fof(f6,plain,~ (d(eps1(eps0)) => d(eps0)),inference(epsilon_translation,[status(thm)],[f1,f5])).
fof(f7,plain,((d(eps0) => d(eps0)) => (d(eps1(eps0)) => d(eps0))),inference(critical_instance,[status(thm)],[f3])).
fof(f8,plain,$false,inference(propositional_refutation,[status(thm)],[f6,f7])).
% The refutation uses 1 of the 1 input formulas and 1 of the 2 critical instances generated.
% The last step is a propositional refutation of 5 clauses, checked by reverse unit propagation (0 lemmas).
% SZS output end Proof for drinker
```

### Proofs with lemmas

A resolution refutation (`res`, `sos`, or `mix` when its resolution finds
the empty clause) uses a derived clause at the instances that its
inferences need, and the flat proof expands it into all of them, down to
the input formulas: its critical instances are those of the refutation's
ground expansion, which can be exponentially larger than the refutation.
With `--proof-form lemmas` the proof has instead a step per derived clause
(`epsilon_resolution`, `thm`):

- a derived clause `C(X1..Xn)` is the lemma `! [X1..Xn] : C`, and gets
  epsilon terms of its own, those of the translation of that closed
  formula (a block of universal quantifiers, outer variables first); its
  step is the ground formula `C(e1..en)`;
- each parent of the inference gives the instance that the inference uses
  (the images of its variables, at the values of the clause's; variables
  that the refutation leaves open take a constant). That instance follows
  from the parent at its own epsilon terms by a chain of critical
  instances, exactly as an input formula is instantiated;
- so a step cites its parents (earlier steps, or the translations of input
  formulas) and those critical instances, and follows from them
  propositionally. The empty clause is the last step, `$false`.

The certificate is still critical instances and propositional reasoning,
but it grows with the refutation instead of its expansion, and it comes in
small steps. Each step is checked on its own by the RUP checker, also with
`--no-certify` (the SAT solver never saw these steps), after its premises
are made a smaller core as for the flat form. The atoms that the clausal
form introduces to name large subformulas are replaced by what they stand
for, so that every step is about the problem's symbols. A comment before
each step shows its clause. In `examples/lemma.p`, resolution derives
`r(X) | q(X)` and then `r(X)`, which the negated conjecture needs at `a` and
`b`:

```
% the clause ! [X0] : (r(X0) | q(X0)), at its epsilon terms
fof(f18,plain,(r(eps4) | q(eps4)),inference(epsilon_resolution,[status(thm)],[f12,f15,f16,f17])).
fof(f19,plain,(~ (q(eps3) => r(eps3)) => ~ (q(eps2) => r(eps2))),inference(critical_instance,[status(thm)],[f6])).
fof(f20,plain,(~ (r(eps3) | q(eps3)) => ~ (r(eps4) | q(eps4))),inference(critical_instance,[status(thm)],[f9])).
% the clause ! [X0] : r(X0), at its epsilon terms
fof(f21,plain,r(eps3),inference(epsilon_resolution,[status(thm)],[f7,f18,f19,f20])).
fof(f22,plain,(~ r(b) => ~ r(eps3)),inference(critical_instance,[status(thm)],[f4])).
fof(f23,plain,(~ r(a) => ~ r(eps3)),inference(critical_instance,[status(thm)],[f4])).
fof(f24,plain,$false,inference(epsilon_resolution,[status(thm)],[f2,f21,f22,f23])).
% The resolution refutation derives 2 clauses before the empty one: each is a step, at epsilon terms of its own.
```

Here `eps3` is `eps X. ~ r(X)`, and `f22`, `f23` are its critical
instances at `b` and `a`. A lemma has a price: a choice axiom (two
records) for each of its variables, and a chain for each use. When a
refutation is cheap to expand, the flat proof is shorter. So
`--proof-form compact` makes a derived clause a step only when that costs
fewer records than expanding it at each instance that uses it (its
choice axioms and chains, and its own expansion at its epsilon terms,
against the critical instances that its expansions add), and expands the
others within the steps that use them. On `lemma.p` it expands both
clauses and gives the flat proof, in one step. A proof with lemmas asks
nothing new of a checker: the critical instances of a lemma's epsilon
terms have the same form as those of the input's (the lemma's choice
axiom, applied contrapositively), and its steps are propositional, so all
its premises together are one propositional refutation, like a flat proof
with fewer critical instances. The flat form is still the default.

`tools/check-proof.py PROBLEM [PROOF]` checks a proof step by step with
another prover (Vampire by default, run with `-fde none` so that it does
not inline the term definitions; `--prover` to change it): the structure
(unique names, parents first, every formula used on the way to `$false`),
each leaf against the problem formula it cites, each `thm` and `cth` step
and each tautology by a proof of it, and each Skolemization and definition
for a new symbol in the required form. With `--minimal` it also drops each
parent of a `thm` step in turn, to see that the step no longer follows;
`--fallback` names a second prover for the steps the first one fails on;
and `--structure` checks the structure and the new symbols only, without a
prover.

All 125 proofs of the CASC problems that epic proves with `--cores 4` in
[the table below](#casc-problems) (58 J13 FNE, 57 CASC-30 FNE and 10
CASC-30 EPU problems) pass the checker, in 10 minutes on 14 threads.
Vampire 5.0.1 proves every step but five, which iProver 3.9.3 proves: the
translations of the large conjectures of LCL656+1.015, LCL688+1.001 and
SYO604+1, and the leaf and the negation of the conjecture of SYO604+1.
Most proofs are small: half of them are under 41 KB, 83 under 100 KB. The
largest were those of the single-axiom systems (`LCL3xx+2`), from 14 to
39 MB with the former rule for naming terms (named when shared and larger
than 64 symbols), almost all of it term definitions: the 12,050 critical
instances of LCL403+2 needed 44,155 of them. The proofs of a sample of 300
equality-free TPTP problems (234 proved in 5 s on one core) all pass
`--structure`.

**Sizes of the three forms** (`res` alone, 120 s, one core):

| problem  | flat                   | compact                  | lemmas                   | Vampire 5.0.1  |
|----------|------------------------|--------------------------|--------------------------|----------------|
| LCL370+2 | 5.9 MB, 4,815 c.i.     | 213 KB, 231 c.i., 10 st. | 257 KB, 279 c.i., 26 st. | timeout (60 s) |
| LCL373+2 | 8.4 MB, 6,810 c.i.     | 222 KB, 254 c.i., 11 st. | 278 KB, 312 c.i., 30 st. | 19 KB, 110 rec. |
| LCL382+2 | 6.3 MB, 5,202 c.i.     | 219 KB, 245 c.i., 11 st. | 263 KB, 294 c.i., 29 st. | 17 KB, 93 rec. |
| LCL390+2 | 11.5 MB, 9,231 c.i.    | 257 KB, 314 c.i., 14 st. | 322 KB, 381 c.i., 38 st. | timeout (60 s) |
| LCL392+2 | 11.7 MB, 9,378 c.i.    | 258 KB, 319 c.i., 14 st. | 327 KB, 389 c.i., 39 st. | timeout (60 s) |
| LCL403+2 | 15.0 MB, 12,050 c.i.   | 244 KB, 298 c.i., 15 st. | 295 KB, 353 c.i., 37 st. | 14 KB, 77 rec. |
| LCL017-1 | 8.4 MB, 16,794 c.i.    | 131 KB, 285 c.i., 14 st. | 286 KB, 408 c.i., 50 st. | 6 KB, 35 rec.  |
| PUZ037-2 | 9.8 MB, 162 c.i.       | 9.9 MB, 1 st.            | 9.9 MB, 3 st.            | 3 KB, 9 rec.   |

(c.i.: critical instances; st.: steps; rec.: records of Vampire's proof,
with `--mode casc`, its preprocessing included. LCL371+2 gives the proofs
of LCL370+2.) The single-axiom systems are where the flat form fails: a
few dozen hyperresolution steps expand into thousands of critical
instances. The compact proofs are 28 to 64 times smaller than the flat
ones, and the proofs with a step per derived clause 23 to 51 times. Their
steps (26 to 50) are about as many as the records of Vampire's proofs (35
to 110, its preprocessing included), but each costs more bytes, so they
stay 11 to 45 times larger: choice axioms for the lemma's variables, and
nested epsilon terms in the critical instances. PUZ037-2 is large for
another reason: its 54-variable clauses (see the limitations).

On a random sample of 300 TPTP problems (5 s, eight runs at a time),
`res` proves 76 in the flat form and 74 in the compact one: the other two
(MGT055-1, SWV558-1.004) take 2.7 s alone in either form and timed out
under the load. `sos` proves the same 80 in both. No proof fell back to the
flat form. Seven proofs, all from `res`, have lemma steps: LCL017-1 (64
times smaller), LCL389-1 (565 KB to 95 KB, 8 steps), GEO648+1 (207 KB to
143 KB), and LCL497+1, GRP528-1, LCL297-3 and RNG001-3 (8 to 18% smaller).
No clause derived by `sos` was cheaper as a step than expanded at its
uses, so its compact proofs are one step. The proofs without lemma steps
are a median 1.2% larger than the flat ones, at most 10% (HWV093-1, 510
bytes): only the summary comments differ.

The compact proofs of LCL403+2 and LCL017-1 and the lemmas proof of
LCL403+2 pass `tools/check-proof.py`; so does the lemmas proof of
LCL017-1 with 120 s a step and iProver 3.9.3 as `--fallback` (with 20 s,
Vampire leaves one of its 408 critical formulas unknown).

## Tests

`cargo test --release` runs the unit tests (RUP checker, canonical epsilon
terms, both discrimination trees against matching term by term on random
terms) and every problem in `examples/` against `tests/expected.txt`: 106
runs of 68 problems, including Pelletier 18–46 (all 27 theorems proved and checked),
non-theorems that must give up or, when function-free, be found
CounterSatisfiable, raw epsilon inputs (three with equality),
inputs that must be
rejected, function-free problems that `epr` must refute or find
satisfiable, one of them with equality, a distinct-object theorem, and a
problem with numbers on which `epr` must not answer (a third column of `expected.txt` holds options), and
nine runs in the other proof forms, among them `lemma.p` (a derived
clause used at two instances) and `empty-clause.p` (whose empty clause is
an input clause), and four runs of `mix` with lemma terms, among them
`lattice-lemma.p`, whose certificate holds critical formulas of a
lemma's own terms, five runs that learn lemmas from conflicts (`--learn`),
and five runs of `orevkov.p` with staged cuts (`--cuts`): one with a
false cut that must be dropped, one whose cuts name their premises, and
one that names an unknown premise and must be rejected, and six runs of
`unit`: `cd.p` (condensed detachment, the identity from K and S),
`clauses.p` and `drinker.p`, and `nonunit.p`, where it must give up, and
six runs of `eres`: the same four (`nonunit.p` refuted), `factor.p`,
which needs factoring, and `unitdel.p`, where unit clauses delete
literals (both also with the default portfolio), `planning.p` with
`eres:nosel`, `cd.p` with two `unit` settings side by side and with
`unit:lazy`, with `unit:v1`, where it must give up (every derivation
of the identity needs a fact with two variables), and with `unit:v2`, and
`counter.p` (a 5-bit counter whose critical formulas chain) with `unit`,
`eres` and `--strategies epsilon`. Every proof must be a well-formed derivation with a re-checked
refutation. The proofs of the examples without raw epsilon terms also
pass `tools/check-proof.py` with Vampire 5.0.1: the 42 of the default
portfolio in each of the three forms (the model-guided search proves these
small problems first, so none is in lemma form), and the 162 of `res` and
`sos` alone in the compact and lemmas forms, 56 of them with two steps or
more (up to 210, for p34 with `res` in the lemmas form). The seven proofs
of the examples with raw epsilon terms use `@+`, which FOF provers do not
read; they pass `--structure`.

## Results

### Pure epsilon strategies, rating-0 problems

The 1522 problems of TPTP v10.0.0 that are equality-free FOF or CNF, with
status Theorem, Unsatisfiable or ContradictoryAxioms and rating 0.00:
645 CNF_UNS_RFO, 628 FOF_THM_RFO, 218 CNF_UNS_EPR, 26 FOF_UNS_RFO, 3
FOF_CAX_RFO and 2 FOF_THM_EPR. KRS180+1 is not a theorem (below), which
leaves 1521 targets. `--strategies epsilon` (eight strategies on eight
threads, every proof found with epsilon terms alone), 10 s, one problem at
a time on the laptop (Intel i5-13600H: 4 performance cores with two
threads each, 8 efficiency cores), at most 4 GB, with `--no-proof`: every
refutation is still rebuilt by the trusted constructor and refuted again
by the RUP checker; only the core and the printed proof are skipped.

- **1507 of the 1521 targets (99.1%)**, every one checked (`f338b78`).
  `f499b1e`, without the subsumption check at pick time and the retiring
  by instance retrieval (both in `unit`, above), also proved 1507; its
  1507 proofs took 176.8 s in all, against 157.2 s. The preset at
  `ea21453`, with `unit:size` in place of `unit:v5`, proved 1504.
- Shorter limits, read from this run, not run apart: `-t X` stops the
  search at 0.95X, and the proofs whose total time fits are 1471 for 1 s
  (96.7%), 1495 for 2 s (98.3%), 1500 for 3 s (98.6%) and 1506 for 5 s
  (99.0%).
- Misses: 13 condensed-detachment problems (LCL032, 037, 054, 061, 062,
  099, 122, 375, 377, 391, 393, 394, 395; nine of them theorems of
  Lukasiewicz's implication-negation system) and SYO745+1. No strategy
  alone proves one of them (12 settings at 10 s, and `unit:v3` to `v5` on
  the 13 at 20 s). Their ratings were 0.35 to 0.80 in
  v9.0.0 to v9.1.0 and are 0.00 only since v9.3.0. Vampire 5.0.1 with
  `--mode casc` (one core) proves none of them in 10 s either.
- At 60 s (`f338b78`; only the 14 misses were run, as a proof found in
  10 s is found again): six more, LCL032-1 in 18.4 s (`unit:r16`),
  LCL391-1 23.9 s (`unit:w32:r8`), LCL037-1 30.9 s (`unit:v5`), LCL122-1
  31.2 s (`unit:r16`), LCL054-1 31.6 s (`unit:v5`) and LCL099-1 41.1 s
  (`unit:v5`): 1513 of the 1521 (99.5%). Seven (LCL061, 062, 375, 377,
  393, 394, 395) ran out of the 4 GB after 36 to 41 s, killed, with no
  answer; SYO745+1 timed out.
- Vampire 5.0.1, `--mode casc --cores 8`, under the same conditions (10 s,
  one problem at a time, 4 GB): 1478 of the 1521 (97.2%), 1476 of them
  proved by both. In 12 of its misses (COL105-2, SET062+3, SET899+1,
  SEU163+1, SWV011+1, SYN049+1, SYN343+1, SYN363+1, SYN370+1, SYN382+1,
  SYN730+1, TOP002-2) a worker found a proof but the worker that was to
  report it crashed (SIGSEGV; 1140 of the 1522 outputs show a crashed
  worker), so this build's parallel mode, not its search, lost them. The
  other 31 are 30 condensed-detachment problems and SYO745+1: the epsilon
  portfolio proves 19 of those 30 (LCL374-1 and LCL376-1 among them), and
  Vampire proves two it misses at 10 s, LCL099-1 and LCL122-1.
- 1326 proofs take under 0.1 s, 1471 under 1 s (median 0.03 s). The
  slowest: LCL376-1 6.7 s (`eres:nosel`, 2.6 s alone), SWV424-1.500 4.6 s,
  LCL005-1 4.1 s, LCL640+1.005 3.8 s, SWV424-1.450 3.8 s, SYN849-1 3.8 s;
  runs vary with the cores the threads land on: LCL005-1 took 2.8 s with
  `6c39bdd`, which makes the same search as `f338b78`, only slower.
  LCL042-1 and RNG001-2 went from under 1 s to 2.5 s: since the check at
  pick time, `unit:v5` activates 2826 facts on LCL042-1, against 1385
  before.
- First to a refutation: `unit:neg` 356, `unit:w32:r8` 253, `eres` 227,
  `fifo` 189, `unit:r16` 153, `cost` 129, `eres:nosel` 100, `unit:v5`
  100.
- Each strategy alone, 10 s, on the 97 targets that took the earlier
  preset over 0.5 s or that it missed (4 runs at a time, before the
  speedups): `eres` 40, `eres:nosel` 36, `unit:w32:r8` 35, `unit:r16` 35,
  `unit:w32:r16` 34, `unit` 34, `unit:neg:w32:r8` 16, `fifo` 15,
  `unit:neg` 13, `cost` 13, `unit:lazy` 5, `unit:size` 4; together 82,
  the 15 misses above (with KRS180+1) left. Only `eres` proves
  LCL636+1.005, LCL640+1.005 and LCL656+1.010; only `eres:nosel`
  LCL376-1.

### TPTP, equality-free problems

The benchmarks below ran before the current defaults, with the
earlier portfolio given explicitly: `--strategies fifo,cost,res,sos`, on
one core unless `--cores 4` says otherwise.

All 3004 problems of TPTP v10.0.0 that are equality-free FOF or CNF with
status Theorem, Unsatisfiable or ContradictoryAxioms. Each problem got 5 s on
one core (the four strategies interleaved) and at most 3 GB of memory, with
14 problems at a time on a 16-thread laptop CPU. Vampire 5.1.2 (upstream
master `ace336e`, `--mode casc`, one core) ran under the same conditions.

| Class | Problems | epic | Vampire | both | epic only | Vampire only |
|---|---|---|---|---|---|---|
| FOF_THM_RFO_NEQ | 1305 | 1060 | 1133 | 1043 | 17 | 90 |
| CNF_UNS_RFO_NEQ | 1131 | 848 | 928 | 836 | 12 | 92 |
| CNF_UNS_EPR_NEQ | 535 | 397 | 459 | 390 | 7 | 69 |
| FOF_UNS_RFO_NEQ | 27 | 25 | 25 | 25 | 0 | 0 |
| FOF_CAX_RFO_NEQ, FOF_THM_EPR_NEQ | 6 | 5 | 6 | 5 | 0 | 1 |
| **Total** | **3004** | **2335** | **2551** | **2299** | **36** | **252** |

- Every answer was Theorem, Unsatisfiable or Timeout: no GaveUp, no crash,
  no memory-out.
- Most proofs are quick: 1579 of the 2335 took under 0.1 s, 2036 under 1 s.
- Before `res` and `sos` were added, the two Inst-Gen strategies solved
  1839 and 1844 of these problems in two runs under the same conditions
  (runs at 5 s vary by a few problems). Against the run with 1839, the four
  strategies solve 511 problems more and lose 15, among them COM005-1,
  SYO665-1 and GEO222+1, which the Inst-Gen strategies solve when they have
  the 5 s to themselves.
- The gap to Vampire went from 707 problems to 216: 73 in FOF_THM_RFO_NEQ,
  80 in CNF_UNS_RFO_NEQ and 62 in CNF_UNS_EPR_NEQ, so two thirds of it in
  the CNF classes.
- The 36 problems only epic solves include SYN121-1, SYN250-1, PUZ031+2,
  MED005+1, SWV420-1.005, LCL656+1.015 and four CSR115 problems.
- Each strategy alone, with the whole 5 s (`--strategies`):

  | Strategy | solved | solved by no other |
  |---|---|---|
  | `fifo` | 1841 | 7 |
  | `cost` | 1831 | 4 |
  | `res` | 2007 | 302 |
  | `sos` | 1747 | 76 |
  | union of the four | 2440 | |
  | `mix` | 2277 | |

  The model-guided pair solves 251 problems that neither resolution
  strategy solves, and the resolution pair 565 that neither model-guided
  one solves. The union beats the interleaved run by 105: on one core the
  time split costs that much. `res` and `sos` gave up on 36 and 99 problems
  (they drop clauses). The SAT solver takes 12% of the time of `fifo` and
  11% of `cost`; selecting literals and unifying them, 57% and 54%.
- `mix` alone (2277) is far ahead of `res` alone (2007), but behind `fifo`
  and `res` side by side as separate strategies (2355). It solves 9
  problems that neither of them solves, among them 4 that none of the four
  strategies solves (ANA002-2, LCL223-1, LCL682+1.005, SET863-2). It loses
  87 that `fifo` or `res` solves: the time split goes to the lemma
  instances as well as to the two engines.
- Which search finds the proofs. `-v` says whether resolution refuted the
  clauses in a `mix` run (`refuted by resolution yes`); the proof then
  comes from its refutation, read back. On the random 300 problems (5 s),
  `mix` alone proves 85: 58 through its resolution refutation, 23 through
  the SAT model alone (19 of them with lemma instances) and 4 with no
  critical formula at all. Resolution takes 58% of `mix`'s counted work
  (median; by design, 3/2 units per unit of model work). The default
  portfolio on one core (`mix`, `sos`, `res`) proves 97: 84 are resolution
  refutations (`mix` 38, `sos` 38, `res` 8), 10 come from the SAT side of
  `mix` and 3 from `epr`. `fifo` or `cost` alone also proves 53 of the 84
  (median 26 ms): resolution answers first. On this sample, then, most of
  epic's proofs are resolution refutations read back as critical formulas;
  the model-guided search finds about one proof in ten, and 6 of the 13
  that do not come from resolution are problems `res` and `sos` alone do
  not prove (SWW950+1, ALG055+1, LCL456+1, RNG040-2, GRA130-1 by `mix`'s
  SAT side, SWV418-1.100 by `epr`). Each alone on the sample: `mix` 85,
  `sos` 78, `res` 73, `fifo` and `cost` 63.
- Vampire's one CounterSatisfiable answer, KRS180+1, is right: its TPTP
  status (Theorem) is wrong in v10.0.0, because the predicate `status` is
  unconstrained in `Axioms/KRS001+1.ax`.
- Random formula fuzzing (about 1450 small formulas) found no wrong
  answer: every theorem was proved and every non-theorem gave up.

### CASC problems

The problems of the last two CASCs that are in epic's scope: FNE (FOF
theorems without equality, 100 problems) of CASC-J13 (2026) and of CASC-30
(2025), and EPU (unsatisfiable EPR, 100 problems, 43 of them with
equality) of CASC-30. Each problem got 30 s on the same laptop, several
problems at a time (up to 14); the competitions gave 180 s (J13, on an
8-core CPU per problem) and 240 s (CASC-30).

epic ran on one core, its four strategies interleaved, like the other
provers here, and with `--cores 4`, a thread per strategy, as CASC allows.
Prover9 1109a is CASC's fixed reference system. It read its input from
epic's `--print-tptp`, because its own `tptp_to_ladr` reads
`~ ? [X] : p(X)` as `p(X)` (which gave it four false proofs of CASC-30
problems). iProver 3.9.3 was built without Z3 and ran its FOF schedule on
one core.

| 30 s per problem | J13 FNE | CASC-30 FNE | CASC-30 EPU |
|---|---|---|---|
| epic, one core | 52 | 44 | 10 |
| epic, `--cores 4` | 58 | 57 | 10 |
| Prover9 1109a | 22 | 24 | 9 |
| iProver 3.9.3, one core | | 51 | 45 |
| Vampire 5.1.2, one core | | 65 | 55 |
| VIP 1.718, one core | 13 | 9 | 6 |

The epic rows predate `epr`. Alone, `epr` proves 29 of the 100 EPU
problems in 30 s on one core (25 of the 57 without equality, 4 of the
43 with): 16 of them SWV418-423, bounded model checking, where iProver is
strong. It still misses MSC015 and PLA031 (Vampire only) and SYN8xx.

At CASC-J13 itself (180 s, eight cores), FNE problems solved, with the
solutions (TSTP proofs) in brackets where they differ: Vampire 5.0.1 94,
E 3.5.1 75, iProver 3.9.4 64 (63), Prover9 2026-6A 50, Prover9 1109a 23
(0), VIP 1.718 14. Under the same limits (180 s, `--cores 4`, two problems at
a time and at most 4.5 GB each, the laptop's share), epic proves 61, against
58 in 30 s; 31 other problems reach the memory cap, after 77 s on average,
so 61 is a lower bound. (On LCL646+1.015 the cap shows as a crash: an
allocation failure inside CaDiCaL aborts the process instead of giving
MemoryOut.)

- epic proves twice as many FNE problems as Prover9 1109a. On one core it
  misses 3 J13 and 9 CASC-30 problems that Prover9 proves; all but two are
  lost to the time split, as `res` alone proves them in 6 to 18 s. With
  `--cores 4` it misses only NUN085+1 and SWB014+3 (CASC-30), whose
  Prover9 proofs use UR-resolution and unit deletion.
- With `--cores 4`, epic proves two CASC-30 problems that none of the
  other four provers proves here: CSR116+6 and LCL390+2.
- VIP, written with extensive LLM assistance, proved 14 J13 FNE problems at
  CASC-J13 and 13 here, in 30 s on one core (`--portfolio casc-150`). epic
  proves 12 of those 13 on one core and all of them with `--cores 4`, as
  well as all 15 FNE and EPU problems that VIP proves of CASC-30.
- epic proves all 22 CSR problems of J13 (Prover9: none), but only 10 of
  its 37 LCL problems: most single-axiom systems (`LCL3xx+2`) and the large
  modal formulas (`LCL6xx`) are out of reach in 30 s.
- The resolution strategies win most of these problems: with `--cores 4`,
  `res` and `sos` find 56 of the 58 J13 proofs and 52 of the 67 CASC-30
  ones.
- Most of the FOF division has equality: CASC-30 had 400 FEQ problems,
  of which Prover9 proves 113 in 30 s, iProver 152 and Vampire 317.

## Questions

**Which strategy is best?** None everywhere. On the CASC problems the
resolution strategies find most proofs (`res` and `sos`: 56 of the 58 J13
proofs with `--cores 4`), but each of the four solves problems that the
others miss: the model-guided `fifo` and `cost` disagree on the order of
expansion, and `res` (forward from the axioms) and `sos` (backward from the
goal) complement each other. Running all four is the best setting when
there are cores for them. On one core they share the time, and the split
costs problems: some that `res` alone proves in 6 to 18 s are lost in 30 s.
With `--cores 4` nothing is lost, and CASC gives each problem all the cores
of its CPU.

**Is resolution a second prover?** No: it only proposes witnesses. A
resolution refutation is not the proof; its substitutions become critical
formulas `A(t) => A(e)`, the SAT solver decides whether they refute the
translation, and the proof is that propositional refutation, whichever
strategy found the instances. In practice resolution does much of the
first-order search on these problems, and the epsilon calculus gives the
form of the proof and its certificate.

**Are the proofs short?** The flat ones are not, in the sense of the
epsilon calculus. Its proofs can be much shorter than cut-free ones
because critical formulas with complex epsilon terms act like lemmas.
epic's flat proof is a set of ground critical instances and a
propositional refutation: in size, a Herbrand disjunction, like the
certificate of an instance-based prover, whose epsilon terms only name
witnesses. A proof with lemmas (`--proof-form lemmas` or `compact`) uses
that power of the calculus: each derived clause that is a step has
epsilon terms of its own, for the formula of a lemma, not of the input,
and its critical instances carry it to its uses. The single-axiom LCL
proofs then take 130 to 330 KB instead of 6 to 15 MB. They remain an
order of magnitude larger than Vampire's, for about as many steps.

**Can epic check proofs?** Its own, cheaply and without a first-order
prover: each critical instance is syntactically an instance of its type,
each translation is a function of its input formula, and the rest is a
propositional refutation, which the built-in RUP checker already verifies.
A checker of that kind would be faster and more trustworthy than
`tools/check-proof.py`, which asks Vampire to prove every step, hard ones
included (LCL688+1.001). Checking other provers' TSTP derivations, step by
step as GDV does, needs a strong first-order prover with equality for each
step; Vampire or E fit that better.

**Does epic help with native epsilon formulas?** Yes. A formula with
epsilon terms, `p(@+[X] : ~ p(X)) => p(@+[X] : p(X))` (`eps-witness.p`),
is not FOF: FOF provers do not read `@+`, and Vampire 5.0.1 refuses it in
THF too ("Vampire HOL cannot parse definite and indefinite description
operators"). By hand, each epsilon term would become a fresh function of
its free variables with its choice axiom `(? [X] : A) => A[X := f(..)]`.
That is what epic does internally and prints in its proofs, nested terms
and bound variables inside epsilon terms included, so the user writes the
epsilon formula itself and gets an epsilon proof back: critical formulas
and a propositional refutation.

It does not add expressive power over first-order logic: with the choice
axioms, every such problem is equisatisfiable with a FOF one (that is the
first epsilon theorem at work). The semantics is that of the epsilon
calculus, substitutive but not extensional (in the terms of Giese and
Ahrendt, TABLEAUX 1999): alpha-equivalent terms are the same term
(`eps-alpha.p`), but `@+[X] : (p(X) & q(X))` and `@+[X] : (q(X) & p(X))`
are different terms, so `r(e1) <=> r(e2)` is not valid and epic gives up
(`eps-intensional.p`). With equality, epic adds for the epsilon terms of
the input the epsilon-equality formulas `u = v => eps x A(x;u) = eps x
A(x;v)` of Miyamoto and Moser (The Epsilon Calculus with Equality and
Herbrand Complexity, 2019, Definition 4.4), one per parameter of the
term's matrix (its maximal subterms without a variable the term binds,
one per occurrence), so that equals replace equals inside epsilon terms:
from `a = b`, `p(@+[X] : q(X,a))` gives `p(@+[X] : q(X,b))`
(`eps-equality.p`; nested terms, inner quantifiers and two parameters in
`eps-equality-nested.p`). Translation turns each into congruence for the
term's epsilon symbol. Without them epic gave up on `eps-equality.p`.
First-order input needs none: critical formulas and the equality axioms
prove what predicate logic with equality proves (their Lemma 3.9).
Extensionality, where terms with equivalent bodies are equal, is another
axiom, which epic does not add: with equality the two terms above still
differ (`eps-equality-intensional.p`). The
choice operator of higher-order logic (TPTP `@+` in THF) is extensional,
so a higher-order prover that reads it answers a different question.

Substitution is respected as in the epsilon calculus, whose critical
formulas are closed under substitution: from `! [Y] : q(@+[X] : p(X, a, Y))`
epic derives `q(@+[X] : p(X, a, a))` (`eps-subst.p`), but not
`q(@+[X] : p(X, b, b))` (`eps-subst-other.p`). For this, when the input has
epsilon terms, canonical types take one parameter per occurrence of a
subterm, so that a term built by a substitution and the same term written
directly coincide. On first-order input, parameters are shared among
repeated subterms, which keeps the arity of nested types from growing
exponentially with the quantifier depth; there the sharing loses nothing,
as all the terms of a quantifier occurrence have the same type.

## Limitations and next steps

- The proofs take a few liberties with the TPTP guidelines for
  derivations. Under `<=>`, a translation cites the choice axioms that both
  directions need, even where one direction would do (Pelletier 29, where
  `--minimal` finds two of them unnecessary). A CNF problem gets a FOF
  proof, as choice axioms need quantifiers. Several conjectures are negated
  together, in one step with several parents. The core is made smaller for
  a second at most (in a proof with lemmas, a second for all the steps), so
  in large proofs it may not be minimal.
- Proofs with lemmas only come from resolution refutations. The proofs
  that the model-guided search finds (`fifo`, `cost`, and `mix` when the
  model refutes first) and those of `epr` stay flat: they have no
  derivation to cut, though a lemma of `mix` used at several instances
  could be one. `compact` chooses its steps by an estimate in records,
  from the empty clause up, not by the bytes of the proof.
- The translation of a formula is one step, however many quantifiers it
  has, and checking it can be hard for a saturation prover: Vampire fails
  in 30 s on the translations of the conjectures of LCL656+1.015,
  LCL688+1.001 (2 KB, 11 choice axioms) and SYO604+1, which iProver proves.
  A step per quantifier would make every step easy, for an output
  quadratic in the size of the formula.
- For a clause, a critical instance could be printed as the ground
  instance of the clause that it yields, with the epsilon terms as fresh
  symbols: the proof of a CNF problem would then be a set of ground
  instances of its clauses, in CNF, without choice axioms.
- Equality only through its axioms. When a problem has `=`, epic reads it
  as an ordinary predicate and adds reflexivity, symmetry, transitivity and
  congruence for every function and predicate symbol, one axiom per
  argument position, the inequality of each pair of distinct objects
  (`"Apple" != "Microsoft"`, implicit in TPTP; SYO561+1 needs it), and,
  for epsilon terms in the input, the epsilon-equality formulas above.
  Numbers are plain constants: `1 != 2`, implicit in TPTP too, is not
  added (arithmetic is out of scope). A proof cites them as `introduced(theory(equality),[])`,
  and `tools/check-proof.py` checks each one as valid in logic with
  equality. There is no rewriting or paramodulation, so equational problems
  are weak. On 200 random rating-0 FOF/CNF problems with equality (5 s,
  one core): 56 of the 109 theorems and unsatisfiable ones solved, no
  wrong answer; SWC 7/7, SWV 5/6, MGT 4/4, KRS 4/4, but COL 1/10, BOO 1/5,
  REL 0/3, GRP 7/14. The benchmarks below are all equality-free.
- Memory: the store keeps every term ever built, those of discarded
  clauses included. With four threads, NUN085+1 takes 4 GB in 30 s.
- Wide clauses are expensive: an instance of a block of n universal
  quantifiers is a chain of n critical formulas whose bodies hold the nested
  epsilon terms of the rest of the block. They make large proofs too: the
  54-variable clauses of PUZ037-2 nest 54 epsilon types, and its proof
  (162 critical instances) takes 9.8 MB, 8586 term definitions among them
  (11.5 MB with the former naming): the bodies of these types hold terms
  with up to 53 variables, which a name saves little on, as it must be
  applied to all of them. Lemmas do not help there: the refutation has
  three steps.
- Only `mix` couples resolution and the SAT model, through lemmas. Non-unit
  lemmas showed no gain. `--learn` resolves inside `fifo` and `cost`
  instead, where the model finds conflicts: it proves 2 of the 37 sample
  problems that only resolution proved, for a quarter more time. `res` and `sos` hand the solver just their final
  refutation. Letting the model choose resolution's given clause
  (`--mix-hints`) made no difference. The time limit is the one part of a `mix` run that
  depends on the machine's load: on a loaded machine, a problem solved
  just inside the limit can time out.
- `--cuts` takes the cut formulas from the user: epic does not look for
  them (the analytic cuts of the input, or generalisations of derived
  clauses, would be candidates). The stages split the time left evenly, so
  a false cut wastes its share, and the cuts must not contain epsilon
  terms. A stage keeps nothing of the search before it but the critical
  instances, so a later stage starts its search from scratch. The
  problem's stage cannot name its premises: it takes the cuts that no cut
  names, so a cut that another cut uses cannot also go to it.
- Condensed detachment problems (`LCL`) are left to hyperresolution,
  which builds clauses about half as fast as Prover9 (LCL370+2: 240,000
  against 460,000 per second).
- GaveUp is sound but uninformative, and Satisfiable comes only from
  `epr`, on function-free problems, without a model.
