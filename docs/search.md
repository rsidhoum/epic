# How `eres` and `unit` choose what to give

`eres` (epsilon resolution) and `unit` (its unit-resulting fragment) are
given-clause searches. The clauses they keep (facts, in `unit`) wait; one
at a time, a waiting clause is *given*: it becomes active and makes its
inferences with the active clauses. Which clause is given next decides
most of what the search finds in its time. This page lists the settings
that decide it. All of them are off by default, and none changes what a
proof is: every proof is still a list of critical formulas checked by
the RUP checker. A setting that drops clauses only makes a strategy give
up sooner; it never makes it claim anything else.

Settings follow the name of the search, separated by colons:
`epic -s eres:wait:q=1age/4w FILE`. [strategies.md](strategies.md) lists
them all.

## Input clauses

`eres` and `unit` give the clauses of the input first, before any
derived one. With `eres:wait`, the input clauses wait in the queues as
derived ones do (the definitions of a higher-order problem are still
given first), as in Vampire and E.

## Queues

The waiting clauses are in *queues*, and a *plan* says which queue gives
the next clause. `q=PLAN` sets it:

```
eres:q=1age/4w@neg/4w@-neg      the default of eres
unit:q=4w/1age                  the default of unit
```

A plan is at most six queues joined by `/`. Each queue is the number of
picks it makes in a round, its order, and maybe a class: `4w@neg` makes
four picks in a row, the lightest clause first, among the clauses
without a positive literal; `@-neg` takes the others. In a round the
first queue makes its picks, then the second, and so on; a queue with
nothing left passes its turn to the next. With `rq`, the queue of each
pick is drawn at random with the odds of its picks (`seedN` sets the
seed). The older settings are plans too: `eres:aN` is
`Nage/...w@neg/...w@-neg` out of nine picks, `eres:depth` replaces `age`
by `depth.w`, and `unit:rN` is `Nw/1age`.

The order of a queue is one to three criteria joined by `.`, compared in
turn, the smallest first (`-` before a criterion: the largest first);
ties go to the oldest clause.

| Criterion | |
|---|---|
| `age` | the order in which clauses were kept |
| `w` | the weight, with the parameters below |
| `sym` | the number of symbols, whatever the parameters |
| `depth` | inference steps from the input, on the longest path |
| `lits`, `plits` | literals, positive literals |
| `vars` | distinct variables |
| `maxlit` | the weight of the heaviest literal |
| `far` | occurrences of symbols that no goal clause has |
| `rnd` | a random order, fixed by `seedN` |
| `level` | the level of the axiom selection (below) |
| a class | 0 in the class, 1 out: the class first |

| Class | |
|---|---|
| `neg`, `pos` | no positive literal, no negative literal |
| `unit`, `ground`, `horn` | one literal, no variable, at most one positive literal |
| `goal` | descends from the negated conjecture |
| `hint` | subsumes a hint not met yet (`eres` only, below) |
| `core` | depends on a part that `eres:avatar:avsoft` could not keep with the others the last time (`eres` only; see sat.md) |
| `lvK` | of level at most K |

A clause that no queue takes is never given (`-v` counts them as
`unqueued`).

## Weights

The weight `w` of a clause counts its symbols, each with a weight that
the strategy may set:

| Setting | |
|---|---|
| `fwN` | function and predicate symbols weigh N (1) |
| `vwN` | variables weigh N (1) |
| `ewN` | epsilon symbols weigh N (as `fw`) |
| `pmN` | positive literals weigh N/10 (10) |
| `mlN` | the heaviest literal weighs N/10 (10) |
| `cmN` | symbols that no goal clause has weigh N/10 (10) |
| `nwcN` | clauses that do not descend from the goal weigh N/10 (10) |

`wN` is the heaviest clause kept (fact, in `unit`), in symbols whatever
the parameters.

## The goal

A clause *descends from the goal* when it is a clause of the negated
conjecture, or one of its premises descends from it. The class `goal`,
the criterion `far` and the weights `cmN` and `nwcN` use this mark. Of a
problem without conjecture, the setting `gtg`
([strategies.md](strategies.md#axiom-selection-and-the-goal)) guesses
which formulas are the goal.

With a *set of support* (`sos`), an inference needs a premise that
descends from the goal: the axioms never infer with each other.
`eres:sost` also lets the axioms infer on all their literals, so that
the goal reaches the literals that the selection hides. `unit:sos`
restricts the unit-resulting steps alike; with `unit:neg`, so that the
goal is used before the last step. A problem without goal gives up at
once. The set of support is not complete.

## Levels of the axiom selection

The axiom selection (`sine`,
[strategies.md](strategies.md#axiom-selection-and-the-goal)) reaches the
formulas in rounds: the goal is at level 0, the formulas that share a
rare symbol with it at level 1, and so on. Every clause has the level of
its input, even when the selection leaves nothing out; an input that no
round reaches is one level beyond the last, and a derived clause has the
least level of its premises. The criterion `level` and the classes `lvK`
use it: `eres:q=1age/2w@lv0/2w@-lv0` gives the clauses of the goal level
and the others in turn. With `lvage`, an input clause is as deep as its
level, so that a queue by `depth` takes first what is near the goal.

## Limits

These settings bound the search. Each may lose the clause that a proof
needs; the search then gives up.

| Setting | |
|---|---|
| `actN` | stop after N given clauses: a bound that does not depend on the machine |
| `lrs`, `lrsN` | limited resource strategy: a new clause that the queues cannot give before the time limit (or `actN`), as the rate of the picks so far says, is dropped; `lrsN` takes N/10 of that estimate |
| `eres:keepN` | when more than N clauses wait, the derived ones that the next N/2 picks would not take are deleted: a bound on the clauses that wait, not on the memory, as the terms of a deleted clause stay in the store |

With `deepen`, a search that runs out of clauses after one of its limits
dropped some (`wN`, and `vN` in `unit`, included) does not give up: it
starts again from the input, with every limit that dropped clauses
doubled, as iProver's iterative deepening. It gives up when no limit it
can raise dropped anything, or none of those can grow any more. The size
bound (50000 symbols as a tree; in a first-order problem with epsilon
terms of its own, a clause also has to be large as a dag, see
epsilon-terms.md) is never raised: in `unit` its drops (`large`) start
nothing again; in `eres` they count as `heavy`, so the weight bound
doubles until it can grow no more. `-v` counts the starts
as `deepened`, and the other counters are those of the last start.

With `-v`, a run in which every strategy stops without an answer says
for each one why it stopped (`% stopped:`) and its statistics. A search
that reached its bound on given clauses (`actN`) says so; else it says
"some were left out" when one of the counters below is not zero. In
`eres` and `unit`: `heavy` and `limited` count the clauses (facts in
`unit`) that the weight bound and `lrs` dropped, `pruned` those that
`keepN` deleted (`eres`), `large` the facts and rules too large
(`unit`), `unsupported` the inferences that the set of support dropped
(without a goal, every input), `unqueued` the clauses that no queue
takes, `lemma_stops` the refutations dropped, and `large_inputs` the
input clauses too large to start from. In instance generation, which
says first if its equality facts are at their limit (300000): `heavy`
counts the instances left out for a witness over the weight bound,
`unqueued` the conflicts that no queue takes, `heavy facts`, `needy
facts` and `refused facts` the equality facts left out (the last once
at the limit), and `untraced clashes` the times a clash was left
unused, its trace being too long.

None of these limits bounds the memory: the terms of the store stay
until the end. `--memory-limit MB` is on the whole process. Each thread
reads its resident memory after a step of its search, every 10 ms at
most; once it is over MB megabytes, the run ends with MemoryOut, and
`-v` prints the statistics of the strategy that read it. It is not read
while the problem is read, translated and clausified, inside a step, nor
while a proof is made and checked, so the process can go over it: a
little in a step or a proof, but as far as the translation goes, which
can take gigabytes for a problem with epsilon terms of its own
(epsilon-terms.md, "Formulas with many nested quantifiers"). With
`--processes`, each child has the limit and ends by itself; the parent
kills a child still over it a second after it saw it so. The next
strategies then run. If every strategy stops before the time limit and
one of them ran out of memory, the run ends with MemoryOut; if the time
runs out first, with Timeout.

The searches stop at 95% of the time limit, or at `--soft-time`, and a
proof is made and checked until 95% of the limit. A refutation found
just before then may not be checked in time: the run still ends with
Theorem or Unsatisfiable, but `-v` says `checked no` instead of `checked
yes(N)`, and the printed proof says that its refutation was not
independently checked. Only the SAT solver of the search vouches for
such a status. With `--no-proof` and without `-v`, nothing shows it; a
`--soft-time` below the limit leaves the check its time.

## Waiting clauses

`eres` simplifies a new clause with the active clauses only, when it is
derived: an active clause that subsumes it deletes it, and an active
unit clause deletes the literals it contradicts (unit deletion). A
clause that waits is looked at again once, when it is picked: for
subsumption, and on problems with equality for rewriting and unit
deletion. So without equality a unit clause that becomes active after a
clause was derived does not shorten it, and a unit clause that waits
simplifies nothing. These settings of `eres` let unit clauses do more:

| Setting | |
|---|---|
| `udel` | unit deletion of the given clause: when a clause is picked, the literals that active unit clauses delete go, and the shorter clause waits in its place, with its new weight (always so with equality) |
| `kdel` | unit deletion of a new clause by the unit clauses that wait too |
| `contractN` | every N given clauses, one pass over the waiting clauses with the unit clauses given since the last pass: a clause that one of them subsumes is deleted, and a clause with a literal that one of them deletes is derived again without it |

A shorter clause is derived as any other: from the premises of the
clause it replaces and the unit clauses used, with its own
justification. A waiting unit clause that `kdel` uses gets its
justification then, as if it were given, and is never dropped by
`keepN`. A clause deleted needs none.

With `contractN` a waiting clause that a unit clause subsumes no longer
takes a turn of its queue only to be deleted when picked, and a
shortened clause moves forward in the queues by weight. A pass reads
every literal that waits, so N should not be small on problems that keep
hundreds of thousands of clauses. There is no pass while the input
clauses are given first; with `wait` they are waiting clauses as the
others.

What to expect: on the problems tried, clauses seldom wait while a unit
clause that would shorten them becomes active, and waiting unit clauses
seldom match a literal of a new clause. `udel` mostly shortens input
clauses: an input clause needs no justification, and the clause derived
in its place does.

## Hints

`--hints FILE` reads formulas (FOF or CNF) that the search may aim at,
as E's watch list: a lemma list for a hard problem, or the steps of the
proof of a neighbour problem. They are never inputs. In `eres`, a clause
that subsumes a hint not met yet is in the class `hint`; once a given
clause subsumes a hint, it is met. So `eres:q=1age/4hint.w/4w` gives
first the clauses on the way to the hints:

```
epic --hints examples/hints/lrs.p -s eres:q=1age/4hint.w examples/lrs.p
```

`--save-hints FILE` writes such a file from a proof: the clauses that
`eres` derived for it (the facts, for `unit`), those without epsilon
terms. The proof of one problem then guides the search of a neighbour,
as the proofs of related problems serve as watch lists in E:

```
epic --save-hints lemmas.p -s eres examples/lrs.p
epic --hints lemmas.p -s eres:act14:q=1age/4hint.w examples/lrs.p
```

## Subsumption

`eres` drops a new clause that an active clause subsumes (forward
subsumption), and tests the given clause again before it becomes
active. This is always on, and takes a large part of a long search: from
a third to four fifths of the time on the problems measured. Only the
active clauses are indexed. How a new clause looks for its subsumers
depends on its length:

| New clause | |
|---|---|
| one or two literals | exact trees of the active unit clauses and two-literal clauses: a clause found there subsumes it, with nothing left to test |
| three to six | the last eight subsumers; the same exact trees; then a tree of the longer active clauses by their two heaviest literals: a clause found there has two literals that match two of the new clause's at once, and is then matched whole |
| more than six | the last eight subsumers; then a tree of all active clauses by one literal, the heaviest, asked once for each literal of the new clause |

Before a clause is matched whole (a *full test*), cheap filters compare
weights, lengths, a mask of the predicates and symbols, and counts of
literals and symbols in 32 buckets. The full test first gives each
literal of the subsumer the literals it matches alone, then searches,
the literal with the fewest first. It never finds a clause of more than
64 literals subsumed.

With `eres:idx=fv`, a new clause of more than six literals asks a
*feature vector index* instead of the tree by one literal, as E and
iProver do. The features of a clause are its literals of each predicate
and sign and the occurrences of each symbol, epsilon symbols included
(the predicates and symbols are those of the input clauses). No feature
of a clause is above that of a clause it subsumes, so one walk of a trie
of the active clauses' features gives every clause that may subsume the
new one. The search is the same with either index: both return every
subsumer, and the same full test decides. Only the time differs:

- with many predicates and flat literals (the EPR problems SYN440-1 and
  SYN457-1, 72 and 81 predicates), the tree returns about a hundred
  candidates per new clause, the trie about one, and `eres` gives about
  a tenth more clauses in five seconds;
- with few predicates and deep terms (LCL640+1.005, two predicates), a
  matched literal filters far better than the features, and `idx=fv` is
  about three times slower.

The simplifications `fsr`, `cond`, `bs`, `bsr` and `orphans`
([strategies.md](strategies.md#simplification)) are settings; they keep
their own indexes with `idx=fv`.

`-v` counts the work: `sub_tests` (full tests; `sub_recent` those of the
last subsumers), `sub_short` (subsumers found by the exact trees),
`sub_cands` (clauses that the indexes returned), `sub_steps` (literal
matches), `sub_hard` (full tests whose search took more than 1000
matches) and `us_subsume` (microseconds in all of it).

## Names for closed terms

Two settings of `eres` do not order the clauses: they shorten the terms
of the problem before the search. They act on problems with equality,
when it is native (not with `eres:axioms`), and not in higher-order
problems.

A closed term `t` gets a *name*, the epsilon term `e = eps x. x = t`,
kept as a constant. Its critical formula at `t` is `(t = t) => (e = t)`,
which gives the unit clause `t = e`; in the default order a constant is
below every term that is not one, so the unit rewrites `t` to `e`
everywhere. The units are given before the other input clauses, the
smallest term first, each with the names of its parts in it: `g(f(a))`
gives `f(a) = e1` and `g(e1) = e2`.

| Setting | |
|---|---|
| `tgt` | name the closed subterms of the goal clauses, constants apart, as Twee's goal transformation (Vampire's `tgt=ground`): the search works on the terms of the goal from the inside |
| `insN` | name the closed sides of at least N symbols of the inequations of the input clauses (`ins` is `ins10`), as Vampire's inequality splitting: `s != t \| C` becomes `s != e \| C`, and `t` is rewritten apart, in its unit `t = e` |

Both may be set: a term is named once, and at most 64 terms are. A term
that the order does not put above its name gets none (with `lpo` and a
precedence that puts the epsilon symbols above the others,
`prec=arity+eps`). `-v` counts the terms as `named` and `unnamed`.

Other provers add a new constant or a new predicate here. A name is an
epsilon term, so nothing is added to the calculus: what a proof says of
a name is its critical formula, an instance of the critical axiom as any
other, checked with the rest, and the proof introduces the name by its
choice axiom `(? [X0] : X0 = t) => e = t`. One thing is particular to
names. εpic keeps any other `eps x. x = t` as `eps_k(t)`, with `t` an
argument of the symbol of `eps x. x = X1`, and that term is above `t`
in every order; the name is the same epsilon term as a symbol without
arguments. The two are different terms for the search. That is sound: a
refutation that takes them for two terms is still a refutation when
they are one. With `--answers`, a name in an answer is printed as the
term it names.

## Examples

```
eres:wait:q=1age/4goal.w/4w      inputs wait; the goal's descendants first
eres:nwc30                       clauses outside the goal weigh three times
eres:sost                        set of support, axioms on all literals
unit:neg:sos                     unit chaining backward from the goal
unit:q=4far.w/1age               facts with few symbols foreign to the goal
eres:wait:lvage:depth            what is near the goal, by the selection
eres:q=1age/2w@lv0/2w@-lv0       the goal level and the others in turn
eres:act2000:lrs                 at most 2000 given clauses; what they cannot
                                 reach is dropped early
eres:keep200000                  at most 200 000 waiting clauses
eres:udel:kdel                   unit deletion at the pick, and by the
                                 unit clauses that wait
eres:udel:contract100            a pass over the waiting clauses every
                                 100 given clauses
unit:w32:deepen                  facts of at most 32 symbols, then 64, ...
eres:seed7:q=1age/4rnd           a random order, the same for seed 7
eres:idx=fv                      long clauses find their subsumers by
                                 feature vectors
eres:tgt                         the terms of the goal named, on a problem
                                 with equality
eres:ins10                       the sides of inequations of 10 symbols or
                                 more named
```

`-v` prints the counters of the search: `given`, `kept`, and those of
the settings (`unqueued`, `unsupported`, `limited`, `pruned`, `hinted`,
`hints_met`, `deepened`, `named`, `unnamed`; `given_cut` for `udel`,
`kept_deleted` and `kept_made` for `kdel`, `contract_passes`,
`contract_subsumed` and `contract_cut` for `contractN`).
