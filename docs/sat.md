# The SAT solver during the search of `eres`

Every proof of εpic ends in a SAT problem: the input formulas and the
critical formulas `A(t) => A(eps x. A)` that the search found, which a
SAT solver refutes and the RUP checker checks. By default `eres` hands
its critical formulas to that solver once, when it derives the empty
clause. The settings on this page use a SAT solver, or unit propagation,
while the search runs. All of them are off by default, and none changes
what a proof is: whatever they find reaches the proof as critical
formulas, checked as any other.

Settings follow the name of the search, separated by colons:
`epic -s eres:avatar FILE`. `epic --help` lists them all.

| Setting | |
|---|---|
| `satcheckN` | every N given clauses, the SAT problem gets them with their variables at one constant, and is solved |
| `gs` | global subsumption: a new clause loses the literals that unit propagation over the input and given clauses shows unnecessary |
| `gsi` | the same on the input clauses, before the search |
| `probe` | the unit clauses that the input clauses imply by unit propagation join them, before the search |
| `avatar` | a given clause that falls into parts without common variables is split; a second SAT solver chooses the parts that hold |
| `avsoft` | with `avatar`, that solver keeps the parts it chose before when it can |

`gs`, `gsi`, `probe` and `avatar` do nothing in higher-order problems;
`avatar` does nothing with native equality either (with `eres:axioms`,
equality by its axioms, it works).

## SAT check

With `satcheckN` (`satcheck` is `satcheck500`), as E's SAT check, the
clauses given since the last check go to the SAT problem every N given
clauses, with every variable set to one constant (the first constant of
the problem, or one of εpic's own if it has none). A given clause has
its own epsilon terms and the critical formulas that justify it from its
premises; one more chain of critical formulas takes it to that
constant. So the SAT problem only gets
critical formulas, and an unsatisfiable answer is a refutation like any
other. Each check stops after 10000 conflicts, and the search goes on.

The check closes problems whose clauses become propositionally
unsatisfiable at a single constant. On problems with many constants it
seldom does: one constant is not enough.

## Global subsumption

With `gs`, as Vampire's global subsumption, unit propagation runs over
the input clauses and the given clauses, each variable read as a
constant (variable `j` of every clause is the same constant). A new
clause `D` loses the literals that this shows it does not need: if the
clauses held, with the complements of some literals `F` of `D` (or with
all of `D` false), propagate to a conflict, they imply `F`. A
substitution maps atoms to atoms, so they imply every instance of `F`:
the shorter clause is derived from the clauses used, at the values of
their own variables, and justified as any derived clause. There is no
search: what propagation alone does not show stays.

With `gsi`, the input clauses are shortened alike before the search,
each with the input clauses (itself among them). With `probe`, the
literals whose complement propagates to a conflict, and those that hold
without assumptions, become unit clauses before the search, as
iProver's implied units.

These clauses come with the clauses used as premises: proofs may grow,
and so may the time to check them.

## Splitting

With `avatar`, as Vampire's AVATAR, a given clause whose literals fall
into parts without common variables, as `p(X) | q(Y)`, is split. Each
part has a name, a variable of a second SAT solver (a part met again,
up to the names of its variables, keeps its name; a ground literal and
its complement are the two signs of one variable). The clause dies, and
the second solver gets the clause of the names of its parts. Its model
chooses the parts that hold; the clause of each part chosen is given at
once, and it and every clause derived from it depend on that part. An
empty clause that depends on parts tells the second solver that they do
not all hold; it chooses again, and the clauses that depend on a part
no longer chosen are deleted. A clause that depends on parts and is
split gives the second solver a clause with those parts negated. A
clause simplifies another (subsumption, unit deletion, ...) only if it
depends on no part that the other does not depend on.

The names never reach the proof. The name of part `K` stands for `K` at
its own epsilon terms. The split clause at the values of its parts is
the clause of their names, and a chain of critical formulas gives it
from the split clause; an empty clause gives the negation of its parts
from the critical formulas of its premises. When the second solver
refutes its clauses, the critical formulas of those its refutation uses
refute the input: they go to the main SAT problem, which finds and
checks that refutation as any other.

On problems whose clauses have many parts, as the `SYN` problems with
propositional atoms (`hskp`, `ndr1_0`) beside literals with variables,
splitting turns most of the search into propositional reasoning: the
second solver refutes the split clauses with few or no empty clauses.

With `avsoft`, the second solver first looks for a model in which the
parts chosen before still hold (but those of the empty clauses found
since), as iProver's soft assumptions: fewer clauses are deleted and
derived again, at the cost of a call under assumptions each time. When
the parts chosen before cannot all hold, the solver blames some of
them, and the clauses that depend on one of these are in the class
`core` of the queues (docs/search.md), as iProver's priority for the
clauses of an unsatisfiable core: `eres:avatar:avsoft:q=1age/4core.w`
gives them first.

## Examples

```
eres:satcheck20              a SAT check every 20 given clauses
eres:gs:fsr                  global subsumption and subsumption resolution
eres:gsi:probe               the input shortened, its implied units added
eres:avatar                  splitting
eres:avatar:avsoft           splitting that keeps its choices
eres:avatar:avsoft:q=1age/4core.w@neg/4core.w@-neg
                             the default queues, the class core first
```

```
epic -v -s eres:avatar examples/avatar.p
epic -v -s eres:gs examples/global.p
```

`-v` prints the counters of the search: `sat_checks` (`satcheck`);
`global_tries`, `global_cut` (literals cut), `ground_clauses` and
`us_global` (`gs`); `gsi_cut` (`gsi`); `probe_units` (`probe`);
`splits`, `avatar_parts`, `conflicts` (empty clauses that depend on
parts), `models` (calls of the second solver), `retracted` (clauses
deleted with their parts), `split_core` (clauses of the second solver
that its refutation uses) (`avatar`); `soft` (calls under the parts
chosen before), `soft_failed` (those that failed) and `core_kept`
(clauses kept in the class `core`) (`avsoft`).
