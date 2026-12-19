# Equality beyond superposition and rewriting by unit equations

On a problem with equality, εpic reasons with it natively (with
`axioms`, by its axioms instead). `eres` makes superpositions, equality
resolution and equality factoring, and rewrites its clauses by the
active unit equations. `fifo` and `cost` check by congruence closure
that the literals their model selects are consistent with equality, and
make unit superpositions among them, which ask for instances.

A step with equality is justified as any other: a derived clause keeps
its premises at the values of their variables. When there is a
refutation, congruence closure finds the *equality lemmas* that make
each clause follow propositionally from those instances: clauses valid
in logic with equality, such as `a != b | ~p(a) | p(b)`. The proof
checker tests each lemma by congruence closure again.

The settings on this page add to that. All of them are off by default,
and none changes what a proof is. They need native equality: they do
nothing on a problem without equality, nor with `axioms`.

Settings follow the name of the search, separated by colons:
`epic -s eres:ac:irw FILE`. [strategies.md](strategies.md) lists them
all.

| Setting | |
|---|---|
| `eres:ac` | a new clause with an equation that holds modulo the associative and commutative symbols of the input is deleted |
| `eres:etr` | a new clause that is valid in logic with equality is deleted |
| `eres:irw` | inner rewriting: an inequation `s != t` of a clause rewrites `s` to `t` in its other literals |
| `eres:fsd` | subsumption demodulation: an active clause `l = r \| C` rewrites `l` to `r` in a clause that contains `C` |
| `fifo:nofacts`, `cost:nofacts` | no unit superposition among the selected literals: congruence closure alone refutes the models |

## Clauses that hold modulo AC

With `ac`, as E's AC handling and iProver's AC joinability, an input
unit clause `f(X,Y) = f(Y,X)` makes `f` commutative, and one that is
`f(f(X,Y),Z) = f(X,f(Y,Z))`, either side first, makes it associative. A
new clause with a positive equation whose sides are equal modulo those
laws follows from them, and is deleted. The sides are compared after the
arguments of nested associative symbols are gathered and those of
commutative symbols sorted, so a symbol with one of the two laws counts
too.

The laws themselves are never deleted: commutativity, associativity,
and left commutativity `f(X,f(Y,Z)) = f(Y,f(X,Z))`, which ordered
rewriting needs beside them to join the terms that are equal modulo
both. An inequation whose sides are equal modulo the laws stays in its
clause.

A search with such a symbol makes these clauses by the thousand. On the
relation algebra problems REL006+1 and REL007+1 of TPTP, `eres:ac`
found in under four seconds the proofs that `eres` did not find in five.

## Clauses valid in logic with equality

With `etr`, as Vampire's equational tautology removal, a new clause
that congruence closure shows valid is deleted, as
`g(X) != a | f(g(X)) = f(a)`. Its variables are read as constants: a
clause valid so is valid at all its instances. Only a clause with a
negative equation, and a positive one or two literals of one predicate
with opposite signs, is tested.

Clauses with `t = t`, or with a literal and its complement, are always
deleted, without this setting. On the TPTP problems it was tried on,
`etr` found nothing more to delete: an inequation is usually selected,
and solved, before a clause of that kind is made. `irw` and `fsd` may
make such clauses.

## Inner rewriting

With `irw`, as Vampire's inner rewriting, an inequation `s != t` of a
new or given clause, `s` greater than `t` in the term order, rewrites
`s` to `t` in the other literals of the clause, until no inequation
rewrites any more: `f(a) != b | p(f(a))` becomes `f(a) != b | p(b)`.

The two clauses are equivalent in logic with equality, so the premises
of the clause stay as they are; the equality lemma
`s != t | ~L[s] | L[t]` makes the step.

## Subsumption demodulation

Rewriting by unit equations uses the active clauses `l = r` alone.
With `fsd`, as Vampire's forward subsumption demodulation, an active
clause `l = r | C` rewrites too, where its condition is met: in a new
or given clause that contains `C` at some values of its variables, an
instance of `l` at those values, in another literal, becomes that of
`r`. With `~q(X) | f(X) = g(X)` active, and `g(X)` the greater side,
`~q(a) | p(g(a))` becomes `~q(a) | p(f(a))`.

The step is made when the instance of `l` is greater than that of `r`,
and the equation of the two is smaller than some literal of the clause
outside `C`: the clause rewritten then follows from two smaller ones,
and is no longer needed. A literal of `C` itself is never rewritten:
the result must still contain `C`. The active clause, at those values,
is one more premise of the result, and the equality lemma
`l != r | ~L[l] | L[r]` makes the step.

Each way to put `C` in the clause is tried, within a budget of matches.
A variable is never a left side, and nothing is done in a higher-order
problem. The setting acts only where a clause keeps the condition
beside the term to rewrite. In Horn problems with axioms such as
`~less_equal(X,Y) | divide(X,Y) = zero`, the default selection resolves
the condition away first, and `fsd` finds little or nothing to do.

## Models refuted by congruence closure alone

`fifo` and `cost` take a propositional model of their instances and
select in it the literals that justify each instance. With native
equality, the selected literals, every variable set to one closed term,
must be consistent with equality: if congruence closure finds that
they are not, equality lemmas refute the model, at most 64 a round.
Besides, unit superposition among the selected literals derives
*facts*; a contradiction among facts (a *clash*) gives the instances to
add, and one more lemma.

With `nofacts`, no fact is made: congruence closure alone refutes the
models. On a problem that is ground once translated, no instance is
ever needed, so nothing is lost, and a round has less to do. On other
problems the instances that clashes would ask for are missing, and the
search may give up where the plain one would go on. It claims nothing
more for that: a search that stops proves nothing.

## Examples

```
eres:ac                      clauses that hold modulo AC deleted
eres:etr:ac                  and those valid in logic with equality
eres:irw:fsd                 rewriting by inequations of the clause and
                             by conditional equations
fifo:nofacts                 congruence closure alone, for ground problems
```

```
epic -v -s eres:ac examples/ac.p
epic -v -s eres:fsd examples/fsd.p
epic -v -s fifo:nofacts examples/nofacts.p
```

`-v` prints the counters of the search: `ac_tautologies` (`ac`),
`deep_tautologies` (`etr`), `inner_rewritten` (literals rewritten by
`irw`) and `fsd` (steps of `fsd`), beside `rewritten` (steps by unit
equations) and `tautologies`; `lemmas` is the number of equality lemmas
of the proof, and `lemma_stops` counts the refutations dropped because
the search for the lemmas of a step ran out of its budget or of time.
For `fifo` and `cost`: `facts`, `clashes` and `model lemmas`; with
`nofacts` the first two stay at 0.
