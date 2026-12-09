# εpic

εpic (the command is `epic`) is an automated theorem prover for first-order
and higher-order logic, based on Hilbert's **epsilon calculus**. It reads TPTP
problems (FOF, CNF, and THF without type variables) and prints TSTP proofs.

It removes quantifiers with epsilon terms, then looks for **critical formulas**
`A(t) => A(eps x. A)` that make the problem propositionally unsatisfiable. So
a proof is a list of critical formulas and a propositional refutation, which an
independent checker verifies before it is printed.

## Building

You need a recent stable Rust (edition 2024) and a C++ compiler, for the
[CaDiCaL](https://github.com/arminbiere/cadical) SAT solver.

```
cargo build --release
target/release/epic -t 60 examples/drinker.p
```

## Usage

```
epic [options] FILE
```

| Option | |
|---|---|
| `-t SECONDS` | time limit (default 300) |
| `-s LIST` | the strategies to run side by side |
| `--cores N` | threads (default: one per strategy) |
| `--tptp-root DIR` | where `include` files are looked up (also `$TPTP`) |
| `--no-proof` | do not print the proof |
| `-v` | print statistics |

`epic --help` lists the others. The answer is an SZS status: `Theorem`,
`Unsatisfiable`, `Timeout`, `GaveUp` (which says nothing about the problem),
`Inappropriate` or `SyntaxError`.

Beyond TPTP, FOF and CNF may contain epsilon terms, written with the choice
binder: `@+[X] : p(X)` is `eps X. p(X)`.

## How it works

**Translation.** An epsilon term `eps x. A` denotes some value that satisfies
`A`, if there is one. So the quantifiers can be replaced:

```
? [X] : A(X)   becomes   A(eps x. A)
! [X] : A(X)   becomes   A(eps x. ~A)
```

The problem, with its conjecture negated, becomes a set of formulas without
quantifiers or variables. The critical formulas `A(t) => A(eps x. A)`, for any
term `t`, say what an epsilon term means. The problem is proved when finitely
many of them make the set propositionally unsatisfiable.

**Strategies.** They differ in how they find the critical formulas. By default
eight run side by side, and the first proof wins. Problems with equality and
higher-order problems have eight of their own.

| Strategy | |
|---|---|
| `fifo`, `cost` | **Instance generation.** A SAT solver gives a model of the formulas so far. Two literals it makes true that clash under a unifier call for new critical formulas, and the solver runs again. The two strategies differ in the order in which they look at literals. |
| `unit` | **Unit-resulting resolution.** Derives single literals. Very fast, and complete for Horn problems, but not in general. |
| `eres` | **Epsilon resolution.** Ordered resolution with selection on clauses. |

`eres` selects the heaviest negative literal of a clause; with `eres:head`, a
clause whose positive literal is above all its other literals resolves on that
literal alone instead, as Vampire does, so that Horn rules compose. Of every
nine clauses it takes, `eres:aN` takes N by age instead of one, and `eres:depth`
measures age in inference steps from the input rather than in clauses kept.

In `unit` and `eres` a variable of a clause is shorthand for an epsilon term.
A resolution step unifies as usual; the unifier says which critical formulas
take each premise from its epsilon terms to the instance used. When the search
ends, the critical formulas of the steps that led to the refutation are the
proof.

**Equality** is built into every strategy: superposition, and rewriting with
unit equations. `fifo` and `cost` superpose the literals that the SAT model
makes true, and keep the model consistent with equality (Inst-Gen-Eq). Such a step needs, besides critical formulas, equality lemmas like
`a != b | ~ p(a) | p(b)`: clauses without variables that are valid in logic
with equality, each checked by congruence closure. A strategy named with
`:axioms`, as in `fifo:axioms`, instead treats equality as an ordinary predicate
with its axioms, which epic adds. Some problems are much easier that way: the
eight strategies for problems with equality include `cost:axioms` and
`unit:neg:axioms`. An equation that defines a function symbol, as
`implies(X,Y) = or(not(X),Y)`, gives the symbol a weight in the term order
under which the equation rewrites the symbol away, as Vampire's definition
elimination does.

**Higher-order logic** is encoded in first-order logic. An application `F @ X`
of a variable becomes `ap(F,X)`, or `holds(ap(F,X))` as a formula, and a lambda
term becomes a symbol, over its free variables, with an equation that defines
it: `^ [X] : (f @ X @ Y)` is `lam1(Y)`, with `ap(lam1(Y),X) = f(X,Y)`.
Extensionality and choice are axioms. So a critical formula may have a function or a predicate
as its witness. The encoding drops the types; epic checks that a proof holds
with them before it answers.

A witness is often a lambda term that is not in the problem:

- Strategies named with `:lam`, as in `eres:lam`, try a limited number of lambda
  terms of common shapes, and of shapes that the formulas of the problem
  suggest. `eres` unfolds their definitions like beta-reduction. `fifo` and
  `cost` first try those that contradict the SAT model.
- `eres:pattern` makes lambda terms as it goes: where a variable applied to
  arguments meets a term, those that unify the two, as in pattern unification.

## Proofs

A proof is a TSTP derivation from the formulas of the problem to `$false`. This
one is of the drinker paradox, in `examples/drinker.p`:

```
fof(goal,conjecture,(? [X] : (d(X) => (! [Y] : d(Y)))),file('examples/drinker.p',goal)).
fof(f1,negated_conjecture,~ (? [X] : (d(X) => (! [Y] : d(Y)))),inference(negate_conjecture,[status(cth)],[goal])).
fof(f2,plain,! [X1] : ? [Y] : ((? [X0] : (d(X0) => d(X1))) => (d(Y) => d(X1))),introduced(tautology,[],[])).
fof(f3,plain,! [X1] : ((? [X0] : (d(X0) => d(X1))) => (d(eps1(X1)) => d(X1))),inference(skolemize,[status(esa),new_symbols(skolem,[eps1]),skolemize(Y,eps1(X1))],[f2])).
fof(f4,plain,? [Y] : ((? [X0] : ~ d(X0)) => ~ d(Y)),introduced(tautology,[],[])).
fof(f5,plain,((? [X0] : ~ d(X0)) => ~ d(eps0)),inference(skolemize,[status(esa),new_symbols(skolem,[eps0]),skolemize(Y,eps0)],[f4])).
fof(f6,plain,~ (d(eps1(eps0)) => d(eps0)),inference(epsilon_translation,[status(thm)],[f1,f5])).
fof(f7,plain,((d(eps0) => d(eps0)) => (d(eps1(eps0)) => d(eps0))),inference(critical_instance,[status(thm)],[f3])).
fof(f8,plain,$false,inference(propositional_refutation,[status(thm)],[f6,f7])).
```

`f3` and `f5` are the axioms of the two epsilon terms, `f6` is the negated
conjecture without quantifiers, and `f7` is the one critical formula needed.

The refutation is checked by reverse unit propagation, with a checker that
shares no code with the SAT solver. If time runs out first, the proof says
that it was not checked. `tools/check-proof.py` checks every step of a printed
proof with another prover, Vampire by default. In a higher-order problem, the
steps that encode the formulas in first-order logic are not checked.

## Results

TPTP v10.0.0, the equality-free FOF and CNF problems that are theorems or
unsatisfiable: 10 s and 4 GB per problem, eight strategies on eight threads of
an Intel i5-13600H.

| TPTP rating | Problems | Proved | |
|---|---|---|---|
| 0.00 | 1521 | 1507 | 99.1% |
| 0.01 to 0.20 | 543 | 537 | 98.9% |
| 0.21 to 0.40 | 467 | 417 | 89.3% |
| 0.41 to 0.60 | 215 | 139 | 64.7% |
| 0.61 to 1.00 | 257 | 13 | 5.1% |
| **all** | **3003** | **2613** | **87.0%** |

All but five of the proofs were checked within the time limit. KRS180+1 is
left out: its listed status, Theorem, is wrong. The rating-0 problems were run
with commit `3b7f8cf` and the others with `377dd8d`.

With equality, under the same conditions, commit `c44defb` proves 5329 of the
10270 FOF and CNF problems that are theorems or unsatisfiable (51.9%), and 983
of the 1084 of rating 0 (90.7%). Every proof passed the check. Of the 4941 not
proved, 2086 ran out of memory.

`tools/bench.py` runs the benchmark (Linux with systemd, and a copy of TPTP),
with `--equality` for the problems with equality:

```
tools/bench.py --tptp /path/to/TPTP-v10.0.0
```

## Source

| Module | |
|---|---|
| `tptp/`, `problem` | reading problems, equality axioms |
| `store` | terms, formulas and epsilon terms, shared and hash-consed |
| `hol/` | from higher-order to first-order logic |
| `translate` | from quantifiers to epsilon terms |
| `refutation` | the SAT problem, the critical formulas, the certified proof |
| `strategy`, `run` | the strategies, and running them side by side |
| `instgen/` | `fifo` and `cost` |
| `unit/`, `eres/` | the resolution strategies |
| `rewrite` | rewriting with unit equations |
| `euf` | equality lemmas: congruence closure |
| `clausify`, `order`, `subsume`, `unify`, `under`, `index/` | what those are made of |
| `cnf`, `check` | propositional clauses, and the proof checker |
| `proof` | printing proofs |

`cargo test --release` runs the unit tests, then epic on the problems of
`examples/`, as `tests/expected.txt` says.

The tag `with-resolution` marks the last version with strategies that search
in other calculi and read their proofs back as critical formulas.

## Licence

[CeCILL](https://cecill.info/) 2.1 (see `LICENSE`), a free software licence compatible with
the GNU GPL.
