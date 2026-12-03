# epic — a SAT-based prover for the epsilon calculus

`epic` proves first-order problems (TPTP FOF and CNF, without equality) by
translating them into **quantifier-free epsilon formulas** and searching for
the **critical instances** that make them propositionally unsatisfiable. The
input may also contain epsilon terms directly, written with the TPTP choice
binder `@+[X] : phi`. Every proof is a list of critical formulas
`A(t) => A(eps x. A)`, re-checked by an independent unit-propagation checker.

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
seems, and no order wins everywhere. So two strategies run side by side in
one process, each on its own copy of the problem: one expands literals in
the order they were selected, the other alternates the cheapest and the
oldest. The strategy that has used less time takes the next round, and
the first proof wins.

If the SAT problem becomes unsatisfiable, the input is refuted. If the
search runs out of conflicts, it stops with **GaveUp**. epic never claims
that a formula is not a theorem.

**Certification** (`src/check.rs`). A core of the critical instances is
extracted with solver assumptions. Each one is rebuilt by the single trusted
constructor `Store::critical` and re-encoded from scratch. A small CDCL
solver proposes lemmas, and a reverse-unit-propagation checker accepts the
refutation only if every lemma it uses follows by unit propagation. The proof
reports whether it was checked.

## Usage

```
epic [options] FILE
  -t, --time SECONDS    time limit (default 300, 0 = none)
  --batch N             most instances added between two SAT calls (default 2048)
  --age-ratio N         cheapest candidates taken per oldest one (default 1)
  --max-weight N        largest witness term considered (default 400)
  --queue LIST          order in which new literals are expanded: fifo, cost,
                        or both as fifo,cost to run the two side by side (default)
  --tptp-root DIR       where include() files are looked up (also $TPTP)
  --no-certify          do not re-check the propositional refutation
  --no-proof            do not print the proof
  -v, --verbose         print statistics
  --trace               print every critical instance as it is added (stderr)
```

Output follows the SZS conventions: `Theorem` / `Unsatisfiable` with a proof,
`GaveUp`, `Timeout`, `Inappropriate` (equality, typed formulas) or
`SyntaxError`. A watchdog thread prints `Timeout` and exits at the time limit
whatever the prover is doing.

Example (`examples/drinker.p`):

```
% SZS status Theorem for drinker
% SZS output start Proof for drinker
% Epsilon types (X0 is bound, X1..Xn are parameters):
%   eps0 := @+[X0] : ~d(X0)
%   eps1(X1) := @+[X0] : (d(X0) => d(X1))
% Translated refutation set:
input(goal, negated_conjecture, ~(d(eps1(eps0)) => d(eps0))).
% Critical instances A(t) => A(eps x. A), 1 of 2 generated:
critical(c1, eps(eps1(eps0)), witness(eps0), ((d(eps0) => d(eps0)) => (d(eps1(eps0)) => d(eps0)))).
% Propositional refutation: 5 clauses, checked by reverse unit propagation (0 lemmas).
% SZS output end Proof for drinker
```

## Tests

`cargo test --release` runs the unit tests (RUP checker, canonical epsilon
terms) and every problem in `examples/` against `tests/expected.txt`: 44
problems, including Pelletier 18–46 (all 27 theorems proved and checked),
non-theorems that must give up, raw epsilon inputs, and inputs that must be
rejected.

## Results

### TPTP, equality-free problems

All 3004 problems of TPTP v10.0.0 that are equality-free FOF or CNF with
status Theorem, Unsatisfiable or ContradictoryAxioms. Each problem got 5 s on
one core, with 14 problems at a time on a 16-core machine. Vampire 5.1.2
(upstream master `ace336e`, `--mode casc`, one core) ran under the same
conditions.

| Class | Problems | epic | Vampire | both | epic only |
|---|---|---|---|---|---|
| FOF_THM_RFO_NEQ | 1305 | 786 | 1133 | 780 | 6 |
| CNF_UNS_RFO_NEQ | 1131 | 645 | 928 | 641 | 4 |
| CNF_UNS_EPR_NEQ | 535 | 383 | 459 | 376 | 7 |
| FOF_UNS_RFO_NEQ | 27 | 25 | 25 | 25 | 0 |
| FOF_CAX_RFO_NEQ, FOF_THM_EPR_NEQ | 6 | 5 | 6 | 5 | 0 |
| **Total** | **3004** | **1844** | **2551** | **1827** | **17** |

- Every answer was Theorem, Unsatisfiable or Timeout: no GaveUp, no crash.
- Most proofs are quick: 1435 of the 1844 took under 0.1 s, 1747 under 1 s.
- Running the two strategies side by side solves 1844 problems; the first
  strategy alone solves 1839 and the second alone 1832. Their two separate runs solve
  1866 between them at 5 s each, so a longer time limit should widen the gain.
- The problems only epic solves include SYN121-1, SYN250-1, PUZ031+2,
  MED005+1, COM005-1 and SWV420-1.005.
- Vampire's one CounterSatisfiable answer, KRS180+1, is right: its TPTP
  status (Theorem) is wrong in v10.0.0, because the predicate `status` is
  unconstrained in `Axioms/KRS001+1.ax`.
- Random formula fuzzing (about 1450 small formulas) found no wrong
  answer: every theorem was proved and every non-theorem gave up.

### CASC-30 problems

The problems of the last CASC (CASC-30, 2025) that are in epic's scope: FNE
(FOF without equality, 100 problems) and EPU (unsatisfiable EPR, 100
problems, 42 of them with equality). Each problem got 30 s on one core,
compared with 240 s at the competition. Prover9 1109a is CASC's fixed
reference system. iProver 3.9.3 was built without Z3 and ran its FOF
schedule on one core.

| Prover | FNE /100 | EPU /100 | FEQ (with equality) /400 |
|---|---|---|---|
| epic | 16 | 8 | not supported |
| Prover9 1109a | 28 | 9 | 113 |
| iProver 3.9.3 | 51 | 45 | 152 |
| Vampire 5.1.2 | 65 | 55 | 317 |

On these hard problems epic is below the reference prover. It solves no
problem that all three others miss, though it does solve 9 FNE problems that
Prover9 misses. The FOF division is 80% problems with equality.

## Limitations and next steps

- No equality. Problems with `=` are answered `Inappropriate`; the
  equality axioms could be added as an option. In EPR problems the
  equality is often only between constants (`true != false`), where the
  axioms would cost little.
- Proofs are printed as critical formulas, not as a TSTP derivation, which
  CASC requires before it counts a solution.
- Wide clauses are expensive: an instance of a block of n universal
  quantifiers is a chain of n critical formulas whose bodies hold the nested
  epsilon terms of the rest of the block.
- Problems with one predicate and deep terms (condensed detachment, `LCL`)
  spend most of their time unifying literals, even with the index.
- GaveUp is sound but uninformative: there is no model output.
