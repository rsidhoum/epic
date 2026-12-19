# Proofs

εpic prints a proof as a TSTP derivation from the formulas of the
problem to `$false`, between the lines
`% SZS output start Proof for NAME` and `% SZS output end Proof for NAME`.
Each annotated formula takes one line and comes after the formulas it
cites. `--no-proof` leaves the proof out, `--proof-graph` prints it also
as a DOT graph, and `tools/check-proof.py` checks it step by step with
another prover.

## The records

- **The formulas of the problem** that the refutation uses, with their
  role and the source `file('FILE',NAME)`. The conjectures are negated
  together, by `inference(negate_conjecture,[status(cth)],[...])`.
  The names of a proof are unique. A formula of the problem keeps its
  name, and the other records are numbered (`f1`, `f2`, ..., with a
  prefix that no name of the problem has followed by digits). A formula
  whose name an earlier one has is numbered as well, and its source still
  names it (`examples/duplicate-names.p`).
- **Choice axioms.** An epsilon symbol `epsK` that a step relies on comes
  from a tautology, `introduced(tautology,[],[])`:
  `! [X1..Xn] : ? [Y] : ((? [X0] : A) => A[X0 := Y])`. Its
  Skolemization (`inference(skolemize,[status(esa),new_symbols(skolem,[epsK]),skolemize(Y,epsK(X1..Xn))],[..])`)
  is the choice axiom of the symbol:
  `! [X1..Xn] : ((? [X0] : A) => A[X0 := epsK(X1..Xn)])`.
- **Names.** A large term is named by a definition `tN = term`, or
  `! [X..] : tN(X..) = term` for a term with variables, of role
  `definition` and source
  `introduced(definition,[new_symbols(definition,[tN])],[])`. Epsilon
  terms nest, and written out they can be exponentially larger than the
  graphs that εpic keeps.
- **Translations** (`epsilon_translation`, `thm`). Each formula of the
  problem that the refutation uses, without its quantifiers: a quantifier
  of universal force is instantiated, at its epsilon term; a quantifier
  of existential force is replaced by its epsilon term, from the choice
  axiom of the term. A ground formula without quantifiers is its own
  translation.
- **Critical formulas** (`critical_instance`, `thm`):
  `A(t) => A(epsK(..))`, from the choice axiom of `epsK`.
- **Equality.** The ground clauses valid in logic with equality by
  congruence that the refutation uses (equality lemmas) are leaves of the
  theory of equality: `introduced(theory,[theory(equality)],[])`, an
  internal source `introduced(<intro_type>,<useful_info>,<parents>)` of
  the TPTP syntax of the type `theory`. A lemma that needs the terms
  behind its names is a step, `equality_lemma` (`thm`), from their
  definitions. When the search reads equality as a predicate with its
  axioms (in a problem with epsilon terms of its own, or with the setting
  `axioms`), the instances of the axioms that it uses, and their critical
  formulas, are such lemmas (see below): the axioms are not in the proof.
- **The refutation.** `$false` by `propositional_refutation` (`thm`)
  from the translations, the critical formulas and the lemmas: a set that
  the SAT solver refuted, and that εpic refutes again with the RUP
  checker before it prints the proof. The solver's own refutation is not
  printed.

## Parents

A step lists as parents the formulas that it uses and no others (a rule
of CASC since CASC-J13). `tools/check-proof.py --minimal` checks it: no
parent of a `thm` step can be left out.

- A name is a constant like any other. A step that only mentions it holds
  whatever the name stands for, and does not list its definition. A step
  lists the definition when it reads the term behind the name: when an
  instance of a parent has the term written out where the step has the
  name, or the other way round. A critical formula needs the definition
  of a name where the body of the choice axiom has a term (`t1` in
  `intersection(X1,X0)`), not where it has a variable (`t1` as the
  witness). A translation needs it where the formula of the problem has a
  term, or where it has a variable of existential force, whose epsilon
  term the choice axiom writes out. A variable of universal force can
  take any term, unless a quantifier of existential force binds it in its
  scope: the choice axiom of that quantifier writes out the epsilon term
  of the variable as well (`Z` in `! [X] : ? [Y] : ! [Z] : ..`,
  `examples/nested-force.p`). And the translation needs the definitions
  of the names in the choice axioms, since the formula of the problem
  names no term. An equality lemma needs no definition if it holds by
  congruence on the names, else a set of them of which none can be left
  out (`examples/parents.p`, the formulas of the proof of SEU140+2).
- A translation (but that of the conjectures) or a critical formula that
  is valid in itself needs no parent: it is a leaf,
  `introduced(tautology,[],[])` if it is valid in propositional logic,
  else an equality lemma. εpic sees it by splitting its denial into at
  most 64 branches of literals, each contradictory by congruence closure,
  and gives up after 4096 splits: an equivalence splits into two cases,
  each of which splits both of its sides, so nested equivalences would
  take a time exponential in their depth
  (`examples/nested-equivalences.p`). `--print-translation` still lists
  each formula of the problem with its translation.
  With `-s cost:axioms`, the critical formulas of the axioms of equality
  in the proof of `examples/equality-congruence.p` are such leaves.
- A translation lists the choice axioms of its quantifiers of existential
  force, but not those whose variable does not occur
  (`examples/vacuous.p`).
- The refutation lists the set that the solver refuted, reduced for at
  most a second until none of its members can be left out. A refutation
  that takes longer to reduce may keep some that it does not need.

So a symbol may occur in a step that does not descend from the record
that introduces it: an epsilon symbol in the translation of a formula
whose quantifiers it instantiates, or a name in a critical formula where
it is the witness. The step holds whatever the symbol stands for. An
epsilon symbol has no choice axiom in the proof when no step needs one:
when it only instantiates quantifiers, or only occurs in valid leaves.
The records are printed in an order where a symbol is introduced before
any formula that has it, and a name that no step reads has no definition
in the proof.
