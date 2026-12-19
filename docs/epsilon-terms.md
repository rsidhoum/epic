# Problems with epsilon terms

A problem may have epsilon terms of its own: `@+[X] : F` is the term
`eps x. F`, an element that satisfies `F` if some element does. εpic
then reads the problem as formulas of the epsilon calculus, not as the
translation of a first-order problem.

```
fof(c1, axiom, p(@+[X] : ~ (p(X) | q(X)))).
fof(c2, axiom, ~ p(@+[X] : p(X))).
```

With `e = eps x. ~ (p(x) | q(x))` and `d = eps x. p(x)`, these are `p(e)`
and `~ p(d)`. One critical formula refutes them: `p(e) => p(d)`, of the
term `d` at `e` (`examples/eps-schema.p`).

## What such a problem means

A proof is what it always is: critical formulas `A(t) => A(eps x. A)`
that, with the formulas of the problem, are propositionally
unsatisfiable. Quantifiers are replaced by their epsilon terms as in
any problem (`! [X] : F` is `F` at `eps x. ~ F`), also a quantifier in
the body of an epsilon term.

The calculus is intensional. Two epsilon terms are the same term when
they differ only by the names of their bound variables
(`examples/eps-alpha.p`), and the instance of an epsilon term is the
epsilon term of the instance (`examples/eps-subst.p`). Two terms with
equivalent bodies are two terms, which may choose different elements:
`eps x. (p(x) & q(x))` and `eps x. (q(x) & p(x))` are not
interchangeable, and εpic gives up on `examples/eps-intensional.p`.

## The schema of an epsilon term

An epsilon term may stand anywhere: outside its own body, in the body
of another term, under a quantifier. Under a quantifier a refutation
may need a critical formula of a term that the problem does not have:

```
fof(a1, axiom, r(c, a)).
fof(a2, axiom, ! [Z] : ~ s(@+[Y] : r(Y, Z))).
fof(a3, axiom, ! [Y, W] : (r(Y, W) => s(Y))).
```

With `E(z) = eps y. r(y,z)`, the refutation takes `Z := a` and the
critical formula `r(c,a) => r(E(a),a)` of the term `E(a)`
(`examples/eps-parameter.p`). The critical formulas of all the terms
`E(t)` are the instances of one formula, the *schema* of the term
`E(Z)`:

```
! [Z,Y] : (r(Y,Z) => r(E(Z),Z))
```

εpic adds to the problem the schema of each of its epsilon terms, closed
over the variables of the term (a closed term has the schema
`! [Y] : (A(Y) => A(e))`). The terms that get one are the terms written
in the problem and the epsilon terms in their bodies: nested terms, and
the terms of the quantifiers of a body (`examples/eps-nested-schema.p`,
`examples/eps-quantifier-body.p`). A term that is an instance of
another one needs no schema of its own. The schemas are built as terms
and never written: the epsilon term of a quantifier has its body once
per occurrence of its variable, and those of a block of four
quantifiers are far too long to write
(`examples/eps-quantifier-body-block.p`).

The formulas of the problem are refuted by critical formulas exactly
when, with these schemas, they are unsatisfiable in first-order logic,
each epsilon term read as a function term `eps_k(..)`. So every search
reads the epsilon terms of the problem as plain function terms and the
schemas as formulas: it needs no rule of its own for them, and it finds
a refutation when it finds one of that first-order problem. (Its terms,
written out, can be very large: eres and unit keep them while they are
small as dags, see below.)

A schema is no assumption. Translated as a formula is,
`! [Z,Y] : (A(Y,Z) => A(E(Z),Z))` becomes `A(ty,tz) => A(E(tz),tz)`,
where `tz` and `ty` are the epsilon terms of its quantifiers: this is
the critical formula of the term `E(tz)` at `ty`. A proof has it as a
critical formula, checked as the others are, and the leaves of the
proof are the formulas of the file. `-v` gives the number of schemas
(`schemas of epsilon terms 2`), and `--print-translation` lists them
among the critical formulas.

`--print-clauses` prints that first-order problem in clausal form: the
clauses of the formulas, then those of the schemas, with a function
symbol for each kind of epsilon term and a comment line that says what
it stands for. A schema is an axiom of the choice operator `@+`, which
the problem uses: its source is `introduced(theory,[theory(choice)],[])`.
Another prover can read the clauses: without equality, they are
unsatisfiable exactly when the problem has a proof.

```
cnf(c1,plain,(r(c,a)),inference(clausify,[status(esa)],[a1])).
cnf(c2,plain,(~ s(eps0(X0))),inference(clausify,[status(esa)],[a2])).
cnf(c3,plain,(~ r(X0,X1) | s(X0)),inference(clausify,[status(esa)],[a3])).
cnf(c4,plain,(~ r(X0,X1) | r(eps0(X1),X1)),introduced(theory,[theory(choice)],[])).
% eps0(X1) = @+[X0] : r(X0,X1)
```

## What is not covered

- **Equality.** In a problem with epsilon terms, equality is a
  predicate with its axioms, and for each epsilon term written in the
  problem the formula that says that equal parameters make equal terms
  (`examples/eps-equality.p`). No search is known to be complete on
  such problems.
- **Models.** εpic reports no model of a problem with epsilon terms:
  the searches that build models give up. `GaveUp` says that no proof
  was found, never that there is none.
- **Formulas with many nested quantifiers.** In such a problem the
  epsilon term of a quantifier of the problem has one parameter per
  occurrence of each outer variable and constant, so that it is the term
  of the calculus, and the number of parameters grows very fast with the
  number of nested quantifiers and with these occurrences. A formula
  with seven nested quantifiers, or with six whose variables occur twice
  each, is not translated in reasonable time or memory, and four can be
  too many: an epsilon term whose body has four nested quantifiers, the
  innermost variable occurring three times, once beside a constant,
  takes more than 2 GB to translate (12 MB without the constant).
  `--memory-limit` is not read during the translation (search.md): cap
  the memory of the process from outside. The epsilon terms that εpic
  makes of its own formulas (those of the quantifiers of a schema, those
  of the variables of a derived clause) stand for arbitrary elements and
  do not have this cost (`examples/eps-variables.p`,
  `examples/eps-clause-variables.p`).
- **Large clauses in eres and unit.** In a problem with epsilon terms,
  the terms of the inner quantifiers of a block have those of the outer
  ones as parameters, at each occurrence: with four alternating
  quantifiers, written out, a clause can have hundreds of thousands of
  symbols or more, though it has only a few dozen distinct subterms,
  which εpic shares. eres and unit keep such a clause (a fact or rule,
  in unit): in a first-order problem with epsilon terms of its own, they
  leave out only the clauses that are also large as dags, with more than
  50000 distinct subterms, or more than 2^23 (8388608) distinct subterms
  and argument places together, and their walks visit each shared
  subterm of a large clause once. So both prove the problems where the
  block is in the body of an epsilon term
  (`examples/eps-quantifier-body-alternation.p` and
  `examples/eps-quantifier-body-cycle.p`: the clauses of its schema) or
  in any formula of the problem (`examples/eps-unrelated-block.p`, where
  the epsilon term is not even used, and
  `examples/eps-unrelated-block-wide.p`, whose innermost epsilon term has
  1.3 million parameters). `-v` counts the clauses larger than 50000
  symbols as trees that they kept (`kept_large`). Still left out: the
  clauses too large as dags, and in higher-order problems and problems
  without epsilon terms of their own, every clause over 50000 symbols as
  a tree. fifo and cost prove all four as well, and so does the default
  portfolio. `--print-clauses`, which writes the clauses
  out, refuses such a problem (`a clause is too large`).
- **Long proofs.** A printed proof writes the epsilon terms out: the
  proof of `examples/eps-unrelated-block.p` has 37 MB, and with five
  nested quantifiers it does not fit in 2 GB. `--no-proof` prints the
  status alone.
- **Speed.** An epsilon term anywhere in a problem changes how all its
  formulas are read (one parameter per occurrence, equality as a
  predicate) and adds schemas, which the searches instantiate: a search
  can be much slower than on the same problem without the term. fifo
  proves `examples/cd.p` at once, and not in five seconds once the
  formula `qq0(@+[X] : qq0(X)) | ~ qq0(@+[X] : qq0(X))` is added.
- **Very many epsilon terms.** A problem where more than 2000 terms
  would get a schema gets none (`-v`: `schemas of epsilon terms too
  many`), and the searches read it as they did before there were
  schemas: they may miss a refutation that needs a critical formula as
  the one of `E(a)` above. A term that is an instance of another one
  does not count: any number of terms `E(c1)`, `E(c2)`, ... and `E(Z)`
  under a quantifier make one schema. A problem with more than 200000
  epsilon terms to read on the way gets none either.
- **Higher-order problems** (`thf`) get no schemas.
