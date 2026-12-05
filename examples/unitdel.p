% Non-Horn, with literals that unit clauses delete: q is a unit, so the
% ~q of every resolvent goes at once.
cnf(c1, axiom, q).
cnf(c2, axiom, ~q | r(X)).
cnf(c3, axiom, ~q | ~r(X) | s(X) | t(X)).
cnf(c4, axiom, ~q | ~s(X)).
cnf(c5, negated_conjecture, ~q | ~t(a)).
