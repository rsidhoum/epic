% Unit deletion by waiting unit clauses (eres:kdel): q(a), from c1 and c2,
% waits when ~q(a) | s(a) comes from c3 and c4; it deletes ~q(a), and is
% made at once to be a premise. The input unit ~s(a), not given yet,
% deletes s(a): the empty clause comes before either unit is given.
cnf(c1, axiom, p(a)).
cnf(c2, axiom, ~p(X) | q(X)).
cnf(c3, axiom, r(a)).
cnf(c4, axiom, ~r(X) | ~q(X) | s(X)).
cnf(c5, negated_conjecture, ~s(a)).
