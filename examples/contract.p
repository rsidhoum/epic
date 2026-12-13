% Contraction of the waiting clauses (eres:contract1): t(a) | u(a) and
% q(a) | r(a), from c1 with c2 and c3, wait when the units c4, c5 and c6
% become active. The pass after the input clauses deletes t(a) | u(a),
% which t(X) subsumes, and derives q(a) | r(a) again: ~r(a) and ~q(a)
% delete both its literals, and the empty clause is derived.
cnf(c1, axiom, p(a)).
cnf(c2, axiom, ~p(X) | t(X) | u(X)).
cnf(c3, axiom, ~p(X) | q(X) | r(X)).
cnf(c4, axiom, t(X)).
cnf(c5, axiom, ~r(a)).
cnf(c6, negated_conjecture, ~q(a)).
