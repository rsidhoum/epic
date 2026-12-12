% Backward subsumption: c1 is active when c2 comes, which subsumes it, so
% c1 is deleted and the resolvent p(a) | r(a) of c1 and c3 is not made.
cnf(c1, axiom, p(a) | q(a)).
cnf(c2, axiom, p(X)).
cnf(c3, axiom, ~q(Y) | r(Y)).
cnf(c4, negated_conjecture, ~p(b)).
