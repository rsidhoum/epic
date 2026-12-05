% Needs factoring: no binary resolvent of the two clauses is shorter than
% they are, but p(X) | p(Y) factors to p(X).
cnf(a, axiom, p(X) | p(Y)).
cnf(b, negated_conjecture, ~p(X) | ~p(Y)).
