% A case split, a chain and a goal: proved whatever the order in which the
% clauses are given.
cnf(split, axiom, ( p(X) | q(X) )).
cnf(left, axiom, ( ~ p(X) | r(X) )).
cnf(right, axiom, ( ~ q(X) | r(f(X)) )).
cnf(cases, axiom, ( ~ r(X) | s(X) | t(X) )).
cnf(first, axiom, ( ~ s(X) | u )).
cnf(second, axiom, ( ~ t(X) | u )).
cnf(goal, negated_conjecture, ~ u ).
