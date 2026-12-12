% When the SAT solver is called (fifo:batchN, cost:batchN): with batch1
% it is called after every instance, 28 rounds instead of 5 here, for
% the same 40 critical formulas.
cnf(r1, axiom, ~edge(X, Y) | path(X, Y)).
cnf(r2, axiom, ~edge(X, Y) | ~path(Y, Z) | path(X, Z)).
cnf(e1, axiom, edge(a, b)).
cnf(e2, axiom, edge(b, c)).
cnf(e3, axiom, edge(c, d)).
cnf(e4, axiom, edge(d, e)).
cnf(e5, axiom, edge(b, f)).
cnf(e6, axiom, edge(f, g)).
cnf(goal, negated_conjecture, ~path(a, e)).
