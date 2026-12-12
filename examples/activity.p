% Literal activity (fifo:act4, cost:act4): the most general instance of
% r2 selects ~path(X,Y), which has many partners. Once that literal has
% made 4 instances, the instance selects ~path(Y,Z), true in the model
% too: 35 instances in 4 rounds instead of 102 in 7.
cnf(r1, axiom, ~edge(X, Y) | path(X, Y)).
cnf(r2, axiom, ~path(X, Y) | ~path(Y, Z) | path(X, Z)).
cnf(e1, axiom, edge(a, b)).
cnf(e2, axiom, edge(b, c)).
cnf(e3, axiom, edge(c, d)).
cnf(e4, axiom, edge(d, e)).
cnf(e5, axiom, edge(e, f)).
cnf(e6, axiom, edge(f, g)).
cnf(e7, axiom, edge(g, h)).
cnf(goal, negated_conjecture, ~path(a, h)).
