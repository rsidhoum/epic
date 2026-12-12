% Soft assumptions (fifo:soft, cost:soft): each SAT call assumes the
% literals selected in the last model, and gives up those that the
% solver blames for an unsatisfiable answer. The models move less: 53
% critical formulas instead of 62 (with -v: assumed 113, unassumed 22).
cnf(base, axiom, ~e(X,Y) | r(X,Y)).
cnf(step, axiom, ~r(X,Y) | ~e(Y,Z) | r(X,Z)).
cnf(e1, axiom, e(a,g(a))).
cnf(e2, axiom, e(g(X),g(g(X)))).
cnf(goal, negated_conjecture, ~r(a,g(g(g(g(g(a))))))).
