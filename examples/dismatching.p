% Dismatching constraints (fifo:dism, cost:dism): r is the transitive
% closure of e along a, f(a), f(f(a)) ... The instances of `step` that
% the conflicts of an instance ask for, after it asked for a more general
% one, are left to that one: fewer instances (38 instead of 50).
cnf(base, axiom, ~e(X,Y) | r(X,Y)).
cnf(step, axiom, ~e(X,Y) | ~r(Y,Z) | r(X,Z)).
cnf(e1, axiom, e(a,f(a))).
cnf(e2, axiom, e(f(X),f(f(X)))).
cnf(goal, negated_conjecture, ~r(a,f(f(f(f(f(a))))))).
