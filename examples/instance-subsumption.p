% Simplification of new instances (fifo:subs, cost:subs): an instance
% that is a tautology, as ~r(a,a) | ~r(a,f(f(a))) | r(a,f(f(a))), or
% that a shorter one subsumes, as r(f(f(a)),f(f(f(a)))) | ~r(...) by
% the unit `step`, is not added: 48 instances instead of 62 (with -v:
% tautologies 6, subsumed 3).
cnf(trans, axiom, ~r(X,Y) | ~r(Y,Z) | r(X,Z)).
cnf(step, axiom, r(X,f(X))).
cnf(sym, axiom, ~r(X,Y) | r(Y,X)).
cnf(goal, negated_conjecture, ~r(f(f(a)),a)).
