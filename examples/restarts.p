% Learning restarts (fifo:learnN, cost:learnN): z < s^6(z) by a
% transitive rule. With learn10 the search starts again from the most
% general instances after 10 instances, then 20, 40 ...: 5 restarts, and
% the proof comes from the critical formulas that the SAT problem kept
% (6 instances at the end instead of 248 without restarts).
cnf(base, axiom, ~le(X,Y) | lt(X,s(Y))).
cnf(step, axiom, ~lt(X,Y) | ~lt(Y,Z) | lt(X,Z)).
cnf(refl, axiom, le(X,X)).
cnf(goal, negated_conjecture, ~lt(z,s(s(s(s(s(s(z)))))))).
