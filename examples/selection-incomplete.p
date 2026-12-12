% Selection of the best literal alone (eres:s1002, s1003, s1004, s1010),
% which is not complete. In r1, q(f(f(Y))) is the best literal by the
% rankings of 2, 3, 4 and 10 (heaviest, no variable as argument), but
% ~p(X) is maximal too: s2, s3, s4 and s10 take ~p(X), as the maximal
% literals are not all better than it; s1002 ... take q(f(f(Y))) alone.
cnf(r1, axiom, ~p(X) | q(f(f(Y)))).
cnf(r2, axiom, ~q(f(f(X))) | ~p(X) | r(X)).
cnf(f1, axiom, p(a)).
cnf(f2, axiom, p(b)).
cnf(f3, axiom, p(c)).
cnf(goal, negated_conjecture, ~r(b)).
