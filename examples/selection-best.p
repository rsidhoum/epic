% Literal selection by Vampire's literal comparators (eres:s2, s3, s4,
% s10). In r1, r(f(X,Y)) is heaviest and alone maximal: s2 and s10 take
% it, and the rule applies forward to the facts. s3 and s4 take ~q(g(X)),
% which has no variable as argument and the fewest variables. The
% default takes ~p(X,Y), here the last of the heaviest negative literals.
cnf(r1, axiom, ~p(X, Y) | ~q(g(X)) | r(f(X, Y))).
cnf(r2, axiom, ~r(f(X, Y)) | s(X)).
cnf(f1, axiom, p(a, b)).
cnf(f2, axiom, p(b, b)).
cnf(f3, axiom, p(c, a)).
cnf(f4, axiom, q(g(a))).
cnf(f5, axiom, q(g(c))).
cnf(goal, negated_conjecture, ~s(c)).
