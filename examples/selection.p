% Literal selection (eres:sN): the selection functions take different
% literals of r1 and r2. In r1, ~p and ~q weigh the same and ~q is above
% ~p (q comes later in the precedence): the default takes the last of
% the heaviest negative literals, ~p; s1 the negative literal above the
% others, ~q. In r2, s(f(X)) alone is maximal: s21 takes it, the default
% ~r. s0 takes every literal.
cnf(f1, axiom, p(a)).
cnf(r1, axiom, ~q(X) | ~p(X) | r(X)).
cnf(r2, axiom, ~r(X) | s(f(X))).
cnf(r3, axiom, ~s(X) | t(X)).
cnf(f2, axiom, p(c)).
cnf(f3, axiom, p(e)).
cnf(f4, axiom, p(h)).
cnf(f5, axiom, q(a)).
cnf(goal, negated_conjecture, ~t(f(a))).
