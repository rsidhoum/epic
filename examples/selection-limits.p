% Limits on selection (eres:smaxN, eres:sposN). The rule has four
% literals: with smax3 nothing is selected in it, and it infers on its
% maximal literal s(X) (s is last in the precedence) with the goal,
% instead of on a negative literal with the facts. The goal has no
% positive literal: with spos1 nothing is selected in it either, and it
% infers on its maximal literal ~s(X) (t is first in the precedence),
% where the default selects ~t(X).
cnf(t1, axiom, t(a)).
cnf(p1, axiom, p(a)).
cnf(p2, axiom, p(b)).
cnf(p3, axiom, p(c)).
cnf(q1, axiom, q(a)).
cnf(q2, axiom, q(b)).
cnf(r1, axiom, r(a)).
cnf(r2, axiom, r(b)).
cnf(r3, axiom, r(c)).
cnf(rule, axiom, ~p(X) | ~q(X) | ~r(X) | s(X)).
cnf(goal, negated_conjecture, ~s(X) | ~t(X)).
