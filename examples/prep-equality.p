% The input clauses simplified by each other (eres:prep), with native
% equality: f(X) = g(X) deletes f(a) != g(a) from `b`, and g(b) != f(b)
% from `c` with its sides swapped (the proof needs symmetry, a lemma);
% `d` resolves r(X) away from `e`, which becomes s(X) | X = k.
cnf(a, axiom, f(X) = g(X)).
cnf(b, axiom, f(a) != g(a) | p(a)).
cnf(c, axiom, g(b) != f(b) | q(b)).
cnf(d, axiom, r(X) | s(X) | X = k).
cnf(e, axiom, ~r(X) | s(X) | X = k).
cnf(goal, negated_conjecture, ~p(a) | ~q(b) | ~s(c)).
cnf(goal2, negated_conjecture, c != k).
