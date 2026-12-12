% Unit-resulting resolution (eres:urr): `rule` and the units resolve away
% all its literals but q(X, Z) at once, `step` twice with other values,
% into q(U, f(f(U))), which the goal resolves with: the search ends
% before resolution has a clause to give.
cnf(rule, axiom, ~p(X, Y) | ~p(Y, Z) | ~r(Z) | q(X, Z)).
cnf(step, axiom, p(U, f(U))).
cnf(r, axiom, r(V)).
cnf(goal, negated_conjecture, ~q(a, f(f(a)))).
