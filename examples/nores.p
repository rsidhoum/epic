% No binary resolution (eres:nores), with unit-resulting resolution
% (eres:urr), as Vampire's br=off with urr=on: `rule` and p(a) give
% q(f(a)) by urr, superposition with f(X) = g(X) gives q(g(a)), and
% unit deletion by the goal ends it. With nores alone the search gives
% up: nothing resolves ~p(X) with p(a).
cnf(fg, axiom, f(X) = g(X)).
cnf(rule, axiom, ~p(X) | q(f(X))).
cnf(fact, axiom, p(a)).
cnf(goal, negated_conjecture, ~q(g(a))).
