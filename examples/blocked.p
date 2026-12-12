% Blocked clauses (eres:bce): `twin` is blocked by p(X), as its only
% partner ~p(a), in `back`, resolves with it to ~q(a) | q(a), a
% tautology; then `back` has no partner left. No predicate is pure.
% The successor rule is blocked by s(f(X)) too: its partner ~s(k) does
% not unify with it. The rest stays: fact, rule, goal.
cnf(twin, axiom, p(X) | ~q(X)).
cnf(back, axiom, ~p(a) | q(a)).
cnf(fact, axiom, r(k)).
cnf(rule, axiom, ~r(X) | s(X)).
cnf(succ, axiom, ~s(X) | s(f(X))).
cnf(goal, negated_conjecture, ~s(k)).
