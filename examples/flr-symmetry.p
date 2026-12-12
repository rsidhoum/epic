% Forward literal rewriting (eres:flr) by a clause alone: `sym` says that
% e(X, Y) holds exactly when e(Y, X) does. e(a, b) is the greater (a is
% met after b), so the resolvent e(b, a) | t(a) of `step` and `fact`
% stays, and the goal ~e(a, b) becomes ~e(b, a) when it is given. Left
% as it was, the goal would never meet the resolvent: sym's resolvent
% e(a, b) | t(a) is rewritten back to e(b, a) | t(a), and the search
% would give up.
cnf(sym, axiom, ~e(X, Y) | e(Y, X)).
cnf(step, axiom, ~s(X) | e(b, X) | t(X)).
cnf(fact, axiom, s(a)).
cnf(goal, negated_conjecture, ~e(a, b)).
cnf(goal2, negated_conjecture, ~t(a)).
