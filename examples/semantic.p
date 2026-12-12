% The semantic filter (eres:semf): every predicate is read as false
% unless a clause kept needs it true. `fact` needs a(k), then `rule`
% needs b; nothing needs d or e, so `down`, `up` and `side`, true with
% d and e false, go. No predicate is pure, no clause is blocked.
cnf(fact, axiom, a(k)).
cnf(rule, axiom, ~a(X) | b(X)).
cnf(down, axiom, ~d(X) | e(X)).
cnf(up, axiom, ~e(X) | d(f(X))).
cnf(side, axiom, ~e(X) | b(X)).
cnf(goal, negated_conjecture, ~b(k)).
