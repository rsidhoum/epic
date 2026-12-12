% Predicate elimination (eres:pe): `r` occurs once in `fact` and once in
% `up`, which resolve into mid(k); then `mid` occurs once in mid(k) and
% once in `down`, which resolve into s(k). Each resolvent replaces the
% two clauses. `s` occurs twice in `succ`: it stays. Left: s(k), succ
% and goal, from which the search derives the empty clause.
cnf(fact, axiom, r(k)).
cnf(up, axiom, ~r(X) | mid(X)).
cnf(down, axiom, ~mid(X) | s(X)).
cnf(succ, axiom, ~s(X) | s(f(X))).
cnf(goal, negated_conjecture, ~s(f(f(k)))).
