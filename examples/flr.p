% Forward literal rewriting (eres:flr): `there` and `back` say that q(X)
% holds exactly when p(X) does. q is the greater symbol (declared after
% p), so the resolvent q(f(a)) | t(a) of `rule` and `fact` becomes
% p(f(a)) | t(a), from which the goals delete both literals.
cnf(there, axiom, ~p(X) | q(X)).
cnf(back, axiom, p(X) | ~q(X)).
cnf(rule, axiom, ~r(X) | q(f(X)) | t(X)).
cnf(fact, axiom, r(a)).
cnf(goal1, negated_conjecture, ~p(f(a))).
cnf(goal2, negated_conjecture, ~t(a)).
