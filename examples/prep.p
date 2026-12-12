% The input clauses simplified by each other (eres:prep). `fact` deletes
% ~p(a) from `rule`, whose rest q(X) | r(X) subsumes `weak`; `left`
% resolves ~q(X) away from `right`, which becomes t(X) and subsumes
% `left`; `twice` condenses to u(a). With t(X) and u(a), the goal is
% ~v(c), which the search resolves with `vw` and `w`.
cnf(fact, axiom, p(a)).
cnf(rule, axiom, ~p(a) | q(X) | r(X)).
cnf(weak, axiom, q(b) | r(b) | s(b)).
cnf(left, axiom, q(X) | t(X)).
cnf(right, axiom, ~q(X) | t(X)).
cnf(twice, axiom, u(X) | u(a)).
cnf(vw, axiom, v(X) | ~w(X)).
cnf(w, axiom, w(c)).
cnf(goal, negated_conjecture, ~t(c) | ~u(a) | ~v(c)).
