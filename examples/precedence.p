% An equation between two ground terms of the same weight, which the
% precedence orients. By default symbols compare by arity, then in the
% order they occur: g is above f, the goal ~p(g(a)) is rewritten to
% ~p(f(a)). With `prec=revocc` (the first symbol greatest) or
% `prec=arity-goal` (the symbols of the goal, p, g and a, below the
% others), f is above g and the axiom p(f(a)) is rewritten to p(g(a)).
cnf(e, axiom, f(a) = g(a)).
cnf(p, axiom, p(f(a))).
cnf(goal, negated_conjecture, ~ p(g(a))).
