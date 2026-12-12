% A negative selection number selects positive literals where the
% positive one selects negative ones (eres:s-22: the heaviest positive
% literal, else the maximal ones). On Horn rules that is the head: the
% goal resolves with the rules backward, while the default, which
% selects a literal of the body, resolves the facts with the rules
% forward, deriving paths the goal does not need.
cnf(r1, axiom, ~edge(X, Y) | path(X, Y)).
cnf(r2, axiom, ~edge(X, Y) | ~path(Y, Z) | path(X, Z)).
cnf(e1, axiom, edge(a, b)).
cnf(e2, axiom, edge(b, c)).
cnf(e3, axiom, edge(c, d)).
cnf(e4, axiom, edge(d, e)).
cnf(e5, axiom, edge(e, f)).
cnf(e6, axiom, edge(f, g)).
cnf(goal, negated_conjecture, ~path(a, c)).
