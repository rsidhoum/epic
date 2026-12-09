% Unsatisfiable, but no unit-resulting step applies: every clause has two
% literals and there is no unit clause. `unit` gives up; `fifo`, `cost` and
% `eres` prove it.
cnf(a, axiom, p(X) | q(X)).
cnf(b, axiom, ~ p(X) | q(X)).
cnf(c, axiom, p(X) | ~ q(X)).
cnf(d, axiom, ~ p(c) | ~ q(c)).
