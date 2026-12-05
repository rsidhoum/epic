% Unsatisfiable, but no unit-resulting step applies: every clause has two
% literals and there is no unit clause. `unit` gives up; the model-guided
% search proves it.
cnf(a, axiom, p(X) | q(X)).
cnf(b, axiom, ~ p(X) | q(X)).
cnf(c, axiom, p(X) | ~ q(X)).
cnf(d, axiom, ~ p(c) | ~ q(c)).
