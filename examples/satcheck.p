% The SAT check: c1 to c7 at X := a, with c8, take every sign pattern of
% p(a), q(a), r(a): unsatisfiable. With eres:satcheck1 the SAT problem
% gets each given clause at a, and refutes them once c7 is given, before
% resolution has derived anything that the refutation needs.
cnf(c1, axiom, p(X) | q(X) | r(X)).
cnf(c2, axiom, p(X) | q(X) | ~r(X)).
cnf(c3, axiom, p(X) | ~q(X) | r(X)).
cnf(c4, axiom, p(X) | ~q(X) | ~r(X)).
cnf(c5, axiom, ~p(X) | q(X) | r(X)).
cnf(c6, axiom, ~p(X) | q(X) | ~r(X)).
cnf(c7, axiom, ~p(X) | ~q(X) | r(X)).
cnf(c8, negated_conjecture, ~p(a) | ~q(a) | ~r(a)).
