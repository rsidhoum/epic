% Satisfiable: one of eight constants has p, one has q, and no element
% has both. fmb finds a model of size 2; with the symmetry breaking, the
% first constant is the element 0, and the second is 1 only if the first
% is 0 (-v counts these clauses: symmetry).
cnf(some_p, axiom, p(c1) | p(c2) | p(c3) | p(c4) | p(c5) | p(c6) | p(c7) | p(c8)).
cnf(not_both, axiom, ~p(X) | ~q(X)).
cnf(some_q, axiom, q(c1) | q(c2) | q(c3) | q(c4) | q(c5) | q(c6) | q(c7) | q(c8)).
