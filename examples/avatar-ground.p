% Splitting with ground parts (eres:avatar): c1 splits into p(X) and h, c2
% into ~h and q(Y), which are the two signs of one variable of the solver
% of the names; c5 splits too, but its parts are of no use. The parts p(X)
% and q(Y) each lead to an empty clause; with the split clauses of c1 and
% c2 that refutes the names, and the split of c5 is left out of the
% refutation handed to the main SAT solver.
cnf(c1, axiom, p(X) | h).
cnf(c2, axiom, ~h | q(Y)).
cnf(c3, axiom, ~p(a)).
cnf(c4, axiom, ~q(b)).
cnf(c5, axiom, t(X) | u(Y)).
