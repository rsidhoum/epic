% An epsilon term in a clause, with a variable of the clause as its
% parameter: E(z) = eps y. r(y,z). As eps-parameter.p.
cnf(a1, axiom, r(c,a)).
cnf(a2, axiom, ~ s(@+[Y] : r(Y,Z))).
cnf(a3, axiom, ~ r(Y,W) | s(Y)).
