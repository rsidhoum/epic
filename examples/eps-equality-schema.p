% Equality and an epsilon term under a quantifier, E(z) = eps y. r(y,z).
% The refutation takes Z := a, r(c,a) from r(c,b) and a = b by the axioms
% of equality, and the critical formula of E(a) at c, an instance of the
% schema of E(Z).
fof(a1, axiom, r(c,b)).
fof(a2, axiom, a = b).
fof(a3, axiom, t(a)).
fof(a4, axiom, ! [Z] : (t(Z) => ~ s(@+[Y] : r(Y,Z)))).
fof(a5, axiom, ! [Y,W] : (r(Y,W) => s(Y))).
