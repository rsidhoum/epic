% An epsilon term under the quantifier of a conjecture: with
% E(z) = eps y. r(y,z), the conjecture holds at Z := a, by the critical
% formula of E(a) at c.
fof(a1, axiom, r(c,a)).
fof(a2, axiom, ! [Y,W] : (r(Y,W) => s(Y))).
fof(g, conjecture, ? [Z] : s(@+[Y] : r(Y,Z))).
