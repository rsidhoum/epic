% An epsilon term under a negated existential quantifier, which is
% universal: the refutation takes Z := a and the critical formula of
% E(a) at c, E(z) = eps y. r(y,z).
fof(a1, axiom, r(c,a)).
fof(a2, axiom, ! [Y,W] : (r(Y,W) => s(Y))).
fof(a3, axiom, ~ ? [Z] : s(@+[Y] : r(Y,Z))).
