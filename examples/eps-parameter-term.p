% As eps-parameter.p, with the quantifier on Z written as an epsilon term
% too: no quantifier is around the term E(z) = eps y. r(y,z), and the
% critical formula needed is still that of E(a).
fof(a1, axiom, r(c, a)).
fof(a2, axiom, ~ s(@+[Y] : r(Y, @+[Z] : s(@+[Y2] : r(Y2, Z))))).
fof(a3, axiom, ! [Y, W] : (r(Y, W) => s(Y))).
