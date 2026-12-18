% An epsilon term under a quantifier under an equivalence: the quantifier
% is read both ways, as a variable and as its epsilon term
% tz = eps z. ~ ~ s(E(z)), with E(z) = eps y. r(y,z). The term E(tz) is
% then a term of the problem, and tz, its parameter, has a schema as E(Z)
% has (-v: schemas of epsilon terms 2). The refutation is that of
% eps-parameter.p, from the side of the equivalence that p gives.
fof(a1, axiom, r(c,a)).
fof(a2, axiom, ! [Y,W] : (r(Y,W) => s(Y))).
fof(a3, axiom, p <=> ! [Z] : ~ s(@+[Y] : r(Y,Z))).
fof(a4, axiom, p).
