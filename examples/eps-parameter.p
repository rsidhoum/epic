% An epsilon term under a quantifier, with the bound variable as its
% parameter: E(z) = eps y. r(y,z). The refutation takes Z := a and the
% critical formula r(c,a) => r(E(a),a) of the term E(a), which no formula
% of the input has: an instance of the schema of the term E(Z),
% ! [X1,Y] : (r(Y,X1) => r(E(X1),X1)).
fof(a1, axiom, r(c, a)).
fof(a2, axiom, ! [Z] : ~ s(@+[Y] : r(Y, Z))).
fof(a3, axiom, ! [Y, W] : (r(Y, W) => s(Y))).
