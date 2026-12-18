% An epsilon term as the parameter of another one, under a quantifier:
% E(u) = eps y. r(y,u) at u = D(z), D(z) = eps w. q(w,z). The terms
% E(D(Z)) and D(Z) have a schema each. The refutation takes Z := a, the
% critical formula of D(a) at b, which gives r(c,D(a)), and that of
% E(D(a)) at c.
fof(a1, axiom, q(b,a)).
fof(a2, axiom, ! [W] : (q(W,a) => r(c,W))).
fof(a3, axiom, ! [Z] : ~ s(@+[Y] : r(Y, @+[W] : q(W,Z)))).
fof(a4, axiom, ! [Y,U] : (r(Y,U) => s(Y))).
