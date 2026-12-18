% An existential quantifier in the body of an epsilon term under a
% quantifier: E(z) = eps x. ? [W] : r(x,W,z) is eps x. r(x,w(x,z),z) with
% w(x,z) = eps w. r(x,w,z). The refutation takes Z := a. It needs the
% critical formula of the term w(c,a) of the quantifier at d, which gives
% the body at c from the first axiom, then that of E(a) at c: neither
% term is in the input.
fof(a1, axiom, r(c,d,a)).
fof(a2, axiom, ! [Z] : ~ s(@+[X] : ? [W] : r(X,W,Z))).
fof(a3, axiom, ! [X,W,Z] : (r(X,W,Z) => s(X))).
