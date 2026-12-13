% fmb:sorts: a, b, c must differ (3 elements); d is the only
% constant of its sort and no function has a value there (1 element);
% f takes it to the unbounded sort of p; e's sort has a positive
% equation with a variable side, so it keeps every element
cnf(ab, axiom, lt(a,b)).
cnf(bc, axiom, lt(b,c)).
cnf(irreflexive, axiom, ~lt(X,X)).
cnf(transitive, axiom, ~lt(X,Y) | ~lt(Y,Z) | lt(X,Z)).
cnf(d, axiom, r(d)).
cnf(image, axiom, ~r(Y) | p(f(Y))).
cnf(pairs, axiom, ~r(Y) | ~r(Z) | q(Y,Z)).
cnf(e, axiom, s(e)).
cnf(single, axiom, X = e | ~s(X)).
