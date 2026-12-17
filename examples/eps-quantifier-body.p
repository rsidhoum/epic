% A quantifier in the body of an epsilon term: e = eps x. ! [Z] : r(x,Z) is
% eps x. r(x,j(x)) with j(x) = eps z. ~ r(x,z). From ! [Z] : r(a,Z), the
% critical formula of e at a gives r(e,j(e)), and that of j(e) at b gives
% r(e,b). The type of j has a schema as the type of e has.
fof(a1, axiom, ! [Z] : r(a,Z)).
fof(g, conjecture, r(@+[X] : ! [Z] : r(X,Z), b)).
