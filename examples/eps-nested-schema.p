% Nested epsilon terms, the inner one with the variable of the outer one:
% e = eps x. r(d(x)), d(x) = eps y. q(x,y), and g = eps z. ~ (q(a,z) => r(z)).
% The refutation needs critical formulas of d(a), a term of the inner type
% that the input does not have, and of e and g.
fof(a1, axiom, q(a,b)).
fof(a2, axiom, q(a, @+[Z] : ~ (q(a,Z) => r(Z))) => r(@+[Z] : ~ (q(a,Z) => r(Z)))).
fof(g, conjecture, r(@+[Y] : q(@+[X] : r(@+[Y] : q(X,Y)), Y))).
