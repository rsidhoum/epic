% Equality between a parameter of an epsilon term under a quantifier and
% the parameter of a closed one: with E(u) = eps y. r(y,u), the terms
% E(f(a)) and E(b) are equal when f(a) = b, by the formula that εpic adds
% for the epsilon terms of a problem with equality.
fof(a1, axiom, ! [Z] : p(@+[Y] : r(Y,f(Z)))).
fof(a2, axiom, f(a) = b).
fof(a3, axiom, ~ p(@+[Y] : r(Y,b))).
