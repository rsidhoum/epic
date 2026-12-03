% The proof needs atoms that occur nowhere in the translated input
fof(a1, axiom, ! [X] : (p(X) => q(X))).
fof(a2, axiom, ! [X] : (q(X) => r(X))).
fof(a3, axiom, p(c)).
fof(goal, conjecture, ? [Z] : r(Z)).
