% Nested binders, shadowing (X reused), alpha-equivalent bodies
fof(a, axiom, ! [X] : (p(X) => ? [X] : q(X))).
fof(b, axiom, ? [Y] : p(Y)).
fof(goal, conjecture, ? [Z] : q(Z)).
