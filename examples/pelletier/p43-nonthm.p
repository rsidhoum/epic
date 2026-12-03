% Deliberately NOT a theorem (dropped a premise of P24): must not be proved
fof(a2, axiom, ! [X] : (p(X) => (q(X) | r(X)))).
fof(a4, axiom, ! [X] : ((q(X) | r(X)) => s(X))).
fof(goal, conjecture, ? [X] : (p(X) & r(X))).
