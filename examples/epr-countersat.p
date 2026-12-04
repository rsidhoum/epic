% A function-free non-theorem: nothing forces q(b). Inst-Gen on the clauses
% (epr) saturates, and epic answers CounterSatisfiable.
fof(a1, axiom, ! [X] : (p(X) => q(X))).
fof(a2, axiom, p(a)).
fof(goal, conjecture, q(b)).
