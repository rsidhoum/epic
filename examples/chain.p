% Several interacting instances; witness f(a) is absent from the input
fof(base, axiom, p(a)).
fof(step, axiom, ! [X] : (p(X) => p(f(X)))).
fof(goal, conjecture, p(f(f(f(a))))).
