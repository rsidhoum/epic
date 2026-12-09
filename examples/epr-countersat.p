% A function-free non-theorem: nothing forces q(b). The strategies saturate
% and εpic gives up: it never answers CounterSatisfiable.
fof(a1, axiom, ! [X] : (p(X) => q(X))).
fof(a2, axiom, p(a)).
fof(goal, conjecture, q(b)).
