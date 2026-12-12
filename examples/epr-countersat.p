% A function-free non-theorem: nothing forces q(b). The default strategies
% saturate and give up: a saturation is no answer. `herbrand` finds the
% model a = 0, b = 1, p = q = {0}, checked by evaluation, and answers
% CounterSatisfiable.
fof(a1, axiom, ! [X] : (p(X) => q(X))).
fof(a2, axiom, p(a)).
fof(goal, conjecture, q(b)).
