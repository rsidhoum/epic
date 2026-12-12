% Any value answers: without constants, the proof instantiates the
% question at a constant of its own, which no formula has; the answer
% (with --answers) is a variable, X1.
fof(a, axiom, ! [X] : p(X)).
fof(q, question, ? [Y] : p(Y)).
