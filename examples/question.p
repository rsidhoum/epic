% A question: which Y has q(Y)? With --answers, εpic reads it as a
% conjecture; without, the role question is not supported.
fof(a1, axiom, p(a) | p(b)).
fof(a2, axiom, ! [X] : (p(X) => q(f(X)))).
fof(q, question, ? [Y] : q(Y)).
