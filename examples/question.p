% A question: which Y has q(Y)? With --answers, εpic reads it as a
% conjecture (without, the role question is not supported) and answers
% with the witnesses of the proof, checked: f(a) or f(b), which eres and
% fifo find; unit:neg answers f(eps2), with eps2 an X such that p(X).
fof(a1, axiom, p(a) | p(b)).
fof(a2, axiom, ! [X] : (p(X) => q(f(X)))).
fof(q, question, ? [Y] : q(Y)).
