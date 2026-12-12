% The question has the type of the epsilon terms of the axiom, and the
% proof no critical formula: the answer is the axiom's own witnesses
% (with --answers), eps1 and eps0(eps1), whose bodies are printed.
fof(a, axiom, ? [X,Y] : r(X,Y)).
fof(q, question, ? [Y,Z] : r(Y,Z)).
