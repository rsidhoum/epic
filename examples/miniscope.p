% Miniscoping (NAME:ms): the axiom becomes (? [X] : p(X)) | (! [Y] : q(Y)).
% The epsilon term of X no longer depends on Y: it is the conjecture's own
% term, eps x. p(x). Two critical formulas, the links, take the input
% formula to the new one; the proof starts from the input formula.
fof(ax, axiom, ! [Y] : ? [X] : (p(X) | q(Y))).
fof(nq, axiom, ~ q(a)).
fof(goal, conjecture, ? [X] : p(X)).
