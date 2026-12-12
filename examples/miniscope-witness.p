% Miniscoping (NAME:ms): the axiom becomes (? [X] : ! [Z] : r(X,Z)) | q.
% Below the moved existential quantifier, the new term of Z is taken at
% the witness of the input formula, not at the new term of X.
fof(ax, axiom, ? [X] : ! [Z] : (r(X,Z) | q)).
fof(nq, axiom, ~ q).
fof(goal, conjecture, ? [X] : ! [Z] : r(X,Z)).
