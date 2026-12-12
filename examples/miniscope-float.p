% Miniscoping (NAME:ms): the axiom becomes
% (! [X] : a(X)) & ((! [X] : b(X)) | (! [Y] : c(Y))). The quantifier on Y
% leaves both copies of the one on X: it gets a link with each of them
% (4 links).
fof(ax, axiom, ! [X] : (a(X) & ! [Y] : (b(X) | c(Y)))).
fof(nc, axiom, ~ c(k)).
fof(goal, conjecture, a(m) & b(m)).
