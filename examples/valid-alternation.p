% Valid quantifier swap
fof(a, axiom, ? [Y] : ! [X] : r(X,Y)).
fof(goal, conjecture, ! [X] : ? [Y] : r(X,Y)).
