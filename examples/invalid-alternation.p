% Not valid: exists-forall does not follow from forall-exists
fof(a, axiom, ! [X] : ? [Y] : r(X,Y)).
fof(goal, conjecture, ? [Y] : ! [X] : r(X,Y)).
