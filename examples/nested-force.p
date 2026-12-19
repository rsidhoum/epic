% A variable of universal force inside a quantifier of existential force:
% Z in a. The choice axiom of Y writes out the epsilon term of Z, so the
% translation of a lists the definition of the name it has for that term
% (tests/output.rs).
fof(a, axiom, ! [X] : ? [Y] : ! [Z] : ((p(Z,Y) & q(X,Z)) | (~ q(X,Z) & ~ p(Z,Y)))).
fof(goal, conjecture, ? [Y] : ! [Z] : (p(Z,Y) <=> q(c,Z))).
