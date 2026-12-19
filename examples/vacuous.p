% A quantifier whose variable does not occur: the translation of a1 is an
% instance of a1 alone, without the choice axiom of the vacuous X.
fof(a1, axiom, ? [X] : (p & ! [Y] : q(Y))).
fof(a2, axiom, ! [Y] : (q(Y) => r)).
fof(goal, conjecture, p & r).
