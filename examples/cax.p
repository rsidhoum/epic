% The axioms alone are contradictory: p holds of everything, and not of
% some f(X). With --cax the checked proof, which does not use the
% conjecture, gives ContradictoryAxioms; without it, Theorem.
fof(all, axiom, ! [X] : p(X)).
fof(some, axiom, ? [X] : ~ p(f(X))).
fof(goal, conjecture, q(a)).
