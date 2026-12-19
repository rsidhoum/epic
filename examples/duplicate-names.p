% Two formulas with the same name. The names of a derivation are unique:
% the second is numbered in the proof, and its source file(..,a) keeps its
% name (tests/output.rs).
fof(a, axiom, p(c)).
fof(a, axiom, ! [X] : (p(X) => q(X))).
fof(goal, conjecture, q(c)).
