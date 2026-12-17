% Epsilon terms whose variable does not occur in their body. The schema of
% such a term has no epsilon term, and it must still count parameters as
% the problem does, one per occurrence: the first term at c is the second.
fof(a1, axiom, ! [Z] : p(@+[X] : (q(b) | q(Z)))).
fof(a2, axiom, ~ p(@+[X] : (q(b) | q(c)))).
