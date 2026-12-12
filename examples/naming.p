% Naming subformulas (eres:nmN): the axiom multiplies out to 8 clauses.
% With nm2, b1(X) & b2(X) and c1(X) & c2(X) are named by new atoms, with
% nm4 only the last one: the clauses with a name stand for the clauses
% with it expanded, so the names never reach the proof.
fof(big, axiom, ! [X] : ((a1(X) & a2(X)) | (b1(X) & b2(X)) | (c1(X) & c2(X)))).
fof(n1, axiom, ~ c1(k)).
fof(goal, conjecture, a1(k) | b1(k)).
