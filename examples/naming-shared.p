% Names shared across inputs (eres:nmN): with nm2, the two axioms name
% b1 & b2 and c1 & c2. The second axiom uses the names that the first
% made, with its own variable, and adds no definition clauses for them:
% those of the first stand for every instance.
fof(big1, axiom, ! [X] : ((a1(X) & a2(X)) | (b1(X) & b2(X)) | (c1(X) & c2(X)))).
fof(big2, axiom, ! [Y] : ((e1(Y) & e2(Y)) | (b1(Y) & b2(Y)) | (c1(Y) & c2(Y)))).
fof(n1, axiom, ~ c1(k)).
fof(n2, axiom, ~ c1(j)).
fof(goal, conjecture, (a1(k) | b1(k)) & (e1(j) | b1(j))).
