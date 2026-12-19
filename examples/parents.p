% The formulas that the proof of SEU140+2 (the sample problem of the FOF
% division of CASC) uses. Its proof names two terms: the epsilon term of
% a variable of the conjecture, and an intersection. A step lists the
% definition of a name only where it reads the term behind the name
% (tests/output.rs).
fof(disjoint, axiom, ! [A,B] : (disjoint(A,B) <=> intersection(A,B) = empty)).
fof(monotone, axiom, ! [A,B,C] : (subset(A,B) => subset(intersection(A,C),intersection(B,C)))).
fof(empty, axiom, ! [A] : (subset(A,empty) => A = empty)).
fof(goal, conjecture, ! [A,B,C] : ((subset(A,B) & disjoint(B,C)) => disjoint(A,C))).
