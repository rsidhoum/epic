% Multiplied out, the axiom would give 2^9 clauses: eres names five of
% its conjunctions by new predicates. --print-clauses prints them as def0
% to def4 (TPTP reserves the names that start with $), with the clauses
% that define them.
fof(big, axiom, ! [X] : ((p0(X) & q0(X)) | (p1(X) & q1(X)) | (p2(X) & q2(X))
    | (p3(X) & q3(X)) | (p4(X) & q4(X)) | (p5(X) & q5(X)) | (p6(X) & q6(X))
    | (p7(X) & q7(X)) | (p8(X) & q8(X)))).
fof(goal, conjecture, ? [X] : (p0(X) | q1(X) | p2(X) | p3(X) | p4(X) | p5(X)
    | p6(X) | p7(X) | p8(X))).
