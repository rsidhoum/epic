% Splitting (eres:split) a goal clause: the clauses that replace it are
% goal clauses too, else the set of support (sos) would keep only the
% clause split, which is never given, and drop every inference.
cnf(g, negated_conjecture, ~ c1(X) | ~ c2(Y,Z)).
cnf(a1, axiom, c1(a)).
cnf(a2, axiom, c2(b,c)).
