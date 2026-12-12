% Splitting (eres:split) clauses whose parts hold names of eres:nmN: with
% nm2 the clauses of `big` are a1(X) | n0(X) | n1(X) | q(Y) and
% a2(X) | n0(X) | n1(X) | q(Y), where n0 and n1 name b1 & b2 and c1 & c2.
% Their parts in X and in Y share no variable; the part q(Y) is the same
% in both, and gets one name. The epsilon terms of a part are those of
% the part with the names of nm2 expanded.
fof(big, axiom, ! [X,Y] : ((a1(X) & a2(X)) | (b1(X) & b2(X)) | (c1(X) & c2(X)) | q(Y))).
fof(n1, axiom, ~ c1(k)).
fof(nq, axiom, ~ q(j)).
fof(goal, conjecture, a1(k) | b1(k)).
