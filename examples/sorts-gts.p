% fifo:gts, cost:gts: p and the first place of r are of the sort of a; q,
% the second place of r and s of that of c. Each variable is grounded with
% the constant of its sort, so the most general instances contradict each
% other at once (1 round, against 3 with c1's Y grounded with a)
cnf(c1, axiom, ~p(X) | r(X,Y) | ~q(Y)).
cnf(c2, axiom, p(a)).
cnf(c3, axiom, q(c)).
cnf(c4, axiom, ~r(a,Y) | s(Y)).
cnf(c5, axiom, ~s(c)).
