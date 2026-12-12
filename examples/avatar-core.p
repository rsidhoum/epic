% The class core of the queues (eres:avatar:avsoft with core in q=): c1
% and c2 split into the parts p(X) | q(Y) and r(X) | s(Y), and every
% choice of one part of each leads to an empty clause, some through a
% further split (of t(X) | u(Y), of n(X) | o(Y)). When the solver of the
% names cannot keep all the parts it chose before, it blames some of
% them; the clauses that then depend on one it keeps are in the class
% core (-v counts them as core_kept).
cnf(c1, axiom, p(X) | q(Y)).
cnf(c2, axiom, r(X) | s(Y)).
cnf(c3, axiom, ~p(X) | ~r(Y) | k(X,Y)).
cnf(c4, axiom, ~k(X,Y) | t(X) | u(Y)).
cnf(c5, axiom, ~t(a)).
cnf(c6, axiom, ~u(b)).
cnf(c7, axiom, ~q(X) | ~r(Y) | v(X,Y)).
cnf(c8, axiom, ~v(c,c)).
cnf(c9, axiom, ~p(X) | ~s(Y) | m(X,Y)).
cnf(c10, axiom, ~m(X,Y) | n(X) | o(Y)).
cnf(c11, axiom, ~n(a)).
cnf(c12, axiom, ~o(b)).
cnf(c13, axiom, ~q(X) | ~s(Y) | z(X,Y)).
cnf(c14, negated_conjecture, ~z(c,c)).
