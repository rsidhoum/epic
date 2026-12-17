% eres in turn with instance generation (fifo:resN, cost:resN): four
% pigeons in three holes, the first of them only if a => a is a theorem
% of the axioms K and S by condensed detachment. Alone, `eres` gives 158
% clauses, and `fifo` makes 3678 instances in 10 rounds, most of them
% for thm(i(a,a)). With fifo:res10 the SAT problem is unsatisfiable in
% round 4, after 31 instances and 30 given clauses, before `eres` has
% the empty clause: the theorem comes from the clauses of `eres`, the
% holes of the pigeons from the instances.
cnf(detachment, axiom, ~ thm(i(X,Y)) | ~ thm(X) | thm(Y)).
cnf(k, axiom, thm(i(X,i(Y,X)))).
cnf(s, axiom, thm(i(i(X,i(Y,Z)),i(i(X,Y),i(X,Z))))).
cnf(sits1, axiom, ~ thm(i(a,a)) | in(p1,h1) | in(p1,h2) | in(p1,h3)).
cnf(sits2, axiom, in(p2,h1) | in(p2,h2) | in(p2,h3)).
cnf(sits3, axiom, in(p3,h1) | in(p3,h2) | in(p3,h3)).
cnf(sits4, axiom, in(p4,h1) | in(p4,h2) | in(p4,h3)).
cnf(alone12, axiom, ~ in(p1,H) | ~ in(p2,H)).
cnf(alone13, axiom, ~ in(p1,H) | ~ in(p3,H)).
cnf(alone14, axiom, ~ in(p1,H) | ~ in(p4,H)).
cnf(alone23, axiom, ~ in(p2,H) | ~ in(p3,H)).
cnf(alone24, axiom, ~ in(p2,H) | ~ in(p4,H)).
cnf(alone34, axiom, ~ in(p3,H) | ~ in(p4,H)).
