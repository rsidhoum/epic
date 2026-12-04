% Function-free clauses (EPR), refuted by the epr strategy: r is the
% transitive closure of e, and a reaches d along a -> b -> c -> d.
cnf(base, axiom, ~e(X,Y) | r(X,Y)).
cnf(step, axiom, ~e(X,Y) | ~r(Y,Z) | r(X,Z)).
cnf(choice, axiom, e(a,b) | e(a,c)).
cnf(b_c, axiom, e(b,c)).
cnf(c_d, axiom, e(c,d)).
cnf(goal, negated_conjecture, ~r(a,d)).
