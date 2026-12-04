% Satisfiable function-free clauses: d does not reach a. Inst-Gen
% saturates, and epic gives up (it never claims a countermodel).
cnf(base, axiom, ~e(X,Y) | r(X,Y)).
cnf(step, axiom, ~e(X,Y) | ~r(Y,Z) | r(X,Z)).
cnf(choice, axiom, e(a,b) | e(a,c)).
cnf(b_c, axiom, e(b,c)).
cnf(c_d, axiom, e(c,d)).
cnf(goal, negated_conjecture, ~r(d,a)).
