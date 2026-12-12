% Satisfiable function-free clauses: d does not reach a. `fifo` saturates and
% gives up: a saturation is no answer. `herbrand` finds a model on the four
% constants, checked by evaluation, and answers Satisfiable.
cnf(base, axiom, ~e(X,Y) | r(X,Y)).
cnf(step, axiom, ~e(X,Y) | ~r(Y,Z) | r(X,Z)).
cnf(choice, axiom, e(a,b) | e(a,c)).
cnf(b_c, axiom, e(b,c)).
cnf(c_d, axiom, e(c,d)).
cnf(goal, negated_conjecture, ~r(d,a)).
