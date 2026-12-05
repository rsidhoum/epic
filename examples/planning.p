% A small situation-calculus planning problem (blocks world): forward
% reasoning from the initial state multiplies states, backward chaining
% from the goal finds the plan. eres:nosel (no literal selection) chains
% backward, since the head of each action clause is its largest literal.
cnf(pickup,axiom, holds(holding(X),do(pickup(X),S)) | ~holds(empty,S) | ~holds(clear(X),S)).
cnf(putdown,axiom, holds(on(X,Y),do(putdown(X,Y),S)) | ~holds(holding(X),S) | ~holds(clear(Y),S)).
cnf(keep_clear,axiom, holds(clear(Y),do(pickup(X),S)) | ~holds(clear(Y),S) | ~differ(X,Y)).
cnf(differ_a_b,axiom, differ(a,b)).
cnf(init_empty,axiom, holds(empty,s0)).
cnf(init_clear_a,axiom, holds(clear(a),s0)).
cnf(init_clear_b,axiom, holds(clear(b),s0)).
cnf(goal,negated_conjecture, ~holds(on(a,b),S)).
