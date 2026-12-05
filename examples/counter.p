% A 5-bit binary counter: counting up from 00000 reaches 11111 after 31
% steps. Each step instantiates one rule at all its variables, a chain of
% critical formulas that unit propagation follows to the end.
cnf(init, axiom, p(s0,s0,s0,s0,s0)).
cnf(bit1, axiom, ~p(X4,X3,X2,X1,s0) | p(X4,X3,X2,X1,s1)).
cnf(bit2, axiom, ~p(X4,X3,X2,s0,s1) | p(X4,X3,X2,s1,s0)).
cnf(bit3, axiom, ~p(X4,X3,s0,s1,s1) | p(X4,X3,s1,s0,s0)).
cnf(bit4, axiom, ~p(X4,s0,s1,s1,s1) | p(X4,s1,s0,s0,s0)).
cnf(bit5, axiom, ~p(s0,s1,s1,s1,s1) | p(s1,s0,s0,s0,s0)).
cnf(goal, negated_conjecture, ~p(s1,s1,s1,s1,s1)).
