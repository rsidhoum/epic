% Six rules that each make a new fact from every fact: the facts three
% steps from the first one are 216, and the goal is one of them.
cnf(rule1, axiom, ( ~ p(X) | p(f1(X)) )).
cnf(rule2, axiom, ( ~ p(X) | p(f2(X)) )).
cnf(rule3, axiom, ( ~ p(X) | p(f3(X)) )).
cnf(rule4, axiom, ( ~ p(X) | p(f4(X)) )).
cnf(rule5, axiom, ( ~ p(X) | p(f5(X)) )).
cnf(rule6, axiom, ( ~ p(X) | p(f6(X)) )).
cnf(start, axiom, p(a) ).
cnf(goal, negated_conjecture, ~ p(f1(f2(f3(a)))) ).
