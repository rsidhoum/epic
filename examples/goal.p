% A conjecture that follows from two rules and a fact, among axioms that
% have consequences of their own without end.
fof(rule1, axiom, ! [X] : ( a(X) => b(X) )).
fof(rule2, axiom, ! [X] : ( b(X) => c(X) )).
fof(more, axiom, ! [X] : ( e(X) => e(f(X)) )).
fof(start, axiom, e(k)).
fof(fact, axiom, a(k)).
fof(goal, conjecture, c(k)).
