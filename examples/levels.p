% The conjecture follows from two rules and a fact that the axiom
% selection reaches in its first two rounds; the axioms on e, which it
% does not reach, make lighter facts without end.
fof(rule1, axiom, ! [X] : ( a(X) => b(X) )).
fof(rule2, axiom, ! [X] : ( b(X) => c(X) )).
fof(fact, axiom, a(h(h(h(k))))).
fof(more1, axiom, ! [X] : ( e(X) => e(f1(X)) )).
fof(more2, axiom, ! [X] : ( e(X) => e(f2(X)) )).
fof(more3, axiom, ! [X] : ( e(X) => e(f3(X)) )).
fof(start, axiom, e(m)).
fof(goal, conjecture, c(h(h(h(k))))).
