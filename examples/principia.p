% Principia Mathematica, propositional calculus: the axioms of *1, with
% implication defined from disjunction and negation, modus ponens, and the
% theorem (q => r) => ((q | p) => (p | r)). Horn, and the rules must
% compose: `eres:head` resolves a rule on its positive literal when that is
% its largest, so derived rules chain as in Vampire. The definition gives
% `implies` the weight that orients it as a rewrite rule, so `implies` is
% rewritten away.
cnf(taut, axiom, axiom(implies(or(A,A),A))).
cnf(add, axiom, axiom(implies(A,or(B,A)))).
cnf(perm, axiom, axiom(implies(or(A,B),or(B,A)))).
cnf(assoc, axiom, axiom(implies(or(A,or(B,C)),or(B,or(A,C))))).
cnf(sum, axiom, axiom(implies(implies(A,B),implies(or(C,A),or(C,B))))).
cnf(implies, axiom, implies(X,Y) = or(not(X),Y)).
cnf(axioms_are_theorems, axiom, theorem(X) | ~ axiom(X)).
cnf(modus_ponens, axiom, theorem(X) | ~ theorem(implies(Y,X)) | ~ theorem(Y)).
cnf(goal, negated_conjecture, ~ theorem(implies(implies(q,r),implies(or(q,p),or(p,r))))).
