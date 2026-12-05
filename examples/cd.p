% Condensed detachment: from the axioms K and S of implicational logic,
% the identity a => a (the combinator I = S K K). Horn, with terms that
% unification has to build: `unit` (epsilon resolution on unit lemmas)
% proves it, each derived theorem a lemma with epsilon terms of its own.
cnf(detachment, axiom, ~ thm(i(X,Y)) | ~ thm(X) | thm(Y)).
cnf(k, axiom, thm(i(X,i(Y,X)))).
cnf(s, axiom, thm(i(i(X,i(Y,Z)),i(i(X,Y),i(X,Z))))).
cnf(goal, negated_conjecture, ~ thm(i(a,a))).
