% Splitting that keeps its parts (eres:avatar:avsoft): c1 and c2 split
% into two parts each. Once c1's parts are chosen, the model after the
% split of c2 is looked for under the part chosen for c1, so that the
% clauses derived from it stay; each part then leads to an empty clause.
cnf(c1, axiom, p(X) | q(Y)).
cnf(c2, axiom, s(X) | t(Y)).
cnf(c3, axiom, ~p(X) | r(X)).
cnf(c4, axiom, ~r(a)).
cnf(c5, axiom, ~q(b)).
cnf(c6, axiom, ~s(a)).
cnf(c7, negated_conjecture, ~t(b)).
