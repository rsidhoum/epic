% Subsumption resolution: the resolvent ~p(a) | q(a) | r of c2 and c3
% loses ~p(a), resolved away by c1 with q(a) of its own, and is
% q(a) | r.
cnf(c1, axiom, p(X) | q(X)).
cnf(c2, axiom, ~t(f(b)) | ~p(a) | q(a) | r).
cnf(c3, axiom, t(f(b))).
cnf(c4, axiom, ~q(a) | s).
cnf(c5, axiom, ~r | s).
cnf(c6, negated_conjecture, ~s).
