% Condensation: the resolvent p(X) | p(a) of c1 and c2 becomes p(a), its
% instance at X := a, which subsumes it.
cnf(c1, axiom, ~q(f(b)) | p(X) | p(a)).
cnf(c2, axiom, q(f(b))).
cnf(c3, negated_conjecture, ~p(a)).
