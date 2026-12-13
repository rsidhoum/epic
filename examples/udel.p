% Unit deletion of the given clause (eres:udel): q(a) | r(a) is derived
% from c1 and c2 before ~r(a) is active, and waits; when it is picked,
% ~r(a) deletes r(a), and q(a) is derived in its place.
cnf(c1, axiom, p(a)).
cnf(c2, axiom, ~p(X) | q(X) | r(X)).
cnf(c3, axiom, s(a)).
cnf(c4, axiom, ~s(X) | ~q(X)).
cnf(c5, negated_conjecture, ~r(a)).
