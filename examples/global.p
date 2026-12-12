% Global subsumption: the resolvent p(X) | q(X) of c1 and c2 needs only
% p(X). With the variable read as a constant x, assuming ~p(x) gives
% ~r(x) by c4, ~q(x) by c3, and c1 with s(x) from c2 is false: c1 to c4
% imply p(x), so for every X they imply p(X), which with c5 refutes.
cnf(c1, axiom, ~s(X) | p(X) | q(X)).
cnf(c2, axiom, s(X)).
cnf(c3, axiom, ~q(X) | r(X)).
cnf(c4, axiom, ~r(X) | p(X)).
cnf(c5, negated_conjecture, ~p(a)).
