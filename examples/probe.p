% Implied units: assuming ~n, c2 and c3 give ~h1 and ~h2, and c1 is
% false; so c1 to c3 imply the unit n. With n, c4 gives p(x) for the
% variable read as a constant x: c4 and n imply p(X) for every X, which
% with c5 refutes.
cnf(c1, axiom, h1 | h2).
cnf(c2, axiom, ~h1 | n).
cnf(c3, axiom, ~h2 | n).
cnf(c4, axiom, ~n | p(X)).
cnf(c5, negated_conjecture, ~p(a)).
