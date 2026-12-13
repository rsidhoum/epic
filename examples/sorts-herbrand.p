% herbrand:sorts: X of c1 takes a and b, Y only c; the model reads
% p(c,Y) as p(a,Y), since c is not of the sort of X
cnf(c1, axiom, p(X,Y) | q(X)).
cnf(c2, axiom, ~q(a)).
cnf(c3, axiom, ~p(b,c) | r(c)).
cnf(c4, axiom, q(b) | ~r(Y)).
