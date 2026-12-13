% f is associative and commutative: with eres:ac, the new clauses whose
% equation holds modulo those laws are deleted, and the laws stay.
cnf(commutativity, axiom, f(X,Y) = f(Y,X)).
cnf(associativity, axiom, f(f(X,Y),Z) = f(X,f(Y,Z))).
cnf(goal, negated_conjecture, f(a,f(b,c)) != f(c,f(a,b))).
