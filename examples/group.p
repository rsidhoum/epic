% In a group, x * x = e for all x makes the product commutative.
cnf(left_identity,axiom, f(e,X) = X ).
cnf(left_inverse,axiom, f(i(X),X) = e ).
cnf(associativity,axiom, f(f(X,Y),Z) = f(X,f(Y,Z)) ).
cnf(squares,hypothesis, f(X,X) = e ).
cnf(goal,negated_conjecture, f(a,b) != f(b,a) ).
