% The resolvent of c1 and c2, g(X) != a | f(g(X)) = f(a), has no literal
% t = t, but it is valid in logic with equality: with eres:etr, congruence
% closure shows it, and it goes.
cnf(c1, axiom, ~q(h(X),h(Y)) | g(X) != a | f(g(Y)) = f(a)).
cnf(c2, axiom, q(Z,Z)).
cnf(c3, axiom, g(b) = a).
cnf(c4, negated_conjecture, f(g(b)) != f(a)).
