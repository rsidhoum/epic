% Distributivity, which the two orders orient in opposite ways. By
% default (Knuth-Bendix) the right side, heavier, is above: the goal's
% p(t(a,b),t(a,c)) is factored to t(a,p(b,c)), which meets t(a,p(c,b))
% by commutativity. The lexicographic path order (`lpo`), t above p (of
% the same arity, p occurs first), puts the left side above: the goal's
% t(a,p(c,b)) is distributed to p(t(a,c),t(a,b)), which meets the other
% side by commutativity. The equality lemma of the proof shows which.
cnf(plus, axiom, p(X, Y) = p(Y, X)).
cnf(distribute, axiom, t(X, p(Y, Z)) = p(t(X, Y), t(X, Z))).
cnf(goal, negated_conjecture, t(a, p(c, b)) != p(t(a, b), t(a, c))).
