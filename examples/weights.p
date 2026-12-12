% An equation that defines `double`. Its weight in the order on terms
% orients it from left to right, so that the goal is rewritten to
% ~even(plus(a,a)); with the setting `nodw` every symbol weighs 1, the
% equation is oriented from plus(X,X) to double(X), and the axiom is
% rewritten to even(double(X)) instead.
cnf(def, axiom, double(X) = plus(X, X)).
cnf(even, axiom, even(plus(X, X))).
cnf(goal, negated_conjecture, ~ even(double(a))).
