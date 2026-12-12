% Maximality aftercheck (eres:after). Nothing is selected in c, and both
% its literals are maximal: q(f(f(X))) is heavier, but p(X,Y) has Y. The
% resolution of c with n1 binds X and Y, and p(a,b) is then below
% q(f(f(a))): ordered resolution does not need it, and it is skipped.
% So is the factoring of the r literals of d: r(a,a) is below
% q(f(f(f(a)))). The proof resolves c on q(f(f(X))) with the goal.
cnf(c, axiom, p(X, Y) | q(f(f(X)))).
cnf(n1, axiom, ~p(a, b)).
cnf(d, axiom, r(X, a) | r(a, X) | q(f(f(f(a))))).
cnf(n2, axiom, ~r(a, a)).
cnf(goal, negated_conjecture, ~q(f(f(a)))).
