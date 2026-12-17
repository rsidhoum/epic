% The closed subterms of the goal get names (eres:tgt): g(a), f(a,one),
% f(f(a,one),b) and g(f(f(a,one),b)) are named by the epsilon terms
% eps x. x = t, constants that they rewrite to, from the inside:
% g(a) = e1, f(a,one) = e2, f(e2,b) = e3, g(e3) = e4. The goal, given
% before the axioms, becomes e4 != e1, and the proof has the critical
% formulas (t = t) => (e = t) of the four names.
cnf(goal,negated_conjecture,g(f(f(a,one),b)) != g(a)).
cnf(a1,axiom,f(X,one) = X).
cnf(a2,axiom,g(f(X,Y)) = g(X)).
