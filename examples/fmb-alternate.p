% Satisfiable, but only with f: in a model of size 2, f swaps the
% elements where p holds and where it does not. fmb finds it at size 2
% (size 1 makes p(0) and ~p(0)); herbrand does not apply.
cnf(one, axiom, p(X) | p(f(X))).
cnf(other, axiom, ~p(X) | ~p(f(X))).
