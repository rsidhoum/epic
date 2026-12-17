% Names (eres:tgt) for the terms of a goal with an epsilon term: Z is
% the epsilon term of ~(g(f(Z)) = g(c)), e(g(c)) for a type e with one
% parameter. g(c), f(e(g(c))) and g(f(e(g(c)))) get names; the types of
% the names have no parameter, and their bodies keep those terms whole,
% epsilon terms included.
fof(a1,axiom,! [X] : (p(X) => f(X) = c)).
fof(a2,axiom,! [X] : p(X)).
fof(goal,conjecture,! [Z] : g(f(Z)) = g(c)).
