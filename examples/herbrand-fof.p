% Not a theorem, without function symbols: the lifted inputs are
% r(eps0(a),a), s(eps2,eps1(eps2)), ~r(X,a) | p(X) and ~p(X) | ~r(X,b).
% Their closed terms are a, b, eps0(a), eps2 and eps1(eps2), and nothing
% makes r(_,b) true.
fof(a1, axiom, ? [X] : r(X,a)).
fof(a2, axiom, ? [X,Y] : s(X,Y)).
fof(a3, axiom, ! [X] : (r(X,a) => p(X))).
fof(goal, conjecture, ? [X] : (p(X) & r(X,b))).
