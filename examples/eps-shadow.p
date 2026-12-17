% The inner term binds the variable of the outer one again:
% e = eps x. (p(x) & q(d)) has the closed term d = eps x. r(x) as parameter.
fof(a1, axiom, p(a) & q(@+[X] : r(X))).
fof(g, conjecture, p(@+[X] : (p(X) & q(@+[X] : r(X))))).
