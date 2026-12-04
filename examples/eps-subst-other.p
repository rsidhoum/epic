% Not a theorem: p(X, b, b) is not an instance of p(X, a, Y), so the two
% epsilon terms may differ.
fof(a, axiom, ! [Y] : q(@+[X] : p(X, a, Y))).
fof(c, conjecture, q(@+[X] : p(X, b, b))).
