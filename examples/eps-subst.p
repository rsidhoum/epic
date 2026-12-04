% Substitution: the instance of an epsilon term is the epsilon term of the
% instance, even when it makes two parameters equal. One critical formula
% in the epsilon calculus.
fof(a, axiom, ! [Y] : q(@+[X] : p(X, a, Y))).
fof(c, conjecture, q(@+[X] : p(X, a, a))).
