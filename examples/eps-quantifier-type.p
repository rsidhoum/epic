% The type of the epsilon term of a quantifier is also the type of a term
% written in the input: ! [X] : p(X) translates to p(eps x. ~ p(x)).
fof(a1, axiom, ! [X] : p(X)).
fof(g, conjecture, p(a) & p(@+[X] : ~ p(X))).
