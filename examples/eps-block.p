% A block of two quantifiers in a problem with an epsilon term,
% e = eps x. p(x). The refutation is X := e, then Z := f(e) and W := g(e):
% fifo and cost must see that the epsilon term of W, a nested term of the
% body of the epsilon term of Z, is the quantifier just inside it. With
% parameters one per occurrence the two e of the bodies are two
% parameters, and the question is asked at the term.
fof(a1, axiom, ! [Z,W] : r(@+[X] : p(X), Z, W)).
fof(a2, axiom, ! [X] : ~ r(X, f(X), g(X))).
