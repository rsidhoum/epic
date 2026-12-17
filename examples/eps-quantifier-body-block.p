% A block of four quantifiers in the body of an epsilon term,
% e = eps x. ! [A,B,C,D] : r(x,A,B,C,D). Each quantifier is an epsilon term
% of the body, with the terms of the inner ones at each occurrence of its
% variable, and each has a schema. Written out, the terms of the schemas
% have more than a million symbols: they are made as terms of the store,
% which shares them (-v: schemas of epsilon terms 5). The axiom is the
% body at c and the conjecture is the body at e: the critical formula of e
% at c refutes them.
fof(a1, axiom, ! [A,B,C,D] : r(c,A,B,C,D)).
fof(g, conjecture, ! [A,B,C,D] : r(@+[X] : (! [A,B,C,D] : r(X,A,B,C,D)), A, B, C, D)).
