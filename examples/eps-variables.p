% An epsilon term with five variables: its schema has six quantifiers, and
% the epsilon term of the second one would have millions of parameters
% (they are one per occurrence in a problem with epsilon terms). The
% problem then gets no schema (-v: schemas of epsilon terms too large),
% and the searches read it as they read a problem without schemas. Here
% the instance at a, b, c, d, e is the conjecture.
fof(a1, axiom, ! [A,B,C,D,E] : p(@+[X] : q(X,A,B,C,D,E))).
fof(g, conjecture, p(@+[X] : q(X,a,b,c,d,e))).
