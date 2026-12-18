% An epsilon term with five variables, E(A,..,E) = eps x. q(x,A,..,E). Its
% schema, ! [A,B,C,D,E,Y] : (q(Y,A,..,E) => q(E(A,..,E),A,..,E)), has six
% quantifiers. Their epsilon terms are εpic's own and stand for arbitrary
% elements: they have shared parameters, though the problem has one
% parameter per occurrence (the term of the second quantifier would then
% have 3263442 parameters). The refutation needs the critical formula of
% E(a,b,c,d,e) at k, an instance of the schema.
fof(a1, axiom, q(k,a,b,c,d,e)).
fof(a2, axiom, ! [A,B,C,D,E] : ~ s(@+[X] : q(X,A,B,C,D,E))).
fof(a3, axiom, ! [X] : (q(X,a,b,c,d,e) => s(X))).
