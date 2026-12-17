% A closed epsilon term whose body has six closed terms: its type has six
% parameters, e = E(a,b,c,d,f(a),g(b)). The schema of the term keeps them,
% ! [Y] : (q(Y,a,..) => q(e,a,..)), and has one quantifier. (With a variable
% per parameter it would have seven, and could not be translated.) The
% refutation is its instance at k, then the last axiom at e.
fof(a1, axiom, q(k, a, b, c, d, f(a), g(b))).
fof(a2, axiom, ~ s(@+[X] : q(X, a, b, c, d, f(a), g(b)))).
fof(a3, axiom, ! [X] : (q(X, a, b, c, d, f(a), g(b)) => s(X))).
