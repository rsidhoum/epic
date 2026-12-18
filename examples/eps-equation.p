% An equation between two epsilon terms, each in parentheses: without
% them, the body of the left one would be the whole equation. With
% e = eps x. p(x) and d = eps x. q(x): p(a), so p(e) by the critical
% formula of e at a, and e = d gives p(d).
fof(a1, axiom, (@+[X] : p(X)) = (@+[X] : q(X))).
fof(a2, axiom, p(a)).
fof(g, conjecture, p(@+[X] : q(X))).
