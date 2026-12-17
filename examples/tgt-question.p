% With --answers and eres:tgt: f(a) gets a name e, the axiom p(g(f(a)))
% is rewritten to p(g(e)), and the witness of X is g(e). The answer has
% the term that e names in its place: g(f(a)).
fof(a1,axiom,p(g(f(a)))).
fof(a2,axiom,f(b) = b).
fof(q,question,? [X] : (p(X) | r(f(a)))).
