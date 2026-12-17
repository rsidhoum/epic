% With --answers and eres:ins3: the side f(f(a)) of the inequation a2
% gets a name e, the axiom p(h(f(f(a)))) is rewritten to p(h(e)), and
% the witness of X in the proof is h(e). The answer has the term that e
% names in its place: h(f(f(a))).
fof(a1,axiom,p(h(f(f(a))))).
fof(a2,axiom,f(f(a)) != c).
fof(q,question,? [X] : p(X)).
