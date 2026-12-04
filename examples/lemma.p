% A derived clause used at two instances. Resolution derives r(X) from the
% three axioms and uses it at a and at b: with `--proof-form lemmas` (or
% `compact`) it is a step of its own, r(eps), at the epsilon term of
% ! [X] : r(X), and each use is a critical instance of that term.
fof(pq, axiom, ! [X] : (p(X) | q(X))).
fof(pr, axiom, ! [X] : (p(X) => r(X))).
fof(qr, axiom, ! [X] : (q(X) => r(X))).
fof(goal, conjecture, r(a) & r(b)).
