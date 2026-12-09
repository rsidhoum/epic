% A derived clause used at two instances: r(X) follows from the three
% axioms and is used at a and at b. In `unit` and `eres` it is r(eps), at
% the epsilon term of ! [X] : r(X), and each use is a critical formula of
% that term.
fof(pq, axiom, ! [X] : (p(X) | q(X))).
fof(pr, axiom, ! [X] : (p(X) => r(X))).
fof(qr, axiom, ! [X] : (q(X) => r(X))).
fof(goal, conjecture, r(a) & r(b)).
