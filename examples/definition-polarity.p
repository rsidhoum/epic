% One direction of a definition (NAME:defimp): big occurs elsewhere only
% positively, so its definition d is weakened to
% ! [X] : (big(X) => ? [Y] : r(X,Y)); small likewise, though e has it on
% the right: ! [X] : (small(X) => ? [Y] : s(Y,X)). A model of the weakened
% problem gives one of the input, with big read as its definition. One
% link per definition takes it to the weakened one.
fof(d, axiom, ! [X] : (big(X) <=> ? [Y] : r(X,Y))).
fof(e, axiom, ! [X] : ((? [Y] : s(Y,X)) <=> small(X))).
fof(a, axiom, big(c)).
fof(b, axiom, small(c)).
fof(goal, conjecture, (? [Z] : r(c,Z)) & (? [W] : s(W,c))).
