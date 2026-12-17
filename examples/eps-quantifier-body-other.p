% Not a theorem: r(a,b) alone does not make a an element with ! [Z] : r(a,Z),
% so the term e = eps x. ! [Z] : r(x,Z) may be anything (εpic must give up).
fof(a1, axiom, r(a,b)).
fof(g, conjecture, r(@+[X] : ! [Z] : r(X,Z), b)).
