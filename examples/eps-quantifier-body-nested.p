% A quantifier in the body of an epsilon term, around a nested term that
% depends on both bound variables: e = eps x. ! [Z] : r(x,Z,d(x,Z)) and
% d(x,z) = eps w. s(x,w,z).
fof(a1, axiom, ! [Z,W] : r(a,Z,W)).
fof(g, conjecture,
    r(@+[X] : ! [Z] : r(X,Z,@+[W] : s(X,W,Z)), b,
      @+[W] : s(@+[X] : ! [Z] : r(X,Z,@+[W] : s(X,W,Z)), W, b))).
