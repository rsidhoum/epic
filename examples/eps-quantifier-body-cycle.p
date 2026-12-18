% Four alternating quantifiers in the body of an epsilon term,
% e = eps x. ! [A] : ? [B] : ! [C] : ? [D] : (r(x,A,B) & r(x,B,C) &
% r(x,C,D) & r(x,D,A)). The axiom is the body at c: the critical formula of
% e at c, then A := a, refutes the second formula. With one parameter per
% occurrence, the epsilon term of each quantifier is a parameter of the
% inner ones, at each occurrence of its variable: as trees, the clauses
% of the schema of e have millions of symbols, though the store shares
% them. fifo and cost prove it, and so do eres and unit: they keep those
% clauses, which are small as dags, and walk each shared subterm of them
% once. (Written out, each literal of such a size once filled 2 GB in
% five seconds.)
fof(a1, axiom, ! [A] : ? [B] : ! [C] : ? [D] : (r(c,A,B) & r(c,B,C) & r(c,C,D) & r(c,D,A))).
fof(a2, axiom, ! [W] : ~ r(@+[X] : ! [A] : ? [B] : ! [C] : ? [D] : (r(X,A,B) & r(X,B,C) & r(X,C,D) & r(X,D,A)), a, W)).
