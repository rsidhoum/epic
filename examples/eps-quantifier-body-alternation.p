% Four alternating quantifiers in the body of an epsilon term,
% e = eps x. ! [A] : ? [B] : ! [C] : ? [D] : (r(x,A,B) & r(x,B,C) &
% r(x,C,D)). The axiom is the body at c: the critical formula of e at c,
% then A := a, refutes the second formula. With one parameter per
% occurrence, the clauses of the schema of e have 140000 to 230000
% symbols as trees, but only a few dozen distinct subterms: eres and unit
% keep them, as they keep the clauses that are small as dags, and prove
% the problem, as fifo and cost do. The same problem with a function
% symbol for each type of epsilon term, and the schemas as axioms, has
% small clauses.
fof(a1, axiom, ! [A] : ? [B] : ! [C] : ? [D] : (r(c,A,B) & r(c,B,C) & r(c,C,D))).
fof(a2, axiom, ! [W] : ~ r(@+[X] : ! [A] : ? [B] : ! [C] : ? [D] : (r(X,A,B) & r(X,B,C) & r(X,C,D)), a, W)).
