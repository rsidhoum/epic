% Four alternating quantifiers in a formula of a problem with an epsilon
% term that the refutation does not use: the conjecture is the axiom. In
% a problem with epsilon terms, the epsilon term of every quantifier has
% a parameter at each occurrence of the outer variables and constants, so
% that it is the term of the calculus, and the terms of the inner
% quantifiers have those of the outer ones as parameters: written out,
% the clause of the negated conjecture is larger than 50000 symbols.
% eres and unit keep it, as it has few distinct subterms, and prove the
% problem, as fifo and cost do; but a proof, which writes the terms out,
% has 37 MB (tests/output.rs runs eres and unit with --no-proof).
fof(a1, axiom, ! [A] : ? [B] : ! [C] : ? [D] : (r(c,A,B) & r(c,B,C) & r(c,C,D) & r(c,D,A))).
fof(a2, axiom, q(@+[X] : q(X))).
fof(g, conjecture, ! [A] : ? [B] : ! [C] : ? [D] : (r(c,A,B) & r(c,B,C) & r(c,C,D) & r(c,D,A))).
