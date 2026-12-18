% Five alternating quantifiers in a formula of a problem with an epsilon
% term that the refutation does not use: the conjecture is the axiom, as
% in eps-unrelated-block.p, with one more quantifier and a conjunct that
% joins two of the variables. In a problem with epsilon terms, the
% epsilon term of every quantifier has a parameter at each occurrence of
% the outer variables and constants: here the innermost one has 1.3
% million parameters. An input clause then has 6 distinct subterms but
% 1.3 million argument places, and 1.5e8 symbols as a tree. eres and unit
% keep it, as they keep the clauses of up to 2^23 distinct subterms and
% places together, and prove the problem. Their proof cannot be printed
% in reasonable memory: tests/output.rs runs them with --no-proof.
fof(a1, axiom, ! [A1] : ? [A2] : ! [A3] : ? [A4] : ! [A5] :
    (r(c,A1,A2) & r(c,A2,A3) & r(c,A3,A4) & r(c,A4,A5) & q(A4,A1))).
fof(a2, axiom, p(@+[X] : p(X))).
fof(g, conjecture, ! [A1] : ? [A2] : ! [A3] : ? [A4] : ! [A5] :
    (r(c,A1,A2) & r(c,A2,A3) & r(c,A3,A4) & r(c,A4,A5) & q(A4,A1))).
