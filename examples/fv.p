% Forward subsumption by the feature vector index (eres:idx=fv): c5
% resolves with c3 into t(a) | b(a) | c(a) | d(a) | e(a) | f(a) | r(a), a
% clause of seven literals, which c2 subsumes: the index finds c2 for it.
% (c5 resolves with c4 into t(a) | p(a) | q(a) | r(a), which c1 subsumes:
% a clause of four literals, which looks for c1 by two of its literals,
% as without the setting.)
cnf(c1, axiom, p(X) | q(X) | r(X)).
cnf(c2, axiom, b(X) | c(X) | r(X)).
cnf(c3, axiom, t(Z) | b(Z) | c(Z) | d(Z) | e(Z) | f(Z) | u(Z)).
cnf(c4, axiom, t(Y) | p(Y) | q(Y) | u(Y)).
cnf(c5, axiom, ~u(a) | r(a)).
cnf(c6, axiom, ~p(a)).
cnf(c7, axiom, ~q(a)).
cnf(c8, negated_conjecture, ~r(a)).
