% Inner rewriting (eres:irw): in c1 the inequation f(a) != b rewrites f(a)
% to b in the other literal, so c1 becomes f(a) != b | p(b), which the
% refutation uses. (An axiom b = f(a) would define b, which would then
% weigh more than f(a): f(a) = b comes from c3 and c4 instead.)
cnf(c1, axiom, f(a) != b | p(f(a))).
cnf(c2, axiom, ~p(b)).
cnf(c3, axiom, ~q(X) | f(X) = b).
cnf(c4, axiom, q(a)).
