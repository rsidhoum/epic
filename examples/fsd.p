% Subsumption demodulation (eres:fsd): by c1, f(X) = g(X) where q(X)
% holds, and g(X) is the greater side. The resolvent ~q(a) | p(g(a)) of
% c2 and c3 has ~q(a), so c1 rewrites it to ~q(a) | p(f(a)); c4, when it
% is given, becomes ~q(X) | u(f(X)) alike. (q(a) is not a unit clause:
% unit deletion would take ~q(a) away from the resolvent first.)
cnf(c1, axiom, ~q(X) | f(X) = g(X)).
cnf(c2, axiom, ~t(X,Y) | ~q(X) | p(Y)).
cnf(c3, axiom, t(a,g(a))).
cnf(c4, axiom, ~q(X) | u(g(X))).
cnf(c5, axiom, q(a) | s).
cnf(c6, axiom, ~s).
cnf(c7, negated_conjecture, ~p(f(a)) | ~u(f(a))).
