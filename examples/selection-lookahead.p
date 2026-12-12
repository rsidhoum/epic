% Literal selection by lookahead (eres:s11, eres:s1011): when the rule is
% given, the facts before it are active. Its literal ~n(f(X)), the
% heaviest, which the default selects, resolves with five of them, ~m(X)
% with one: s11 selects ~m(X), and the rule makes one clause instead of
% five. s1011 may select goal(X) too: nothing resolves with it yet.
cnf(n1, axiom, n(f(a1))).
cnf(n2, axiom, n(f(a2))).
cnf(n3, axiom, n(f(a3))).
cnf(n4, axiom, n(f(a4))).
cnf(n5, axiom, n(f(a5))).
cnf(m3, axiom, m(a3)).
cnf(rule, axiom, ~n(f(X)) | ~m(X) | goal(X)).
cnf(goal, negated_conjecture, ~goal(X)).
