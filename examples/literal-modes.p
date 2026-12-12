% The literal comparison modes of eres (lcm=). The first clause has no
% negative literal, so it infers on its maximal literals. By default
% (standard) literals compare by their atoms: p(g(X)) is the heavier, the
% maximal one, and the search derives p(f(g(X))) | q(X), then
% p(f(f(g(X)))) | q(X), before q(a). With lcm=predicate (and reverse),
% predicates compare first, by precedence: q, of the arity of p and
% occurring after it, is above, so q(X) is the maximal literal and
% resolves with the fourth clause at once.
cnf(c1, axiom, p(g(X)) | q(X)).
cnf(c2, axiom, ~p(X) | p(f(X))).
cnf(c3, axiom, ~p(f(f(g(a))))).
cnf(c4, axiom, ~q(a) | r).
cnf(goal, negated_conjecture, ~r).
