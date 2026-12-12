% Orphan deletion: the resolvent p(a) | r(a) of c1 and c2 waits when c3
% comes and cuts p(a) from c1 (bsr). c1 is replaced by q(a), so its child
% p(a) | r(a) goes too; r(a) comes again, from q(a) and c2.
cnf(c1, axiom, p(a) | q(a)).
cnf(c2, axiom, ~q(X) | r(X)).
cnf(c3, axiom, ~p(Y)).
cnf(c4, negated_conjecture, ~r(a)).
