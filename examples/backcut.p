% Backward subsumption resolution: c1 is active when c2 comes, and c2 at
% X := a lies in c1 with p(a) complemented, so p(a) goes: c1 is replaced
% by q(a) | r(b), from c1 and c2 at X := a.
cnf(c1, axiom, p(a) | q(a) | r(b)).
cnf(c2, axiom, ~p(X) | q(X)).
cnf(c3, axiom, ~r(Y)).
cnf(c4, negated_conjecture, ~q(a)).
