% Splitting (eres:avatar): c1 falls into the parts p(X) and q(Y), which
% share no variable. The solver of the names chooses one part, whose
% clause leads to an empty clause; then the other, which does too: the
% two clauses of conflict with the split clause refute the input.
cnf(c1, axiom, p(X) | q(Y)).
cnf(c2, axiom, ~p(X) | r(X)).
cnf(c3, axiom, ~r(a)).
cnf(c4, negated_conjecture, ~q(b)).
