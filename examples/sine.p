% Axiom selection: a few axioms prove the conjecture, the others are about
% something else and only make clauses. The conjecture reaches `chain3`
% and `start` through its rare symbols `a4` and `k`, these reach `chain2`
% and `chain1`; nothing reaches the order on `s` and `plus`, which
% `eres:sine` leaves out.
fof(chain1, axiom, ![X]: (a1(X) => a2(X))).
fof(chain2, axiom, ![X]: (a2(X) => a3(X))).
fof(chain3, axiom, ![X]: (a3(X) => a4(X))).
fof(start, axiom, a1(k)).
fof(total, axiom, ![X, Y]: (le(X, Y) | le(Y, X))).
fof(transitive, axiom, ![X, Y, Z]: ((le(X, Y) & le(Y, Z)) => le(X, Z))).
fof(successor, axiom, ![X]: le(X, s(X))).
fof(monotone, axiom, ![X, Y]: (le(X, Y) => le(s(X), s(Y)))).
fof(sum, axiom, ![X, Y]: (le(X, plus(X, Y)) & le(Y, plus(X, Y)))).
fof(sum_monotone, axiom, ![X, Y, Z]: (le(X, Y) => le(plus(X, Z), plus(Y, Z)))).
fof(zero, axiom, ![X]: le(zero, X)).
fof(goal, conjecture, a4(k)).
