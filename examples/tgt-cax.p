% The axioms are contradictory: a1 and a2 give f(a) = c, against a3.
% With eres:tgt the terms of the conjecture get names, a3 is rewritten
% with them, and the refutation uses the critical formulas of the names,
% which are valid, but not the conjecture: with --cax, the status is
% ContradictoryAxioms.
fof(a1,axiom,! [X] : (q(X) => f(X) = c)).
fof(a2,axiom,q(a)).
fof(a3,axiom,g(f(a)) != g(c)).
fof(goal,conjecture,r(g(f(a)),g(c))).
