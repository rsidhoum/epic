% Two refutations: the conjecture with all_p, and the axioms all_q and
% none alone. fifo finds the instances of both; the smallest set of them
% that the solver gives first uses the conjecture. With --cax a set
% without it is looked for first, and the status is ContradictoryAxioms.
fof(all_q, axiom, ! [X] : q(X)).
fof(none, axiom, ~ q(b) | ~ q(c)).
fof(all_p, axiom, ! [X] : p(X)).
fof(goal, conjecture, p(a)).
