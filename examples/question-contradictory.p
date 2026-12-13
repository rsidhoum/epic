% A question whose axioms are contradictory by themselves: they imply
% every answer, so none says anything. With --answers, the status is
% Theorem and no answer is printed (with -v, a line says why).
fof(all_q, axiom, ! [X] : q(X)).
fof(none, axiom, ~ q(b)).
fof(pa, axiom, p(a)).
fof(goal, question, ? [Y] : p(Y)).
