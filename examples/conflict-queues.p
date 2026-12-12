% Queues of conflicts (fifo:q=, cost:q=): r(f(a)) against the negated
% conjecture ![X]: ~r(X) is the only conflict needed; the one of `step`
% against s(b) is not. With q=1w@goal only the conflicts that specialize
% a block of the conjecture wait in a queue (unqueued: 1 with -v), and
% the proof is still found; with q=1w@-goal it is never made.
fof(fact, axiom, r(f(a))).
fof(step, axiom, ![X]: (s(X) => t(X))).
fof(start, axiom, s(b)).
fof(next, axiom, ![X]: (t(X) => u(g(X)))).
fof(stop, axiom, ~u(g(c))).
fof(goal, conjecture, ?[X]: r(X)).
