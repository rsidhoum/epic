% Goal guessing: no formula is a conjecture, so the axiom selection has
% nowhere to start and keeps everything. With `gtgp`, the last formula,
% `goal`, is taken for the goal: it reaches `start` and `chain2`, these
% reach `chain1`, and `order` and `zero` are left out. With `gtgs`, the
% goal is `zero`, whose constants occur nowhere else: it reaches nothing
% (`le` is commoner than `ge` in `order`), the chain is left out and the
% search gives up. `gtg` takes both for the goal.
fof(chain1, axiom, ![X]: (a1(X) => a2(X))).
fof(chain2, axiom, ![X]: (a2(X) => a3(X))).
fof(start, axiom, a1(k)).
fof(order, axiom, ![X, Y]: (le(X, Y) => ge(Y, X))).
fof(zero, axiom, le(zero, one)).
fof(goal, axiom, ~ a3(k)).
