% Shuffling the input: with --shuffle SEED, the formulas come in another
% order, and so do the literals of the clauses and the operands of &, |
% and <=>. The search sees the reordered formulas; the proof cites them
% as written here.
cnf(cases, axiom, p(X) | q(X) | r(X)).
cnf(p_s, axiom, ~ p(X) | s(X)).
cnf(q_s, axiom, ~ q(X) | s(X)).
fof(s_tu, axiom, ![X]: (s(X) <=> (t(X) & u(X)))).
fof(r_tu, axiom, ![X]: (r(X) => (u(X) & t(X)))).
fof(goal, conjecture, ?[X]: (t(X) & u(X))).
