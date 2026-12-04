% Numbers are interpreted in TPTP (1 != 2 is implicit), but arithmetic is
% out of scope for epic: 1 and 2 are plain constants. Their inequality is
% then not provable, and epr (alone here) saturates, but it must not answer
% CounterSatisfiable: the implicit axiom would make this a theorem.
fof(one_not_two, conjecture, 1 != 2).
