% The same with equality: a = b and p(a) give p(b), but nothing gives p(c).
% The equality axioms are function-free too, and epr saturates.
fof(a1, axiom, a = b).
fof(a2, axiom, p(a)).
fof(goal, conjecture, p(b) & p(c)).
