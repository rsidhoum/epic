% The same with equality: a = b and p(a) give p(b), but nothing gives p(c).
% εpic gives up, or runs out of time.
fof(a1, axiom, a = b).
fof(a2, axiom, p(a)).
fof(goal, conjecture, p(b) & p(c)).
