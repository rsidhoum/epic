% The grounding term (fifo:gt=G, cost:gt=G). Instances are grounded with
% the first constant, b, by default: 3 rounds and 4 critical formulas.
% With gt=cmax (or cmin) they are grounded with c, the constant of the
% conjecture: the most general instances already contradict it, in 1
% round with 2. gt=max takes d (as frequent as c, made first), gt=min
% takes b, gt=new a constant of its own.
cnf(a1, axiom, p(X) | q(X)).
cnf(a2, axiom, ~p(X) | r(X)).
cnf(a3, axiom, s(b)).
cnf(a4, axiom, s(d) | t(d,d)).
cnf(goal1, negated_conjecture, ~q(c)).
cnf(goal2, negated_conjecture, ~r(c)).
