% An equation between two ground terms that the weights of the symbols
% orient. Every symbol weighs 1 by default: g(b,c) is heavier than h(a),
% and the axiom s(g(b,c)) is rewritten to s(h(a)). With `kw=rare`, the
% fewer occurrences a symbol has, the more it weighs: h and a occur
% twice, b and c eight times, so h(a) is the heavier side and the goal is
% rewritten to ~s(g(b,c)) instead.
cnf(e, axiom, h(a) = g(b, c)).
cnf(s, axiom, s(g(b, c))).
cnf(p, axiom, p(b, c) | p(c, b)).
cnf(q, axiom, q(b, c) | q(c, b)).
cnf(r, axiom, r(b, b) | r(c, c)).
cnf(goal, negated_conjecture, ~ s(h(a))).
