% The order chosen from the class of the problem (ord=auto): this is
% unit equality (class FUUPFGS), so rare symbols weigh more and are
% greater (kw=rare, prec=rare). f occurs twice and g six times: f(a) is
% then above g(a), and the axiom h(f(a)) = b is rewritten to
% h(g(a)) = b. By default every symbol weighs 1 and g, which occurs
% after f, is above it: the goal is rewritten to h(f(a)) != b instead.
% The equality lemmas of the proof show which.
cnf(e, axiom, f(a) = g(a)).
cnf(k, axiom, k(g(c), g(d)) = k(g(d), g(c))).
cnf(h, axiom, h(f(a)) = b).
cnf(goal, negated_conjecture, h(g(a)) != b).
