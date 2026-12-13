% Weights that saturate. Each definition d_k = g(d_k-1, d_k-1) doubles
% the weight of d_k: h(d30, d30) and f(h(d30, d30)) both weigh u32::MAX,
% where the weights of the order on terms saturate. Neither is then above
% the other. Were the precedence to decide, h above f would orient the
% equation e from left to right, rewriting would never end, and the
% stack would overflow. Satisfiable: the search runs out of time.
cnf(d1, axiom, d1 = g(a, a)).
cnf(d2, axiom, d2 = g(d1, d1)).
cnf(d3, axiom, d3 = g(d2, d2)).
cnf(d4, axiom, d4 = g(d3, d3)).
cnf(d5, axiom, d5 = g(d4, d4)).
cnf(d6, axiom, d6 = g(d5, d5)).
cnf(d7, axiom, d7 = g(d6, d6)).
cnf(d8, axiom, d8 = g(d7, d7)).
cnf(d9, axiom, d9 = g(d8, d8)).
cnf(d10, axiom, d10 = g(d9, d9)).
cnf(d11, axiom, d11 = g(d10, d10)).
cnf(d12, axiom, d12 = g(d11, d11)).
cnf(d13, axiom, d13 = g(d12, d12)).
cnf(d14, axiom, d14 = g(d13, d13)).
cnf(d15, axiom, d15 = g(d14, d14)).
cnf(d16, axiom, d16 = g(d15, d15)).
cnf(d17, axiom, d17 = g(d16, d16)).
cnf(d18, axiom, d18 = g(d17, d17)).
cnf(d19, axiom, d19 = g(d18, d18)).
cnf(d20, axiom, d20 = g(d19, d19)).
cnf(d21, axiom, d21 = g(d20, d20)).
cnf(d22, axiom, d22 = g(d21, d21)).
cnf(d23, axiom, d23 = g(d22, d22)).
cnf(d24, axiom, d24 = g(d23, d23)).
cnf(d25, axiom, d25 = g(d24, d24)).
cnf(d26, axiom, d26 = g(d25, d25)).
cnf(d27, axiom, d27 = g(d26, d26)).
cnf(d28, axiom, d28 = g(d27, d27)).
cnf(d29, axiom, d29 = g(d28, d28)).
cnf(d30, axiom, d30 = g(d29, d29)).
cnf(e, axiom, h(d30, d30) = f(h(d30, d30))).
cnf(goal, negated_conjecture, k(h(d30, d30)) != k(b)).
