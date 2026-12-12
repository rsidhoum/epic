% Splitting (eres:split): the parts c1(U) and c2(V,W) of `c` share no
% variable. The clause becomes ~r | h | n1 | n2, ground, with ~n1 | c1(U)
% and ~n2 | c2(V,W), where n1 and n2 are new atoms that stand for the
% parts at their own epsilon terms: n2 for c2(e2, e3(e2)), with
% e3(x) = eps w. ~c2(x,w) and e2 = eps v. ~c2(v, e3(v)).
cnf(c, axiom, ~ r | c1(U) | c2(V,W) | h).
cnf(r, axiom, r).
cnf(h, axiom, ~ h).
cnf(a1, axiom, ~ c1(a)).
cnf(a2, axiom, ~ c2(b,c)).
