% A quantifier under an equivalence in the body of an epsilon term:
% E(z) = eps x. (p(x,z) <=> ! [W] : r(x,W,z)), with the term
% j(x,z) = eps w. ~ r(x,w,z) of the quantifier. The refutation uses the
% quantifier both ways. At c and z = a both sides of the body are false:
% the right one by the critical formula of j(c,a) at d. The critical
% formula of E(a) at c gives the body at E(a), whose left side is the
% second axiom at Z := a; its right side, r(E(a),j(E(a),a),a), gives
% r(E(a),f(E(a)),a) by the critical formula of j(E(a),a) at f(E(a)).
fof(a1, axiom, ~ p(c,a) & ~ r(c,d,a)).
fof(a2, axiom, ! [Z] : p(@+[X] : (p(X,Z) <=> ! [W] : r(X,W,Z)), Z)).
fof(a3, axiom, ! [X,Z] : ~ r(X,f(X),Z)).
