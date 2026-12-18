% A quantifier on the left of an implication in the body of an epsilon
% term: E(z) = eps x. ((! [V] : r(x,V,z)) => q(x,z)), with the term
% j(x,z) = eps v. ~ r(x,v,z) of the quantifier. The body holds at c for
% z = a because its left side fails there: that is the critical formula
% of j(c,a) at d. The critical formula of E(a) at c then gives the body
% at E(a), which the other two axioms refute, the last one at Z := a and
% W := j(E(a),a).
fof(a1, axiom, ~ r(c,d,a)).
fof(a2, axiom, ! [X,Z] : ~ q(X,Z)).
fof(a3, axiom, ! [Z,W] : r(@+[X] : ((! [V] : r(X,V,Z)) => q(X,Z)), W, Z)).
