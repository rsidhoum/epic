% The same epsilon term three times, under two quantifiers and with other
% names for its variables: E(z) = eps y. r(y,z). The three are one term up
% to the names of the variables, with one schema (-v: schemas of epsilon
% terms 1). The refutation takes Z := a and W := a, and the critical
% formula of E(a) at c.
fof(a1, axiom, r(c,a)).
fof(a2, axiom, ! [Z] : ~ (s(@+[Y] : r(Y,Z)) & t(@+[Y] : r(Y,Z)))).
fof(a3, axiom, ! [W] : t(@+[V] : r(V,W))).
fof(a4, axiom, ! [Y,W] : (r(Y,W) => s(Y))).
