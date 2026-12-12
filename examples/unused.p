% Unused definitions: with `updr`, `big_def` is left out, as `big` occurs
% nowhere else; then `large` occurs only in its own definition, which is
% left out too. `wide_def` stays: the conjecture uses `wide`. `pair_def`
% stays: its right side has a variable, Y, that its left side lacks, so
% it says something of `near` for every Y.
fof(big_def, axiom, ![X]: (big(X) <=> (large(X) & heavy(X)))).
fof(large_def, axiom, ![X]: (large(X) => tall(X))).
fof(wide_def, axiom, ![X]: (wide(X) <=> (heavy(X) | tall(X)))).
fof(pair_def, axiom, ![X, Y]: (pair(X) <=> (near(X, Y) & near(Y, X)))).
fof(heavy_c, axiom, heavy(c)).
fof(near_c, axiom, near(c, c)).
fof(goal, conjecture, wide(c)).
