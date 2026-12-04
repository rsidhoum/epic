% An input clause is empty: resolution's refutation derives nothing, and a
% proof with lemmas has a single step, from that clause (HWV093-1 has one;
% `--proof-form lemmas` once failed on it).
cnf(p_holds, axiom, p(a)).
cnf(nothing, axiom, $false).
