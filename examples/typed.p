% Many-sorted (TFF) input, which εpic does not read: Inappropriate
tff(s_type, type, s: $tType).
tff(t_type, type, t: $tType).
tff(c_type, type, c: s).
tff(f_type, type, f: s > t).
tff(p_type, type, p: t > $o).
tff(ax, axiom, ! [X: s] : p(f(X))).
tff(goal, conjecture, ? [Y: t] : p(Y)).
