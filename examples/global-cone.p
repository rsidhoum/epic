% Global subsumption with native equality (gs, gsi, probe): the input
% clauses refute themselves by unit propagation, ~p giving a1_1 to a6_1
% and each chain then up to a6_9, so the empty clause has all of them
% as premises. Its equality lemmas came from a choice of a literal of
% each premise in turn, about 9^6 branches, and the search ran out of
% time; now, as in unit propagation, each premise gives one branch.
% (The equation only makes it a problem with equality.)
cnf(c1, axiom, ~p).
cnf(c2, axiom, ~a1_8 | a1_9).
cnf(c3, axiom, ~a2_8 | a2_9).
cnf(c4, axiom, ~a3_8 | a3_9).
cnf(c5, axiom, ~a4_8 | a4_9).
cnf(c6, axiom, ~a5_8 | a5_9).
cnf(c7, axiom, ~a6_8 | a6_9).
cnf(c8, axiom, ~a1_7 | a1_8).
cnf(c9, axiom, ~a2_7 | a2_8).
cnf(c10, axiom, ~a3_7 | a3_8).
cnf(c11, axiom, ~a4_7 | a4_8).
cnf(c12, axiom, ~a5_7 | a5_8).
cnf(c13, axiom, ~a6_7 | a6_8).
cnf(c14, axiom, ~a1_6 | a1_7).
cnf(c15, axiom, ~a2_6 | a2_7).
cnf(c16, axiom, ~a3_6 | a3_7).
cnf(c17, axiom, ~a4_6 | a4_7).
cnf(c18, axiom, ~a5_6 | a5_7).
cnf(c19, axiom, ~a6_6 | a6_7).
cnf(c20, axiom, ~a1_5 | a1_6).
cnf(c21, axiom, ~a2_5 | a2_6).
cnf(c22, axiom, ~a3_5 | a3_6).
cnf(c23, axiom, ~a4_5 | a4_6).
cnf(c24, axiom, ~a5_5 | a5_6).
cnf(c25, axiom, ~a6_5 | a6_6).
cnf(c26, axiom, ~a1_4 | a1_5).
cnf(c27, axiom, ~a2_4 | a2_5).
cnf(c28, axiom, ~a3_4 | a3_5).
cnf(c29, axiom, ~a4_4 | a4_5).
cnf(c30, axiom, ~a5_4 | a5_5).
cnf(c31, axiom, ~a6_4 | a6_5).
cnf(c32, axiom, ~a1_3 | a1_4).
cnf(c33, axiom, ~a2_3 | a2_4).
cnf(c34, axiom, ~a3_3 | a3_4).
cnf(c35, axiom, ~a4_3 | a4_4).
cnf(c36, axiom, ~a5_3 | a5_4).
cnf(c37, axiom, ~a6_3 | a6_4).
cnf(c38, axiom, ~a1_2 | a1_3).
cnf(c39, axiom, ~a2_2 | a2_3).
cnf(c40, axiom, ~a3_2 | a3_3).
cnf(c41, axiom, ~a4_2 | a4_3).
cnf(c42, axiom, ~a5_2 | a5_3).
cnf(c43, axiom, ~a6_2 | a6_3).
cnf(c44, axiom, ~a1_1 | a1_2).
cnf(c45, axiom, ~a2_1 | a2_2).
cnf(c46, axiom, ~a3_1 | a3_2).
cnf(c47, axiom, ~a4_1 | a4_2).
cnf(c48, axiom, ~a5_1 | a5_2).
cnf(c49, axiom, ~a6_1 | a6_2).
cnf(c50, axiom, p | a1_1).
cnf(c51, axiom, p | a2_1).
cnf(c52, axiom, p | a3_1).
cnf(c53, axiom, p | a4_1).
cnf(c54, axiom, p | a5_1).
cnf(c55, axiom, p | a6_1).
cnf(c56, axiom, ~a1_9 | ~a2_9 | ~a3_9 | ~a4_9 | ~a5_9 | ~a6_9).
cnf(e, axiom, f(b) = c).
