% Orevkov's formulas (TPTP SYN986+1, here k = 3): r(y,x,z) says z = y + 2^x,
% and C_k asks for a chain of k+1 values whose numbers grow as a tower of
% exponentials, so a cut-free proof is that large. With --cuts orevkov-cuts.p
% (Troelstra and Schwichtenberg's cuts L_0..L_2), each cut is proved from the
% axioms and the cuts before it, then C_3 from them; the printed proof is one
% flat refutation of this problem from the critical instances of all the
% stages, without the cuts.
fof(hyp1,axiom, ! [Y] : r(Y,zero,succ(Y)) ).
fof(hyp2,axiom, ! [Y,X,Z,Z1] : ( r(Y,X,Z) => ( r(Z,X,Z1) => r(Y,succ(X),Z1) ) ) ).
fof(c3,conjecture, ? [Z3,Z2,Z1,Z0] : ( r(zero,zero,Z3) & r(zero,Z3,Z2) & r(zero,Z2,Z1) & r(zero,Z1,Z0) ) ).
