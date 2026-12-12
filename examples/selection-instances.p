% Selection by criteria in instance generation (fifo:sel=+sign): where
% the model leaves a choice, an instance of hyp2 that may select the
% negative r(Y,X,Z) or the positive r(Y,succ(X),Z1) takes the positive
% one, as iProver's --inst_lit_sel [+sign]: 63 instances instead of 81.
% Orevkov's formula for k = 2 (see orevkov.p).
fof(hyp1,axiom, ! [Y] : r(Y,zero,succ(Y)) ).
fof(hyp2,axiom, ! [Y,X,Z,Z1] : ( r(Y,X,Z) => ( r(Z,X,Z1) => r(Y,succ(X),Z1) ) ) ).
fof(c2,conjecture, ? [Z2,Z1,Z0] : ( r(zero,zero,Z2) & r(zero,Z2,Z1) & r(zero,Z1,Z0) ) ).
