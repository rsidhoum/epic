% Equivalences nested 28 deep to the right and 26 deep to the left. The
% printer asks of each critical formula whether it holds by itself, which
% splits an equivalence into two cases on each side: it gives up after a
% bounded number of splits, so the proof prints at once (tests/output.rs).
fof(right, axiom, ! [X] : (s(X) & (q(X) | ~ q(X) | (p28(X) <=> (p27(X) <=> (p26(X) <=> (p25(X) <=> (p24(X) <=> (p23(X) <=> (p22(X) <=> (p21(X) <=> (p20(X) <=> (p19(X) <=> (p18(X) <=> (p17(X) <=> (p16(X) <=> (p15(X) <=> (p14(X) <=> (p13(X) <=> (p12(X) <=> (p11(X) <=> (p10(X) <=> (p9(X) <=> (p8(X) <=> (p7(X) <=> (p6(X) <=> (p5(X) <=> (p4(X) <=> (p3(X) <=> (p2(X) <=> (p1(X) <=> p0(X)))))))))))))))))))))))))))))))).
fof(left, axiom, ! [X] : (s(X) & ((p0(X) & p1(X) & p2(X) & p3(X) & p4(X) & p5(X) & p6(X) & p7(X) & p8(X) & p9(X) & p10(X) & p11(X) & p12(X) & p13(X) & p14(X) & p15(X) & p16(X) & p17(X) & p18(X) & p19(X) & p20(X) & p21(X) & p22(X) & p23(X) & p24(X) & p25(X) & p26(X)) => (r(X) | ((((((((((((((((((((((((((p0(X) <=> p1(X)) <=> p2(X)) <=> p3(X)) <=> p4(X)) <=> p5(X)) <=> p6(X)) <=> p7(X)) <=> p8(X)) <=> p9(X)) <=> p10(X)) <=> p11(X)) <=> p12(X)) <=> p13(X)) <=> p14(X)) <=> p15(X)) <=> p16(X)) <=> p17(X)) <=> p18(X)) <=> p19(X)) <=> p20(X)) <=> p21(X)) <=> p22(X)) <=> p23(X)) <=> p24(X)) <=> p25(X)) <=> p26(X)))))).
fof(goal, conjecture, s(c)).
