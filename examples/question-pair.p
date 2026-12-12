% A question with two variables: the answer is the pair (a,b) or the pair
% (b,a), the witnesses of the two levels of the proof (with --answers).
fof(a1, axiom, r(a,b) | r(b,a)).
fof(q, question, ? [X,Y] : r(X,Y)).
