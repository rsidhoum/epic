% Simplification of formulas (NAME:simp): the axiom becomes ! [X] : p(X),
% whose epsilon term is that of p alone. One critical formula, the link,
% takes the input formula to it; the proof starts from the input formula.
fof(a, axiom, ! [X] : ((p(X) & $true) | $false)).
fof(goal, conjecture, p(c)).
