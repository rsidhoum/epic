% Ground, and propositionally satisfiable: only congruence refutes it. With
% nofacts, fifo and cost make no unit superposition among the selected
% literals; congruence closure alone refutes their models.
fof(a, axiom, f(a) = b | f(a) = c).
fof(b, axiom, g(b) != g(f(a))).
fof(c, axiom, g(c) != g(f(a))).
