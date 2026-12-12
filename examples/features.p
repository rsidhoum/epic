% The features of a problem, printed with -v. The equivalence makes three
% clauses, one of them not Horn; Y becomes a Skolem function of X; one
% atom of seven is an equation; the negated conjecture is a unit clause
% with a variable. Class FGUSFNS: first-order, general axioms, unit goal,
% some equality, functions, goal with variables, small.
fof(def, axiom, ! [X] : (p(X) <=> (q(X) | r(X)))).
fof(succ, axiom, ! [X] : ? [Y] : s(X, Y)).
fof(start, axiom, r(a)).
fof(same, axiom, a = b).
fof(goal, conjecture, ? [X] : p(X)).
