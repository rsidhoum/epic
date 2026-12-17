% Two epsilon terms written in the input, e = eps x. ~ (p(x) | q(x)) and
% d = eps x. p(x), and no quantifier. One critical formula refutes p(e)
% and ~ p(d): p(e) => p(d), of the term d at the witness e. It is an
% instance of the schema of the type of d, ! [Y] : (p(Y) => p(d)), which
% the searches read with the formulas of the problem.
fof(c1, axiom, p(@+[X] : ~ (p(X) | q(X)))).
fof(c2, axiom, ~ p(@+[X] : p(X))).
