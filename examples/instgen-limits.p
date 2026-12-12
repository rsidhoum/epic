% The limits of instance generation that a strategy may set (fifo:wN,
% cost:wN for the heaviest witness, rN for the cheapest conflicts taken
% per oldest one). The proof needs p(f(f(f(f(a))))) from p(f(f(f(a)))):
% a witness of weight 4. With fifo:w3, that instance is never made and
% the search gives up, as with --max-weight 3; a strategy's own limit
% stands before that of the command line.
cnf(base, axiom, p(a)).
cnf(step, axiom, ~ p(X) | p(f(X))).
cnf(goal, negated_conjecture, ~ p(f(f(f(f(a)))))).
