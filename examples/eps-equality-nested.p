% Epsilon equality through a nested epsilon term, a quantifier inside the
% matrix, and two parameters: the inner term @+[Z] : r(Z,a) is a parameter
% of the outer one, and is itself rewritten by its own formula.
fof(goal,conjecture,
    ( (a = b & c = d)
   => ( p(@+[X] : ! [Y] : q(X,Y,@+[Z] : r(Z,a),c))
     => p(@+[X] : ! [Y] : q(X,Y,@+[Z] : r(Z,b),d)) ) )).
