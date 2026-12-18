% Pelletier 34, with ? [X] : q(X) written as what it is: q(e), where
% e = eps x. q(x). The problem then has an epsilon term, and its epsilon
% terms have one parameter per occurrence. eres derives clauses with six
% variables here; the epsilon terms that stand for the variables of a
% derived clause have shared parameters all the same (with one per
% occurrence, the term of the second variable of six that occur twice each
% would have 3263442 parameters).
fof(p34, conjecture,
    ( ( ? [X] : ! [Y] : ( p(X) <=> p(Y) )
    <=> ( q(@+[X] : q(X)) <=> ! [Y] : q(Y) ) )
  <=> ( ? [X] : ! [Y] : ( q(X) <=> q(Y) )
    <=> ( ? [X] : p(X) <=> ! [Y] : p(Y) ) ) )).
