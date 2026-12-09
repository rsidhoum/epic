% Epsilon terms are intensional: eps x. (p(x) & q(x)) and eps x. (q(x) & p(x))
% are different terms, which may choose different elements, so this is not
% valid (εpic must give up). Renaming the bound variable does not change the
% term: see eps-alpha.p.
fof(c, conjecture, r(@+[X] : (p(X) & q(X))) <=> r(@+[X] : (q(X) & p(X)))).
