% Epsilon equality is not extensionality: terms with equivalent but
% different bodies stay different, equality or not, so epic gives up.
% (The test runs res alone, which saturates at once; the default portfolio
% gives up after about 5 s, when cost saturates.)
fof(goal,conjecture,
    ( a = a => ( r(@+[X] : (p(X) & q(X))) => r(@+[X] : (q(X) & p(X))) ) )).
