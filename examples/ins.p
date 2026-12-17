% The closed side f(f(a)) of the inequation of c1 has three symbols: with
% eres:ins3 it gets a name, the epsilon term e = eps x. x = f(f(a)), a
% constant, as the terms of the goal do with eres:tgt. The unit
% f(f(a)) = e is given first; it rewrites c1 to g(X) != e | p(X) and c2
% to g(b) = e, which give p(b). The proof has the critical formula
% (f(f(a)) = f(f(a))) => (e = f(f(a))) of the name.
cnf(c1,axiom,g(X) != f(f(a)) | p(X)).
cnf(c2,axiom,g(b) = f(f(a))).
cnf(c3,negated_conjecture,~p(b)).
