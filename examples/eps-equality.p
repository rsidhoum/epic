% Equals replaced by equals inside an epsilon term: needs the
% epsilon-equality formula u = v => eps x A(x;u) = eps x A(x;v)
% (Miyamoto and Moser 2019, Definition 4.4), which εpic adds for the
% epsilon terms of the input when it has equality.
fof(goal,conjecture, (a = b => (p(@+[X] : q(X,a)) => p(@+[X] : q(X,b))))).
