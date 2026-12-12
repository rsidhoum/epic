% Pure predicates (eres:pure, unit:pure): `big` occurs positively only,
% so the two clauses with it go; then `grows` occurs negatively only, in
% `link`, which goes too. Left: fact, rule and goal.
cnf(fact, axiom, a(k)).
cnf(rule, axiom, ~a(X) | b(X)).
cnf(more, axiom, ~grows(X) | grows(f(X)) | big(X)).
cnf(seed, axiom, grows(k) | big(k)).
cnf(link, axiom, ~grows(X) | a(X)).
cnf(goal, negated_conjecture, ~b(k)).
