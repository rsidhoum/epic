% Axiom selection that needs a larger tolerance. `mortal` and `socrates`
% occur in four axioms each, `human` in two: with `sine`, only `human`
% triggers `humans_are_mortal` and `socrates_is_human`, and the conjecture
% does not reach it, so both are left out and the search gives up. With
% `sine30` a symbol at most three times as common as the rarest of an
% axiom triggers it: `mortal` and `socrates` take both axioms at once.
fof(humans_are_mortal, axiom, ![X]: (human(X) => mortal(X))).
fof(socrates_is_human, axiom, human(socrates)).
fof(fido, axiom, mortal(fido)).
fof(tom, axiom, mortal(tom)).
fof(felix, axiom, mortal(felix)).
fof(philosopher, axiom, philosopher(socrates)).
fof(greek, axiom, greek(socrates)).
fof(bald, axiom, bald(socrates)).
fof(goal, conjecture, mortal(socrates)).
