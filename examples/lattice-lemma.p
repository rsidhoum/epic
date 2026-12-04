% x v (x v y) = x v y in a lattice-ordered group: only associativity and
% idempotence of v are needed; the other axioms make the model wander.
% With --strategies mix --lemma-terms, resolution derives the unit lemma
% j(j(X,X),Y) = j(X,Y), which gets epsilon terms of its own, and two of
% their critical formulas are in the certificate.
cnf(left_identity, axiom, t(e,X) = X).
cnf(left_inverse, axiom, t(i(X),X) = e).
cnf(t_assoc, axiom, t(t(X,Y),Z) = t(X,t(Y,Z))).
cnf(j_assoc, axiom, j(X,j(Y,Z)) = j(j(X,Y),Z)).
cnf(j_comm, axiom, j(X,Y) = j(Y,X)).
cnf(j_idem, axiom, j(X,X) = X).
cnf(m_assoc, axiom, m(X,m(Y,Z)) = m(m(X,Y),Z)).
cnf(m_comm, axiom, m(X,Y) = m(Y,X)).
cnf(m_idem, axiom, m(X,X) = X).
cnf(absorb1, axiom, j(X,m(X,Y)) = X).
cnf(absorb2, axiom, m(X,j(X,Y)) = X).
cnf(mono_j_left, axiom, t(X,j(Y,Z)) = j(t(X,Y),t(X,Z))).
cnf(mono_j_right, axiom, t(j(Y,Z),X) = j(t(Y,X),t(Z,X))).
cnf(mono_m_left, axiom, t(X,m(Y,Z)) = m(t(X,Y),t(X,Z))).
cnf(mono_m_right, axiom, t(m(Y,Z),X) = m(t(Y,X),t(Z,X))).
cnf(goal, negated_conjecture, j(a,j(a,b)) != j(a,b)).
