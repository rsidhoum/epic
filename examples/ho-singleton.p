% One type has a single element, another need not: no theorem.
thf(t_type,type, t: $tType ).
thf(one,axiom, ! [X: t,Y: t] : ( X = Y ) ).
thf(a,type, a: $i ).
thf(b,type, b: $i ).
thf(goal,conjecture, a = b ).
