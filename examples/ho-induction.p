% The induction formula has to be found.
thf(z,type, z: $i ).
thf(s,type, s: $i > $i ).
thf(p,type, p: $i > $i > $o ).
thf(induction,axiom, ! [P: $i > $o] : ( ( ( P @ z ) & ! [X: $i] : ( ( P @ X ) => ( P @ ( s @ X ) ) ) ) => ! [X: $i] : ( P @ X ) ) ).
thf(base,axiom, p @ z @ z ).
thf(step,axiom, ! [X: $i] : ( ( p @ X @ X ) => ( p @ ( s @ X ) @ ( s @ X ) ) ) ).
thf(goal,conjecture, ! [X: $i] : ( p @ X @ X ) ).
