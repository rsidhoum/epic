% Functions that agree everywhere are equal.
thf(f,type, f: $i > $i ).
thf(g,type, g: $i > $i ).
thf(p,type, p: ( $i > $i ) > $o ).
thf(agree,axiom, ! [X: $i] : ( ( f @ X ) = ( g @ X ) ) ).
thf(pf,axiom, p @ f ).
thf(goal,conjecture, p @ ^ [X: $i] : ( g @ X ) ).
