% F is found by unification with a pattern: ^ [X] : ( g @ ( h @ X ) @ a ).
thf(g,type, g: $i > $i > $i ).
thf(h,type, h: $i > $i ).
thf(a,type, a: $i ).
thf(q,type, q: ( $i > $i ) > $o ).
thf(ax,axiom, ! [F: $i > $i] : ( ( ! [X: $i] : ( ( F @ X ) = ( g @ ( h @ X ) @ a ) ) ) => ( q @ F ) ) ).
thf(goal,conjecture, ? [F: $i > $i] : ( ( q @ F ) & ! [X: $i] : ( ( F @ X ) = ( g @ ( h @ X ) @ a ) ) ) ).
