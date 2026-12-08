% Leibniz equality is symmetric.
thf(a,type, a: $i ).
thf(b,type, b: $i ).
thf(leibniz_type,type, leibniz: $i > $i > $o ).
thf(leibniz,definition, ( leibniz = ( ^ [X: $i,Y: $i] : ! [P: $i > $o] : ( ( P @ X ) => ( P @ Y ) ) ) ) ).
thf(eq,axiom, leibniz @ a @ b ).
thf(goal,conjecture, ! [Q: $i > $o] : ( ( Q @ a ) => ( Q @ b ) ) ).
