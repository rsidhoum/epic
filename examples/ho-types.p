% $o has two elements, $i may have more: no theorem.
thf(a,type, a: $i ).
thf(b,type, b: $i ).
thf(c,type, c: $i ).
thf(bools,axiom, ! [X: $o,Y: $o,Z: $o] : ( ( X = Y ) | ( X = Z ) | ( Y = Z ) ) ).
thf(funs,axiom, ! [X: $o > $o] : ( ( X = ( ^ [Y: $o] : Y ) ) | ( X = ( ^ [Y: $o] : ~ Y ) ) | ( X = ( ^ [Y: $o] : $true ) ) | ( X = ( ^ [Y: $o] : $false ) ) ) ).
thf(goal,conjecture, ( a = b ) | ( a = c ) | ( b = c ) ).
