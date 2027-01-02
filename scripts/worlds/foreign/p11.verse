// Run-length encoding of a text: "aaabcc" is (a,3) (b,1) (c,2).
nat(n: int)<decides> := { n >= 0; n };
run := type{(:char, :int)};
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });

runLength(s: string, c: char, at: nat): int :=
  if (s[at] = c) then { 1 + runLength[s, c, at + 1] } else { 0 };

runsFrom(s: string, at: nat): array[run] :=
  if (c := s[at]) then {
    n := runLength(s, c, at);
    ((c, n),) + runsFrom[s, at + n]
  } else {
    ()
  };

runsFrom("aaabccdddd", 0)
