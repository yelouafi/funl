// Give every player a rank; equal scores share one.
player := type{(name: string, score: int)};
players(ps: tuple)<decides> := for (p: ps) { player[p] };

count(xs: tuple): int := { var n := 0; for (x: xs) { set n = n + 1 }; n };

rank(ps: players): tuple :=
  for (p: ps) {
    better := for (q: ps; q[1] > p[1]) { q };
    (1 + count(better), p[0])
  };

rank(("ann", 30), ("bob", 45), ("cy", 30), ("di", 12))
