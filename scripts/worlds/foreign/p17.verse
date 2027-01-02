// League points: three for a win, one for a draw.
nat(n: int)<decides> := { n >= 0; n };
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
game := type{(:string, :string, :nat, :nat)};
entry := type{(:string, :int)};

points(mine: nat, theirs: nat): int :=
  if (mine > theirs) then { 3 } else { if (mine = theirs) then { 1 } else { 0 } };

standings(teams: array[string], games: array[game]): array[entry] :=
  for (team: teams) {
    var total := 0;
    for ((home: string, away: string, hg: int, ag: int) = games[i: int]) {
      if (home = team) then { set total = total + points(hg, ag) } else { () };
      if (away = team) then { set total = total + points(ag, hg) } else { () }
    };
    (team, total)
  };

standings(("Ajax", "Porto", "Lyon"), (("Ajax", "Porto", 2, 1), ("Porto", "Lyon", 0, 0), ("Lyon", "Ajax", 1, 3)))
