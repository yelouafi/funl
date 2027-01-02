// The first free time of a given length in a working day (minutes past midnight).
pos(n: int)<decides> := { n > 0; n };
meeting := type{(start: int, end: int where start < end)};
meetings(ms: tuple)<decides> := for (m: ms) { meeting[m] };
opening := 540;
closing := 1020;

free_at(ms: meetings, t: int, length: pos)<decides> := {
  for (m: ms) { if (m[0] < t + length; t < m[1]) then { fail } else { m } };
  t
};

first_free(ms: meetings, length: pos)<decides>: int := {
  var best := closing;
  for (t := (opening | (m: ms; m[1])); t >= opening; free_at[ms, t, length]; t < best) { set best = t };
  best + length <= closing;
  best
};

(first_free[((540, 600), (615, 700), (690, 800)), 30], first_free[((540, 600), (615, 700)), 15], all { first_free[((500, 1000),), 30] })
