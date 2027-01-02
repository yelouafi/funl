// The score of a tennis game as the umpire calls it.
points(n: int)<decides> := { n >= 0; n };
names := ("love", "fifteen", "thirty", "forty");

call_score(a: points, b: points): string := one {
  (a = b; a >= 3; "deuce") |
  (a = b; names[a] + " all") |
  (a <= 3; b <= 3; names[a] + " " + names[b]) |
  (a = b + 1; "advantage server") |
  (b = a + 1; "advantage receiver") |
  (a > b; "game server") |
  "game receiver"
};

(call_score(0, 0), call_score(2, 1), call_score(3, 3), call_score(5, 4), call_score(2, 4), call_score(4, 0))
