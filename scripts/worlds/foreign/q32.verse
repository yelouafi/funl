// Who has won a game of noughts and crosses?
mark := type{'x' | 'o' | '.'};
line := type{(:mark, :mark, :mark)};
board := type{(:line, :line, :line)};

winner(b: board)<decides>: mark := one {
  m := ('x' | 'o');
  i := (0 | 1 | 2);
  (b[i] = (m, m, m)) |
  (b[0][i] = m; b[1][i] = m; b[2][i] = m) |
  (b[0][0] = m; b[1][1] = m; b[2][2] = m) |
  (b[0][2] = m; b[1][1] = m; b[2][0] = m);
  m
};

(winner["xo.", "ox.", "o.x"], winner["xxo", ".o.", "ox."], all { winner["xox", "xox", "oxo"] })
