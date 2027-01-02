// Who has won this game of tic-tac-toe? Fails while nobody has.
mark := type{'X' | 'O' | '.'};
row := type{(:mark, :mark, :mark)};
board := type{(:row, :row, :row)};
lines := (
  ((0, 0), (0, 1), (0, 2)), ((1, 0), (1, 1), (1, 2)), ((2, 0), (2, 1), (2, 2)),
  ((0, 0), (1, 0), (2, 0)), ((0, 1), (1, 1), (2, 1)), ((0, 2), (1, 2), (2, 2)),
  ((0, 0), (1, 1), (2, 2)), ((0, 2), (1, 1), (2, 0))
);

winner(b: board)<decides>: mark := one {
  line := lines[i: int];
  player := ('X' | 'O');
  for ((r: int, c: int) = line[j: int]) { b[r][c] = player };
  player
};

winner["XO.", "OX.", "O.X"] | winner["XXO", ".O.", "OX."] | winner["XOX", "XOO", "OXX"]
