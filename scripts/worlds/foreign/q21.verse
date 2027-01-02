// One step of the game of life; cells outside the grid are dead.
cell := type{0 | 1};
cells(r: tuple)<decides> := for (c: r) { cell[c] };
grid(rs: tuple)<decides> := for (r: rs) { cells[r] };

neighbours(g: grid, i: int, j: int): int := {
  var n := 0;
  for (di := (-1 | 0 | 1); dj := (-1 | 0 | 1); if (di = 0; dj = 0) then { fail } else { 1 }; c := g[i + di][j + dj]) {
    set n = n + c
  };
  n
};

life(g: grid): grid :=
  for (exists i, r { r = g[i] }) {
    for (exists j, c { c = r[j] }) {
      n := neighbours(g, i, j);
      if ((n = 3) | (n = 2; c = 1)) then { 1 } else { 0 }
    }
  };

life((0, 1, 0), (0, 1, 0), (0, 1, 0))
