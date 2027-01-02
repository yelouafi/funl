// Minesweeper: write on each free cell how many mines are around it.
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
field := array[string];

minesAround(grid: field, row: int, column: int): int := {
  var count := 0;
  for (dr := (-1 | 0 | 1); dc := (-1 | 0 | 1); grid[row + dr][column + dc] = '*') {
    set count = count + 1
  };
  count
};

hints(grid: field): field :=
  for (grid[r: int] = (line: string)) {
    for (line[c: int] = (cell: char)) {
      if (cell = '*') then { '*' } else { "0123456789"[minesAround(grid, r, c)] }
    }
  };

hints("*...", "..*.", "....")
