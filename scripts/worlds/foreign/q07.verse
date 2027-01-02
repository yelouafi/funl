// Turn the rows of a table into its columns. Short rows make it fail.
row(r: tuple)<decides> := for (x: r) { int[x] };
rows(rs: tuple)<decides> := { rs[0]; for (r: rs) { row[r] } };

transpose(table: rows)<decides>: rows := {
  width := size(table[0]);
  for (r: table) { size(r) = width };
  width > 0;
  for (exists j, top { top = table[0][j] }) {
    for (r: table) { r[j] }
  }
};

size(xs: tuple): int := {
  var n := 0;
  for (i: int; xs[i]) { set n = n + 1 };
  n
};

transpose[((1, 2, 3), (4, 5, 6))]
