// Print names and amounts as a table with aligned columns.
cell_row := type{(:string, :string)};
table(rs: tuple)<decides> := for (r: rs) { cell_row[r] };

length(s: string): int := { var n := 0; for (c: s) { set n = n + 1 }; n };
spaces(n: int): string := if (n > 0) then { " " + spaces[n - 1] } else { "" };

align(rows: table): tuple := {
  var left := 0;
  var right := 0;
  for (r: rows) {
    set left = max(left, length(r[0]));
    set right = max(right, length(r[1]))
  };
  for (r: rows) {
    gap := left + right + 1 - length(r[0]) - length(r[1]);
    r[0] + spaces(gap) + r[1]
  }
};

max(a: int, b: int): int := if (a >= b) then { a } else { b };

align(("rent", "1200"), ("food", "350"), ("insurance", "80"))
