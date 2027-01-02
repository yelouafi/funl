// Turn the rows of a table into columns; the rows must have one length.
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
width(row: tuple): int := { var n := 0; for (:row) { set n = n + 1 }; n };
table(rows: array[array[int]])<decides> := {
  for (row: rows) { width(row) = width(rows[0]) };
  rows
};

transpose(rows: table): table :=
  if (first := rows[0]) then {
    for (first[column: int]) {
      for (row: rows) { row[column] }
    }
  } else {
    ()
  };

transpose((1, 2, 3), (4, 5, 6))
