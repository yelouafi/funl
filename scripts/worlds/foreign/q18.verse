// Which items to order again, and how many of each.
nat(n: int)<decides> := { n >= 0; n };
item := type{(name: string, have: nat, want: nat)};
stock(xs: tuple)<decides> := for (x: xs) { item[x] };

orders(shelf: stock): tuple :=
  for (it: shelf; it[1] < it[2]) {
    missing := it[2] - it[1];
    (it[0], missing)
  };

orders(("nails", 40, 100), ("screws", 80, 50), ("glue", 0, 3))
