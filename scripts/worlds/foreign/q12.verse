// Insertion sort.
ints(xs: tuple)<decides> := for (x: xs) { int[x] };

insert(x: int, sorted: ints): ints :=
  for (y: sorted; y <= x) { y } + (x,) + for (y: sorted; y > x) { y };

sort(xs: ints): ints := {
  var out := ();
  for (x: xs) { set out = insert(x, out) };
  out
};

sort(5, 3, 9, 3, -1, 7)
