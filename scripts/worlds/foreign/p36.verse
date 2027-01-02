// Drop the repeats from a list, keeping the first of each.
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });

unique(xs: array[int]): array[int] :=
  for (xs[i: int] = (x: int); if (xs[j: int] = x; j < i) then { fail } else { x }) {
    x
  };

unique(3, 1, 3, 2, 1, 5)
