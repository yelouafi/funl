// Binary search: the first position of a number in a sorted list, or failure.
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
nat(n: int)<decides> := { n >= 0; n };
sortedList(xs: array[int])<decides> := {
  for (i: int; x := xs[i]; y := xs[i + 1]) { x <= y };
  xs
};
size(xs: tuple): nat := { var n := 0; for (:xs) { set n = n + 1 }; n };
half(n: nat): nat := if (n < 2) then { 0 } else { 1 + half[n - 2] };

// The first position in lo..hi whose number is not below x.
lowerBound(xs: sortedList, x: int, lo: nat, hi: nat): nat :=
  if (lo < hi) then {
    middle := lo + half(hi - lo);
    if (xs[middle] < x) then {
      lowerBound[xs, x, middle + 1, hi]
    } else {
      lowerBound[xs, x, lo, middle]
    }
  } else {
    lo
  };

find(xs: sortedList, x: int)<decides>: nat := {
  place := lowerBound(xs, x, 0, size(xs));
  xs[place] = x;
  place
};

primes := (2, 3, 5, 7, 7, 11, 13);
for (x: (7, 2, 13, 6, 20); i := find[primes, x]) { (x, i) }
