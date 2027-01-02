// The common part of two half-open intervals, if they have one.
interval := type{(lo: int, hi: int where lo < hi)};

min(a: int, b: int): int := if (a < b) then { a } else { b };
max(a: int, b: int): int := if (a > b) then { a } else { b };

overlap(a: interval, b: interval)<decides>: interval := {
  lo := max(a[0], b[0]);
  hi := min(a[1], b[1]);
  lo < hi;
  (lo, hi)
};

(overlap[(9, 12), (11, 15)], all { overlap[(1, 2), (2, 3)] })
