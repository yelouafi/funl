// Split a list in two: the numbers that pass a test, and the others.
ints(xs: tuple)<decides> := for (x: xs) { int[x] };

partition(test: type{(:int)<decides> => :int}, xs: ints): type{(:ints, :ints)} := {
  yes := for (x: xs; test[x]) { x };
  no := for (x: xs; if (test[x]) then { fail } else { x }) { x };
  (yes, no)
};

above(limit: int) := ((n: int)<decides> => { n > limit; n });

(partition(above(10), (4, 15, 8, 23)), partition(above(0), (1, 2)))
