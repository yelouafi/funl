// Add a booking to a sorted list of separate intervals, merging what it touches.
span(lo: int, hi: int)<decides> := { lo <= hi; (lo, hi) };
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
spans(list: array[span])<decides> := {
  for (i: int; (_, hi: int) = list[i]; (lo: int, _) = list[i + 1]) { hi < lo };
  list
};

addSpan(list: spans, new: span): spans := {
  var lo := new[0];
  var hi := new[1];
  before := for (s: list; s[1] < new[0]) { s };
  after := for (s: list; s[0] > new[1]) { s };
  for (s: list; s[1] >= new[0]; s[0] <= new[1]) {
    set lo = if (s[0] < lo) then { s[0] } else { lo };
    set hi = if (s[1] > hi) then { s[1] } else { hi }
  };
  before + ((lo, hi),) + after
};

addSpan(((1, 3), (5, 6), (8, 10), (14, 15)), (6, 9))
