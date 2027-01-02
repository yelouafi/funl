// Merge busy times that touch or overlap; the input is in order of start.
slot := type{(from: int, to: int where from <= to)};
slots(xs: tuple)<decides> := {
  for (x: xs) { slot[x] };
  for (i: int; a := xs[i]; b := xs[i + 1]) { a[0] <= b[0] };
  xs
};

merge(busy: slots): slots := {
  if (first := busy[0]) then {
    var done := ();
    var current := first;
    for (s: busy) {
      if (s[0] <= current[1])
        then { set current = (current[0], max(current[1], s[1])) }
        else { set done = done + (current,); set current = s }
    };
    done + (current,)
  } else { () }
};

max(a: int, b: int): int := if (a > b) then { a } else { b };

merge((1, 3), (2, 6), (6, 7), (9, 10), (9, 9))
