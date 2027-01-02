// The first free slot of a given length between two hours of a day.
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
pos(n: int)<decides> := { n > 0; n };
meeting(start: int, end: int)<decides> := { start < end; (start, end) };
agenda(ms: array[meeting])<decides> := {
  for (i: int; m := ms[i]; n := ms[i + 1]) { m[1] <= n[0] };
  ms
};

clear(m: meeting, start: int, end: int)<decides> := one { (m[1] <= start) | (m[0] >= end) };

firstSlot(busy: agenda, length: pos, open: int, close: int)<decides>: int := one {
  start := (open | busy[i: int][1]);
  start >= open;
  start + length <= close;
  for (m: busy) { clear[m, start, start + length] };
  start
};

day := ((9, 10), (10, 12), (13, 15));
firstSlot[day, 1, 9, 17] | firstSlot[day, 2, 9, 17] | firstSlot[day, 3, 9, 17]
