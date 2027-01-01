// A line of text with a cursor: (left, right). Letters are numbers.
// left has the letter next to the cursor first, right too.
letters(xs: any)<decides> := if (xs = ()) then { xs } else {
  exists h, r { xs = (h, r); int[h]; letters[r]; xs } };
line(l: any)<decides> := exists a, b { l = (a, b); letters[a]; letters[b]; l };

join(xs: letters, ys: letters): letters :=
  if (xs = ()) then { ys } else { (xs[0], join(xs[1], ys)) };
reverse(xs: letters): letters :=
  if (xs = ()) then { () } else { join(reverse(xs[1]), (xs[0], ())) };
// Joining three is the same in either order.
three_is(xs: any, ys: any, zs: any) := ((r: letters)<decides> => { letters[xs]; letters[ys]; letters[zs];
  r = join(join(xs, ys), zs); r = join(xs, join(ys, zs)); r });
three(xs: letters, ys: letters, zs: letters): three_is(xs, ys, zs) :=
  if (xs = ()) then { join(ys, zs) } else { (xs[0], three(xs[1], ys, zs)) };
count(xs: letters): int := if (xs = ()) then { 0 } else { 1 + count(xs[1]) };

before(l: line): letters := reverse(l[0]);
text(l: line): letters := join(before(l), l[1]);

// A letter h between a and b: the text is the same with the cursor before h or after h.
over(a: any, h: any, b: any) := ((t: letters)<decides> => { letters[a]; int[h]; letters[b];
  t = join(reverse((h, a)), b); t = join(reverse(a), (h, b)); t });
pass(a: letters, h: int, b: letters): over(a, h, b) := three(reverse(a), (h, ()), b);

// The same text, with by more letters before the cursor.
moved(l: any, by: any) := ((r: line)<decides> => { line[l]; int[by];
  text(r) = text(l); count(r[0]) = count(l[0]) + by; r });
go_left(l: line where (l[0] = (:any, :any))): moved(l, -1) :=
  { pass(l[0][1], l[0][0], l[1]); (l[0][1], (l[0][0], l[1])) };
go_right(l: line where (l[1] = (:any, :any))): moved(l, 1) :=
  { pass(l[0], l[1][0], l[1][1]); ((l[1][0], l[0]), l[1][1]) };

// The same text, with the cursor before its first letter.
at_start(l: any) := ((r: line)<decides> => { line[l]; text(r) = text(l); r[0] = (); r });
walked(a: any, b: any) := ((r: line)<decides> => { letters[a]; letters[b];
  text(r) = join(reverse(a), b); r[0] = (); r });
walk(a: letters, b: letters): walked(a, b) :=
  if (a = ()) then { ((), b) } else { pass(a[1], a[0], b); walk(a[1], (a[0], b)) };
home(l: line): at_start(l) := walk(l[0], l[1]);

// The text is what was before the cursor, c, and what was after it. The cursor is after c.
typed(c: any, l: any) := ((r: line)<decides> => { int[c]; line[l];
  text(r) = join(before(l), (c, l[1])); before(r) = join(before(l), (c, ())); r });
insert(c: int, l: line): typed(c, l) :=
  { three(before(l), (c, ()), l[1]); ((c, l[0]), l[1]) };

// What is after the cursor stays, and the letter before it is gone.
erased(l: any) := ((r: line)<decides> => { line[l]; r[1] = l[1];
  if (l[0] = ()) then { r = l } else { join(before(r), (l[0][0], ())) = before(l) }; r });
delete(l: line): erased(l) := if (l[0] = ()) then { l } else { (l[0][1], l[1]) };

// Deleting what was just typed gives the line back.
undone(c: any, l: any) := ((u: int)<decides> => { int[c]; line[l]; delete(insert(c, l)) = l; u });
delete_undoes_insert(c: int, l: line): undone(c, l) := 0;
0
