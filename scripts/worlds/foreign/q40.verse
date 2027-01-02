// A search tree of numbers: () or (left, number, right).
tree(t: any)<decides> := if (t = ()) then { t } else { t = (l: tree, n: int, r: tree) };

insert(t: tree, x: int): tree :=
  if (t = ()) then { ((), x, ()) }
  else {
    (left: tree, n: int, right: tree) = t;
    if (x = n) then { t } else {
      if (x < n) then { (insert[left, x], n, right) } else { (left, n, insert[right, x]) }
    }
  };

flatten(t: tree): tuple :=
  if (t = ()) then { () } else { flatten[t[0]] + (t[1],) + flatten[t[2]] };

var t := ();
for (x: (5, 2, 8, 2, 9, 3)) { set t = insert(t, x) };
(t, flatten(t))
