// References that functions share, without alloc, read and write: the heap is a value that is handed on.
// A type can then speak of the heap before a call and after it, which it can't with real references.
nat(n: any)<decides> := { int[n]; n >= 0; n };
heap(h: any)<decides> := if (h = ()) then { h } else { exists v, r { h = (v, r); int[v]; heap[r]; h } };
size(h: heap): nat := if (h = ()) then { 0 } else { 1 + size(h[1]) };

// A place is counted from the end, so a new reference in front, (v, h), moves none.
place(h: any) := ((p: nat)<decides> => { heap[h]; p < size(h); p });
get(h: heap, p: place(h)): int := if (p = size(h) - 1) then { h[0] } else { get(h[1], p) };
written(h: any, p: any, v: any) := ((g: heap)<decides> => {
  heap[h]; place[h][p]; int[v]; size(g) = size(h); get(g, p) = v; g });
put(h: heap, p: place(h), v: int): written(h, p, v) :=
  if (p = size(h) - 1) then { (v, h[1]) } else { (h[0], put(h[1], p, v)) };

// What is written to p changes no other reference q, and neither does a new one.
unlike(a: int, b: int)<decides> := { if (a < b) then { 0 } else { a > b }; 0 };
keeps(h: heap, p: place(h), v: int, q: place(h) where (unlike[q, p])):
    type{u: int where get(put(h, p, v), q) = get(h, q)} :=
  if (p = size(h) - 1) then { 0 } else {
    if (q = size(h) - 1) then { 0 } else { keeps(h[1], p, v, q) } };
fresh(h: heap, v: int, q: place(h)): type{u: int where get((v, h), q) = get(h, q)} := 0;

// A counter that two calls share.
tick(h: heap, c: place(h)): type{g: heap where (size(g) = size(h); get(g, c) = get(h, c) + 1)} :=
  put(h, c, get(h, c) + 1);
twice(h: heap, c: place(h)): type{g: heap where (size(g) = size(h); get(g, c) = get(h, c) + 2)} :=
  tick(tick(h, c), c);

// p and q may be the same reference.
swap(h: heap, p: place(h), q: place(h)):
    type{g: heap where (size(g) = size(h); get(g, p) = get(h, q); get(g, q) = get(h, p))} := {
  a := get(h, p); b := get(h, q); g := put(h, p, b);
  if (p = q) then { put(g, q, a) } else { keeps(g, q, a, p); put(g, q, a) } };

h := (7, (8, (9, ())));
swapped := swap(h, 0, 2);
(get(swapped, 0), get(swapped, 1), get(swapped, 2))
