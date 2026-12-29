// Ordinary programs that the checker was developed on.
export const ordinary: readonly string[] = [
  "nat(x: int)<decides> := { x >= 0; x }; fib(n: nat): nat := if (n < 2) then { n } else { fib[n-1] + fib[n-2] }; fib[7]",
  "max(a: int, b: int): int := if (a < b) then { b } else { a }; maxOf(xs: tuple, i: int, best: int)<decides>: int := { i >= 0; if (x := int[xs[i]]) then { maxOf[xs, i + 1, max[best, x]] } else { best } }; maxOf[(3, 1, 4), 0, 0]",
  "filter(p: type{(:any)<decides> => :any}, xs: tuple): tuple := for (x: xs; p[x]) { x }; filter[((x: int)<decides> => { x > 1; x }), (1, 2, 3)]",
  "zip(xs: tuple, ys: tuple): tuple := for (i: int; x := xs[i]; y := ys[i]) { (x, y) }; zip[(1, 2, 3), (4, 5)]",
  "ints(a: tuple)<decides> := for (x: a) { int[x] }; insert(x: int, xs: ints): ints := if (y := xs[0]) then { rest := for (i: int; z := xs[i]; i > 0) { z }; if (x <= y) then { (x,) + xs } else { (y,) + insert[x, rest] } } else { (x,) }; sort(xs: ints): ints := if (y := xs[0]) then { rest := for (i: int; z := xs[i]; i > 0) { z }; insert[y, sort[rest]] } else { () }; sort[(3, 1, 2)]",
  "ints(a: tuple)<decides> := for (x: a) { int[x] }; search(xs: ints, x: int, lo: int, hi: int)<decides>: int := { lo < hi; m := lo; y := xs[m]; if (y = x) then { m } else { search[xs, x, m + 1, hi] } }; search[(1, 3, 5), 5, 0, 3]",
  "nat(x: int)<decides> := { x >= 0; x }; divides(d: int, n: int, k: nat)<decides> := { if (d * k = n) then { k } else { k > 0; divides[d, n, k - 1] } }; prime(n: nat)<decides> := { n > 1; ds := all { d := rng[2, n - 1]; divides[d, n, n] }; ds = (); n }; rng(lo: int, hi: int)<iterates>: int := { lo <= hi; (lo | rng[lo + 1, hi]) }; all { p := rng[2, 12]; prime[p] }",
  "nat(x: int)<decides> := { x >= 0; x }; rng(lo: int, hi: int)<iterates>: int := { lo <= hi; (lo | rng[lo + 1, hi]) }; safe(q: int, qs: tuple, d: int)<decides> := if (p := int[qs[d - 1]]) then { (p < q) | (p > q); d >= 1; (p - q < d) | (p - q > d) ; safe[q, qs, d + 1] } else { 1 }; 1",
  "insertT(x: int, t: any)<decides>: any := if (t = ()) then { ((), x, ()) } else { exists l, v, r { t = (l, v, r); if (x < int[v]) then { (insertT[x, l], v, r) } else { (l, v, insertT[x, r]) } } }; insertT[2, insertT[3, ()]]",
  "sumT(t: any)<decides>: int := if (t = ()) then { 0 } else { exists l, v, r { t = (l, v, r); sumT[l] + int[v] + sumT[r] } }; sumT[((), 3, ((), 4, ()))]",
  "pow(b: int, n: int)<decides>: int := { n >= 0; if (n = 0) then { 1 } else { b * pow[b, n - 1] } }; pow[2, 10]",
  "rev(xs: tuple): tuple := if (x := xs[0]) then { rest := for (i: int; z := xs[i]; i > 0) { z }; rev[rest] + (x,) } else { () }; rev[(1, 2, 3)]",
  "fold(f: type{(:int, :int) => :int}, z: int, xs: tuple, i: int)<decides>: int := { i >= 0; if (x := int[xs[i]]) then { fold[f, f[z, x], xs, i + 1] } else { z } }; fold[((a: int, b: int) => a + b), 0, (1, 2, 3), 0]",
  "collatz(n: int, fuel: int)<decides>: int := { fuel > 0; if (n = 1) then { 0 } else { 1 + collatz[3 * n + 1, fuel - 1] } }; one { collatz[5, 5] | 7 }",
  "digits(n: int)<decides>: tuple := { n >= 0; if (n < 10) then { (n,) } else { q := div[n, 10]; digits[q] + (n - 10 * q,) } }; div(a: int, b: int)<decides>: int := { a >= 0; b > 0; if (a < b) then { 0 } else { 1 + div[a - b, b] } }; digits[123]",
  "flat(t: any): tuple := if (int[t]) then { (t,) } else { join[for (x: t) { flat[x] }, 0] }; join(ts: tuple, i: int): tuple := if (t := tuple[ts[i]]) then { t + join[ts, i + 1] } else { () }; flat[(1, (2, 3), ((4,),))]",
  "last(xs: tuple)<decides> := xs[len[xs] - 1]; len(xs: tuple): int := lenFrom[xs, 0]; lenFrom(xs: tuple, i: int): int := if (xs[i]) then { 1 + lenFrom[xs, i + 1] } else { 0 }; last[(1, 2, 3)]",
  "merge(xs: ints, ys: ints): ints := if (x := xs[0]) then { if (y := ys[0]) then { if (x <= y) then { (x,) + merge[tail[xs], ys] } else { (y,) + merge[xs, tail[ys]] } } else { xs } } else { ys }; tail(xs: ints): ints := for (i: int; z := xs[i]; i > 0) { z }; ints(a: tuple)<decides> := for (x: a) { int[x] }; merge[(1, 4), (2, 3)]",
  "total(xs: tuple, i: int): int := if (x := xs[i]; int[x]) then { x + total[xs, i+1] } else {0};size(t: any): int := if (int[t]) then {1} else { 1 + total[for (x: t) { size[x] }, 0] };  size[(1,(2,3))]",
  "tree(t: any)<decides> := if (int[t]) then {t} else { for (x: t) { tree[x] }}; tree[(1,(2,3))]",
  "deep(t: any)<iterates> := if (int[t]) then {t} else { x := (:t); deep[x] }; all{deep[(1,(2,3))]}",
  "ints(a: tuple)<decides> := for (x: a) {int[x]}; cat(a: ints, b: ints): ints := a + b; \nquick(xs: ints): ints := if (p := xs[0]) then { rest := all { i: int; i > 0; xs[i] }; quick[for(x: rest; x < p) {x}] + ((p,) + quick[for(x: rest; x >= p) {x}]) } else { () }; quick[(3,1,2)]",
  "gcd(a: int, b: int)<decides>: int := { a>=0; b>=0; if (b = 0) then {a} else { gcd[b, mod[a,b]]}}; mod(a: int, b: int)<decides>: int := {a >= 0; b > 0; if (a < b) then {a} else {mod[a-b,b]}}; gcd[12,18]",
  "ack(m: int, n: int)<decides>: int := { m >= 0; n >= 0; if (m = 0) then {n+1} else { if (n = 0) then { ack[m-1, 1]} else { ack[m-1, ack[m, n-1]]}}}; ack[2,2]",
  "perm(xs: tuple)<iterates> := if (xs = ()) then {()} else { x := xs[i:int]; rest := all{ j: int; y := xs[j]; ((j < i) | (j > i)); y}; (x,) + perm[rest]}; all{perm[(1,2,3)]}",
  "pyth(n: int) := all { a := rng[1,n]; b := rng[a,n]; c:= rng[b,n]; a*a+b*b=c*c; (a,b,c)}; rng(lo: int, hi: int)<iterates> := (lo <= hi; lo | rng[lo + 1, hi]); pyth[10]",
  "fold(f: type{(:int, :int) => :int}, z: int, xs: tuple, i: int)<decides>: int := { i >= 0; if (x := int[xs[i]]) then { fold[f, f[z, x], xs, i + 1] } else { z } }; fold[((a: int, b: int) => a + b), 0, (1, 2, 3), 0]",
  "fold(f: type{(:int, :int) => :int}, z: int, xs: tuple, i: int)<decides>: int := { i >= 0; if (x := int[xs[i]]) then { fold[f, f[z, x], xs, i + 1] } else { z } }; scale(k: int, xs: tuple)<decides>: int := fold[((a: int, b: int) => a + k * b), 0, xs, 0]; scale[2, (1, 2, 3)]; add(a: int, b: int): int := a + b; fold[add, 0, (1, 2), 0] | scale[3, (1, 2)]",
  "iter(f: type{(:any)<decides> => :any}, x: any, n: int)<decides> := { n >= 0; if (n = 0) then { x } else { iter[f, f[x], n - 1] } }; iter[((x: any)<decides> => { y := int[x]; y + 1 }), 0, 4]",
  "mapT(f: type{(:any)<decides> => :any}, t: any)<decides>: any := if (t = ()) then { () } else { exists l, v, r { t = (l, v, r); (mapT[f, l], f[v], mapT[f, r]) } }; bump(n: int, t: any)<decides> := mapT[((x: any)<decides> => { int[x] + n }), t]; bump[2, ((), 3, ((), 4, ()))]",
  "until(p: type{(:int)<decides> => :any}, lo: int, hi: int)<decides>: int := { lo < hi; if (p[lo]) then { lo } else { until[p, lo + 1, hi] } }; until[((x: int)<decides> => { x * x > 20; x }), 0, 100]",
];

// Programs written afterwards, and run once before anything was changed for them.
export const unseen: readonly string[] = [
  "bubble(xs: ints): ints := if (a := xs[0]; b := xs[1]) then { rest := for (i: int; z := xs[i]; i > 1) { z }; if (a <= b) then { (a,) + bubble[(b,) + rest] } else { (b,) + bubble[(a,) + rest] } } else { xs }; ints(a: tuple)<decides> := for (x: a) { int[x] }; bubble[(3, 1, 2)]",
  "isqrt(n: int, r: int)<decides>: int := { n >= 0; r >= 0; if ((r + 1) * (r + 1) > n) then { r } else { isqrt[n, r + 1] } }; isqrt[17, 0]",
  "range(lo: int, hi: int): tuple := if (lo >= hi) then { () } else { (lo,) + range[lo + 1, hi] }; range[1, 5]",
  "contains(xs: tuple, y: any)<decides> := one { x := (:xs); x = y; x }; contains[(1, 2, 3), 2]",
  "count(xs: tuple, y: any): int := len[for (x: xs; x = y) { x }]; len(xs: tuple): int := if (xs = ()) then { 0 } else { 1 + len[for (i: int; x := xs[i]; i > 0) { x }] }; count[(1, 2, 1), 1]",
  "minOf(xs: tuple)<decides>: int := { x := int[xs[0]]; rest := for (i: int; z := xs[i]; i > 0) { z }; if (m := minOf[rest]) then { if (m < x) then { m } else { x } } else { x } }; minOf[(3, 1, 2)]",
  "nat(x: int)<decides> := { x >= 0; x }; choose(n: nat, k: nat): int := if (k = 0) then { 1 } else { if (n = 0) then { 0 } else { choose[n - 1, k - 1] + choose[n - 1, k] } }; choose[5, 2]",
  "hanoi(n: int, a: int, b: int, c: int)<decides>: tuple := { n >= 0; if (n = 0) then { () } else { hanoi[n - 1, a, c, b] + ((a, b),) + hanoi[n - 1, c, b, a] } }; hanoi[2, 1, 2, 3]",
  "even(n: int)<decides>: int := { n >= 0; if (n = 0) then { 1 } else { odd[n - 1] } }; odd(n: int)<decides>: int := { n > 0; even[n - 1] }; even[4]",
  "depth(t: any)<decides>: int := if (t = ()) then { 0 } else { exists l, v, r { t = (l, v, r); a := depth[l]; b := depth[r]; if (a < b) then { b + 1 } else { a + 1 } } }; depth[((), 1, ((), 2, ()))]",
  "inorder(t: any)<decides>: tuple := if (t = ()) then { () } else { exists l, v, r { t = (l, v, r); inorder[l] + (v,) + inorder[r] } }; inorder[((), 1, ((), 2, ()))]",
  "member(x: int, t: any)<decides> := { exists l, v, r { t = (l, v, r); if (x = v) then { x } else { if (x < int[v]) then { member[x, l] } else { member[x, r] } } } }; member[2, ((), 1, ((), 2, ()))]",
  "sublists(xs: tuple)<iterates>: tuple := if (xs = ()) then { () } else { x := xs[0]; rest := for (i: int; z := xs[i]; i > 0) { z }; s := sublists[rest]; (s | (x,) + s) }; all { sublists[(1, 2)] }",
  "subsetSum(xs: tuple, goal: int)<iterates>: tuple := if (x := int[xs[0]]) then { rest := for (i: int; z := xs[i]; i > 0) { z }; (subsetSum[rest, goal] | (x,) + subsetSum[rest, goal - x]) } else { goal = 0; () }; all { subsetSum[(1, 2, 3), 3] }",
  "dedup(xs: tuple): tuple := if (x := xs[0]) then { (x,) + dedup[for (i: int; z := xs[i]; i > 0; differs[z, x]) { z }] } else { () }; differs(a: any, b: any)<decides> := if (a = b) then { fail } else { 1 }; dedup[(1, 2, 1)]",
  "eval(e: any)<decides>: int := if (n := int[e]) then { n } else { exists op, a, b { e = (op, a, b); if (op = 0) then { eval[a] + eval[b] } else { eval[a] * eval[b] } } }; eval[(0, 1, (1, 2, 3))]",
  "mapT(f: type{(:any)<decides> => :any}, xs: tuple)<decides>: tuple := for (x: xs) { f[x] }; compose(f: type{(:int) => :int}, g: type{(:int) => :int}, x: int): int := f[g[x]]; compose[((x: int) => x + 1), ((x: int) => x * 2), 3]",
  "interleave(xs: tuple, ys: tuple): tuple := if (x := xs[0]) then { rest := for (i: int; z := xs[i]; i > 0) { z }; (x,) + interleave[ys, rest] } else { ys }; interleave[(1, 2), (3, 4)]",
  "powmod(b: int, e: int, m: int)<decides>: int := { e >= 0; m > 0; if (e = 0) then { 1 } else { mod[b * powmod[b, e - 1, m], m] } }; mod(a: int, m: int)<decides>: int := { m > 0; a >= 0; if (a < m) then { a } else { mod[a - m, m] } }; powmod[2, 5, 7]",
  "color(x: any)<iterates> := (1 | 2 | 3); map3(x: int)<iterates> := { a := color[0]; b := color[0]; c := color[0]; ((a < b) | (a > b)); ((b < c) | (b > c)); (a, b, c) }; all { map3[0] }",
  "transpose(m: tuple, i: int)<decides>: tuple := { i >= 0; if (m[0][i]) then { (for (row: m) { row[i] },) + transpose[m, i + 1] } else { () } }; transpose[((1, 2), (3, 4)), 0]",
  "prefix(p: any, xs: any)<decides> := if (p = ()) then { 1 } else { exists a, q, ys { p = (a, q); xs = (a, ys); prefix[q, ys] } }; prefix[(1, ()), (1, (2, ()))]",
  "halve(n: int)<decides>: int := { n >= 0; if (n < 2) then { 0 } else { 1 + halve[n - 2] } }; log(n: int)<decides>: int := { n > 0; if (n = 1) then { 0 } else { 1 + log[halve[n]] } }; log[9]",
  "takeWhile(p: type{(:any)<decides> => :any}, xs: tuple, i: int)<decides>: tuple := { i >= 0; if (x := xs[i]; p[x]) then { (x,) + takeWhile[p, xs, i + 1] } else { () } }; takeWhile[((x: any)<decides> => { int[x] < 3; x }), (1, 2, 3, 1), 0]",
  "runs(xs: tuple, i: int, prev: any, n: int)<decides>: tuple := { i >= 0; if (x := xs[i]) then { if (x = prev) then { runs[xs, i + 1, prev, n + 1] } else { ((prev, n),) + runs[xs, i + 1, x, 1] } } else { ((prev, n),) } }; runs[(1, 1, 2), 0, 1, 0]",
];

/**
 * Programs that define their own types: tests that call themselves, such as a
 * sorted list or a search tree.
 */
export const typed: readonly string[] = [
  `nat(n: int)<decides> := { n >= 0; n };
nats(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); nat[h]; nats[t]; xs } };
sum(xs: nats): nat := if (xs = ()) then { 0 } else { exists h, t { xs = (h, t); h + sum[t] } };
upto(n: nat): nats := if (n = 0) then { () } else { (n, upto[n - 1]) };
append(xs: nats, ys: nats): nats := if (xs = ()) then { ys } else { exists h, t { xs = (h, t); (h, append[t, ys]) } };
sum[append[upto[3], upto[2]]]`,
  `expr(e: any)<decides> := { exists tag, l, r { e = (tag, l, r); if (tag = 0) then { int[l]; r = 0; e } else { tag = 1; expr[l]; expr[r]; e } } };
eval(e: expr): int := { exists tag, l, r { e = (tag, l, r); if (tag = 0) then { l } else { eval[l] + eval[r] } } };
mirror(e: expr): expr := { exists tag, l, r { e = (tag, l, r); if (tag = 0) then { e } else { (1, mirror[r], mirror[l]) } } };
double(e: expr): expr := (1, e, e);
eval[double[mirror[(1, (0, 3, 0), (0, 4, 0))]]]`,
  `even(n: int)<decides> := if (n = 0) then { n } else { n > 0; even[n - 2]; n };
double(n: int)<decides>: even := { n >= 0; if (n = 0) then { 0 } else { double[n - 1] + 2 } };
half(n: even): int := if (n = 0) then { 0 } else { half[n - 2] + 1 };
half[double[4]]`,
  `vector(n: int, xs: any)<decides> := if (n = 0) then { xs = (); xs } else { n > 0; exists h, t { xs = (h, t); int[h]; vector[n - 1, t]; xs } };
zeros(n: int)<decides>: ((r: any)<decides> => { vector[n, r]; r }) := { n >= 0; if (n = 0) then { () } else { (0, zeros[n - 1]) } };
dot(n: int, xs: any, ys: any)<decides>: int := { vector[n, xs]; vector[n, ys]; if (n = 0) then { 0 } else { exists x, s, y, t { xs = (x, s); ys = (y, t); x * y + dot[n - 1, s, t] } } };
dot[3, (1, (2, (3, ()))), zeros[3]]`,
  `tree(t: any)<decides> := if (t = ()) then { t } else { exists l, v, r { t = (l, v, r); tree[l]; int[v]; tree[r]; t } };
size(t: tree): int := if (t = ()) then { 0 } else { exists l, v, r { t = (l, v, r); size[l] + 1 + size[r] } };
insert(x: int, t: tree): tree := if (t = ()) then { ((), x, ()) } else { exists l, v, r { t = (l, v, r); if (x < v) then { (insert[x, l], v, r) } else { (l, v, insert[x, r]) } } };
flip(t: tree): tree := if (t = ()) then { () } else { exists l, v, r { t = (l, v, r); (flip[r], v, flip[l]) } };
size[insert[3, insert[5, flip[((), 1, ())]]]]`,
  `bst(low: int, high: int, t: any)<decides> := if (t = ()) then { t } else { exists l, v, r { t = (l, v, r); int[v]; low <= v; v <= high; bst[low, v, l]; bst[v, high, r]; t } };
insert(low: int, high: int, x: int, t: any)<decides>: ((r: any)<decides> => { bst[low, high, r]; r }) := { low <= x; x <= high; bst[low, high, t]; if (t = ()) then { ((), x, ()) } else { exists l, v, r { t = (l, v, r); if (x <= v) then { (insert[low, v, x, l], v, r) } else { (l, v, insert[v, high, x, r]) } } } };
insert[0, 9, 3, ((), 5, ())]`,
  `sorted(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); int[h]; sorted[t]; if (t = ()) then { xs } else { h <= int[t[0]]; xs } } };
inserted(x: int, xs: any, r: any)<decides> := { sorted[r]; if (r[0] = x) then { r } else { tuple[xs]; r[0] = xs[0]; r } };
insert(x: int, xs: sorted): ((r: any)<decides> => { inserted[x, xs, r]; r }) := if (xs = ()) then { (x, ()) } else { exists h, t { xs = (h, t); if (x <= h) then { (x, xs) } else { (h, insert[x, t]) } } };
ints(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); int[h]; ints[t]; xs } };
sort(xs: ints): sorted := if (xs = ()) then { () } else { exists h, t { xs = (h, t); insert[h, sort[t]] } };
sort[(3, (1, (2, ())))]`,
  `ints(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); int[h]; ints[t]; xs } };
code(depth: int, c: any)<decides> := if (c = ()) then { depth = 1; c } else { exists op, n, rest { c = ((op, n), rest); if (op = 0) then { int[n]; code[depth + 1, rest]; c } else { op = 1; n = 0; depth >= 2; code[depth - 1, rest]; c } } };
stack(depth: int, s: any)<decides> := if (depth = 0) then { s = (); s } else { depth > 0; exists h, t { s = (h, t); int[h]; stack[depth - 1, t]; s } };
run(depth: int, c: any, s: any)<decides>: int := { code[depth, c]; stack[depth, s]; if (c = ()) then { s[0] } else { exists op, n, rest { c = ((op, n), rest); if (op = 0) then { run[depth + 1, rest, (n, s)] } else { exists a, b, t { s = (a, (b, t)); run[depth - 1, rest, (a + b, t)] } } } } };
run[0, ((0, 2), ((0, 3), ((1, 0), ()))), ()]`,
  `ints(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); int[h]; ints[t]; xs } };
onto(xs: ints, ys: ints): ints := if (xs = ()) then { ys } else { exists h, t { xs = (h, t); onto[t, (h, ys)] } };
reverse(xs: ints): ints := onto[xs, ()];
reverse[(1, (2, (3, ())))]`,
  `sameLength(xs: any, ys: any)<decides> := if (xs = ()) then { ys = (); ys } else { exists h, t, k, u { xs = (h, t); ys = (k, u); sameLength[t, u]; ys } };
list(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); list[t]; xs } };
double(x: any): any := (x, x);
mapDouble(xs: list): ((r: any)<decides> => { sameLength[xs, r]; r }) := if (xs = ()) then { () } else { exists h, t { xs = (h, t); (double[h], mapDouble[t]) } };
mapDouble[(1, (2, ()))]`,
  `peano(n: any)<decides> := if (n = ()) then { n } else { exists m { n = (m,); peano[m]; n } };
add(a: peano, b: peano): peano := if (a = ()) then { b } else { exists m { a = (m,); (add[m, b],) } };
mul(a: peano, b: peano): peano := if (a = ()) then { () } else { exists m { a = (m,); add[b, mul[m, b]] } };
toInt(a: peano): int := if (a = ()) then { 0 } else { exists m { a = (m,); toInt[m] + 1 } };
toInt[mul[((),), ((),)]]`,
  `within(low: int, high: int, xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); low <= int[h]; h <= high; within[low, high, t]; xs } };
clamp(low: int, high: int, x: int)<decides>: int := { low <= high; if (x < low) then { low } else { if (x > high) then { high } else { x } } };
clampAll(low: int, high: int, xs: any)<decides>: ((r: any)<decides> => { within[low, high, r]; r }) := { low <= high; if (xs = ()) then { () } else { exists h, t { xs = (h, t); (clamp[low, high, int[h]], clampAll[low, high, t]) } } };
clampAll[0, 5, (7, (-1, (3, ())))]`,
  `expr(e: any)<decides> := { exists tag, a, b { e = (tag, a, b); if (tag = 0) then { int[a]; b = (); e } else { if (tag = 1) then { expr[a]; expr[b]; e } else { tag = 2; expr[a]; expr[b]; e } } } };
eval(e: expr): int := { exists tag, a, b { e = (tag, a, b); if (tag = 0) then { a } else { if (tag = 1) then { eval[a] + eval[b] } else { eval[a] * eval[b] } } } };
simplify(e: expr): expr := { exists tag, a, b { e = (tag, a, b); if (tag = 1) then { x := simplify[a]; y := simplify[b]; if (x = (0, 0, ())) then { y } else { (1, x, y) } } else { e } } };
eval[simplify[(1, (0, 0, ()), (2, (0, 3, ()), (0, 4, ())))]]`,
  `from(low: int, xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); int[h]; low <= h; from[h, t]; xs } };
merge(low: int, xs: any, ys: any)<decides>: ((r: any)<decides> => { from[low, r]; r }) := { from[low, xs]; from[low, ys]; if (xs = ()) then { ys } else { if (ys = ()) then { xs } else { exists a, s, b, t { xs = (a, s); ys = (b, t); if (a <= b) then { (a, merge[a, s, ys]) } else { (b, merge[b, xs, t]) } } } } };
merge[0, (1, (3, ())), (2, (4, ()))]`,
  `list(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); list[t]; xs } };
queue(q: any)<decides> := { exists front, back { q = (front, back); list[front]; list[back]; q } };
onto(xs: list, ys: list): list := if (xs = ()) then { ys } else { exists h, t { xs = (h, t); onto[t, (h, ys)] } };
push(q: queue, x: any): queue := { exists front, back { q = (front, back); (front, (x, back)) } };
pop(q: queue)<decides> := { exists front, back { q = (front, back); if (front = ()) then { exists h, t { onto[back, ()] = (h, t); (h, (t, ())) } } else { exists h, t { front = (h, t); (h, (t, back)) } } } };
pop[push[push[((), ()), 1], 2]]`,
  `perfect(h: int, t: any)<decides> := if (h = 0) then { t = (); t } else { h > 0; exists l, v, r { t = (l, v, r); perfect[h - 1, l]; perfect[h - 1, r]; t } };
build(h: int, v: any)<decides>: ((t: any)<decides> => { perfect[h, t]; t }) := { h >= 0; if (h = 0) then { () } else { (build[h - 1, v], v, build[h - 1, v]) } };
mirror(h: int, t: any)<decides>: ((u: any)<decides> => { perfect[h, u]; u }) := { perfect[h, t]; if (h = 0) then { () } else { exists l, v, r { t = (l, v, r); (mirror[h - 1, r], v, mirror[h - 1, l]) } } };
mirror[2, build[2, 7]]`,
  `from(low: int, xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); int[h]; low <= h; from[h, t]; xs } };
insert(low: int, x: int, xs: any)<decides>: ((r: any)<decides> => { from[low, r]; r }) := { low <= x; from[low, xs]; if (xs = ()) then { (x, ()) } else { exists h, t { xs = (h, t); if (x <= h) then { (h, (x, t)) } else { (h, insert[h, x, t]) } } } };
insert[0, 1, (3, ())]`,
  `type_(t: any)<decides> := if (t = 0) then { t } else { exists a, b { t = (a, b); type_[a]; type_[b]; t } };
order(t: type_): int := if (t = 0) then { 0 } else { exists a, b { t = (a, b); x := order[a] + 1; y := order[b]; if (x < y) then { y } else { x } } };
result(t: type_)<decides>: type_ := { exists a, b { t = (a, b); b } };
order[((0, 0), 0)]`,
  `zeros(xs: any)<decides> := if (xs = ()) then { xs } else { exists t { xs = (0, t); ones[t]; xs } };
ones(xs: any)<decides> := if (xs = ()) then { xs } else { exists t { xs = (1, t); zeros[t]; xs } };
make(n: int)<decides>: zeros := { n >= 0; if (n = 0) then { () } else { (0, (1, make[n - 1])) } };
make[2]`,
  `rose(t: any)<decides> := { exists v, kids { t = (v, kids); int[v]; tuple[kids]; for (k: kids) { rose[k] }; t } };
ints(xs: tuple)<decides> := for (x: xs) { int[x] };
sum(xs: ints): int := if (x := xs[0]) then { rest := for (i: int; y := xs[i]; i > 0) { y }; x + sum[rest] } else { 0 };
total(t: rose): int := { exists v, kids { t = (v, kids); v + sum[for (k: kids) { total[k] }] } };
total[(1, ((2, ()), (3, ())))]`,
  `rose(t: any)<decides> := { exists v, kids { t = (v, kids); int[v]; tuple[kids]; for (k: kids) { rose[k] }; t } };
bump(t: rose): rose := { exists v, kids { t = (v, kids); (v + 1, for (k: kids) { bump[k] }) } };
bump[(1, ((2, ()), (3, ())))]`,
  `expr(e: any)<decides> := { exists tag, a, b { e = (tag, a, b); if (tag = 0) then { int[a]; b = (); e } else { if (tag = 1) then { expr[a]; expr[b]; e } else { tag = 2; block[a]; expr[b]; e } } } };
block(s: any)<decides> := if (s = ()) then { s } else { exists e, rest { s = (e, rest); expr[e]; block[rest]; s } };
evalE(e: expr): int := { exists tag, a, b { e = (tag, a, b); if (tag = 0) then { a } else { if (tag = 1) then { evalE[a] + evalE[b] } else { evalB[a] + evalE[b] } } } };
evalB(s: block): int := if (s = ()) then { 0 } else { exists e, rest { s = (e, rest); evalE[e]; evalB[rest] } };
evalE[(2, ((0, 1, ()), ()), (0, 5, ()))]`,
  `json(j: any)<decides> := if (int[j]) then { j } else { exists tag, x { j = (tag, x); if (tag = 0) then { tuple[x]; for (y: x) { json[y] }; j } else { tag = 1; exists k, v { x = (k, v); int[k]; json[v] }; j } } };
depth(j: json): int := if (int[j]) then { 0 } else { exists tag, x { j = (tag, x); if (tag = 0) then { 1 + maxOf[for (y: x) { depth[y] }] } else { exists k, v { x = (k, v); 1 + depth[v] } } } };
ints(xs: tuple)<decides> := for (x: xs) { int[x] };
maxOf(xs: ints): int := if (x := xs[0]) then { rest := for (i: int; y := xs[i]; i > 0) { y }; m := maxOf[rest]; if (m < x) then { x } else { m } } else { 0 };
depth[(0, (1, (1, (7, (0, (2, 3)))), 4))]`,
  `even(n: any)<decides> := { m := int[n]; m >= 0; if (m = 0) then { n } else { odd[m - 1]; n } };
odd(n: any)<decides> := { m := int[n]; m > 0; even[m - 1]; n };
next(n: even): odd := n + 1;
back(n: odd): even := n - 1;
back[next[4]]`,
  `rose(t: any)<decides> := { exists v, kids { t = (v, kids); int[v]; tuple[kids]; for (k: kids) { rose[k] }; t } };
leaf(v: int): rose := (v, ());
node(v: int, a: rose, b: rose): rose := (v, (a, b));
first(t: rose)<decides>: rose := { exists v, kids { t = (v, kids); kids[0] } };
first[node[1, leaf[2], leaf[3]]]`,
];
/** The same, written afterwards and run once before anything was changed. */
export const typedUnseen: readonly string[] = [
  `term(t: any)<decides> := { exists tag, x { t = (tag, x); if (tag = 0) then { n := int[x]; n >= 0; t } else { if (tag = 1) then { term[x]; t } else { tag = 2; exists f, a { x = (f, a); term[f]; term[a]; t } } } } };
size(t: term): int := { exists tag, x { t = (tag, x); if (tag = 0) then { 1 } else { if (tag = 1) then { 1 + size[x] } else { exists f, a { x = (f, a); size[f] + size[a] } } } } };
shift(d: int, t: term): term := { exists tag, x { t = (tag, x); if (tag = 0) then { if (x >= d) then { (0, x + 1) } else { t } } else { if (tag = 1) then { (1, shift[d + 1, x]) } else { exists f, a { x = (f, a); (2, (shift[d, f], shift[d, a])) } } } } };
size[shift[0, (2, ((1, (0, 0)), (0, 3)))]]`,
  `assoc(xs: any)<decides> := if (xs = ()) then { xs } else { exists k, v, rest { xs = ((k, v), rest); int[k]; int[v]; assoc[rest]; xs } };
lookup(k: int, xs: assoc)<decides>: int := { exists k2, v, rest { xs = ((k2, v), rest); if (k = k2) then { v } else { lookup[k, rest] } } };
insert(k: int, v: int, xs: assoc): assoc := if (xs = ()) then { ((k, v), ()) } else { exists k2, v2, rest { xs = ((k2, v2), rest); if (k = k2) then { ((k, v), rest) } else { ((k2, v2), insert[k, v, rest]) } } };
lookup[2, insert[2, 7, insert[1, 5, ()]]]`,
  `expr(e: any)<decides> := { exists tag, a, b { e = (tag, a, b); if (tag = 0) then { int[a]; e } else { if (tag = 1) then { int[a]; e } else { tag = 2; expr[a]; expr[b]; e } } } };
env(xs: any)<decides> := if (xs = ()) then { xs } else { exists k, v, rest { xs = (k, v, rest); int[k]; int[v]; env[rest]; xs } };
get(k: int, xs: env): int := if (xs = ()) then { 0 } else { exists k2, v, rest { xs = (k2, v, rest); if (k = k2) then { v } else { get[k, rest] } } };
eval(xs: env, e: expr): int := { exists tag, a, b { e = (tag, a, b); if (tag = 0) then { a } else { if (tag = 1) then { get[a, xs] } else { eval[xs, a] + eval[xs, b] } } } };
eval[(1, 10, ()), (2, (1, 1, ()), (0, 5, ()))]`,
  `heap(low: int, t: any)<decides> := if (t = ()) then { t } else { exists l, v, r { t = (l, v, r); int[v]; low <= v; heap[v, l]; heap[v, r]; t } };
merge(low: int, a: any, b: any)<decides>: ((t: any)<decides> => { heap[low, t]; t }) := { heap[low, a]; heap[low, b]; if (a = ()) then { b } else { if (b = ()) then { a } else { exists l, v, r, m, w, s { a = (l, v, r); b = (m, w, s); if (v <= w) then { (l, v, merge[v, r, b]) } else { (m, w, merge[w, a, s]) } } } } };
merge[0, ((), 1, ((), 4, ())), ((), 2, ())]`,
  `row(n: int, xs: any)<decides> := { tuple[xs]; len[xs] = n; for (x: xs) { int[x] }; xs };
len(xs: tuple): int := if (xs[0]) then { 1 + len[for (i: int; x := xs[i]; i > 0) { x }] } else { 0 };
ints(xs: tuple)<decides> := for (x: xs) { int[x] };
matrix(m: tuple)<decides> := for (r: m) { ints[r] };
scale(k: int, m: matrix): matrix := for (r: m) { for (x: r) { k * x } };
scale[2, ((1, 2), (3, 4))]`,
  `file(f: any)<decides> := { exists name, body { f = (name, body); int[name]; if (int[body]) then { f } else { tuple[body]; for (g: body) { file[g] }; f } } };
sum(xs: tuple, i: int)<decides>: int := { i >= 0; if (x := xs[i]) then { int[x] + sum[xs, i + 1] } else { 0 } };
usage(f: file)<decides>: int := { exists name, body { f = (name, body); if (int[body]) then { body } else { sum[for (g: body) { usage[g] }, 0] } } };
rename(k: int, f: file): file := { exists name, body { f = (name, body); if (int[body]) then { (name + k, body) } else { (name + k, for (g: body) { rename[k, g] }) } } };
usage[rename[10, (1, ((2, 100), (3, ((4, 20), (5, 3)))))]]`,
  `tree(t: any)<decides> := if (t = ()) then { t } else { exists l, v, r { t = (l, v, r); tree[l]; int[v]; tree[r]; t } };
forest(ts: any)<decides> := { tuple[ts]; for (t: ts) { tree[t] }; ts };
count(t: tree): int := if (t = ()) then { 0 } else { exists l, v, r { t = (l, v, r); count[l] + 1 + count[r] } };
grow(ts: forest): forest := for (t: ts) { (t, count[t], t) };
grow[((), ((), 5, ()))]`,
  `re(r: any)<decides> := { exists tag, a, b { r = (tag, a, b); if (tag = 0) then { r } else { if (tag = 1) then { int[a]; r } else { if (tag = 2) then { re[a]; re[b]; r } else { tag = 3; re[a]; re[b]; r } } } } };
nullable(r: re)<decides> := { exists tag, a, b { r = (tag, a, b); if (tag = 0) then { r } else { if (tag = 2) then { nullable[a]; nullable[b]; r } else { tag = 3; (nullable[a] | nullable[b]); r } } } };
empty(r: re): int := { exists tag, a, b { r = (tag, a, b); if (tag = 0) then { 1 } else { if (tag = 1) then { 0 } else { if (tag = 2) then { empty[a] * empty[b] } else { empty[a] + empty[b] } } } } };
empty[(3, (1, 5, ()), (0, (), ()))]`,
  `rose(t: any)<decides> := { exists v, kids { t = (v, kids); int[v]; tuple[kids]; for (k: kids) { rose[k] }; t } };
strip(t: rose): rose := { exists v, kids { t = (v, kids); (v, for (k: kids) { k[0] }) } };
strip[(1, ((2, ()), (3, ())))]`,
  `expr(e: any)<decides> := if (int[e]) then { e } else { exists a, b { e = (a, b); expr[a]; expr[b]; e } };
eval(e: expr): int := if (int[e]) then { e } else { exists a, b { e = (a, b); eval[a] + b } };
eval[(1, 2)]`,
  `list(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); int[h]; list[t]; xs } };
some(xs: list)<decides> := { exists h, t { xs = (h, t); xs } };
max(xs: some): int := { exists h, t { xs = (h, t); if (t = ()) then { h } else { m := max[t]; if (m < h) then { h } else { m } } } };
max[(3, (9, (2, ())))]`,
  `list(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); list[t]; xs } };
zipper(z: any)<decides> := { exists l, x, r { z = (l, x, r); list[l]; list[r]; z } };
right(z: zipper): zipper := { exists l, x, r { z = (l, x, r); if (r = ()) then { z } else { exists h, t { r = (h, t); ((x, l), h, t) } } } };
left(z: zipper): zipper := { exists l, x, r { z = (l, x, r); if (l = ()) then { z } else { exists h, t { l = (h, t); (t, h, (x, r)) } } } };
left[right[((), 1, (2, (3, ())))]]`,
];
/** Functions that are made by others: types such as `list[int]`, and local ones. */
export const madeByOthers: readonly string[] = [
  `list(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); int[h]; list[t]; xs } };
map(f: type{(:int) => :int}, xs: list): list := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); (f[h], map[f, t]) } };
map[((x: int) => x * 2), (1, (2, ()))]`,
  `list(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); int[h]; list[t]; xs } };
fold(f: type{(:int, :int) => :int}, z: int, xs: list): int := if (xs = ()) then { z } else { exists h, t { xs = (h, t); f[h, fold[f, z, t]] } };
fold[((a: int, b: int) => a + b), 0, (1, (2, ()))]`,
  `listOf(elem: type{(:any)<decides> => :any}, xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); elem[h]; listOf[elem, t]; xs } };
nat(x: any)<decides> := { 0 <= int[x]; x };
f(xs: any)<decides> := listOf[nat, xs];
f[(1, (2, ()))]`,
  `listOf(elem: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, t { xs = (h, t); elem[h]; listOf[elem][t]; xs } } });
f(xs: listOf[int]): listOf[int] := xs;
f[(1, (2, ()))]`,
  `sumTo(n: int)<decides>: int := { n >= 0; go(k: int, acc: int)<decides>: int := { k >= 0; if (k = 0) then { acc } else { go[k - 1, acc + k] } }; go[n, 0] };
sumTo[5]`,
  `tree(t: any)<decides> := if (t = ()) then { t } else { exists l, v, r { t = (l, v, r); tree[l]; int[v]; tree[r]; t } };
map(f: type{(:int) => :int}, t: tree): tree := if (t = ()) then { t } else { exists l, v, r { t = (l, v, r); (map[f, l], f[v], map[f, r]) } };
map[((x: int) => x + 1), ((), 5, ())]`,
  `list(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); int[h]; list[t]; xs } };
filter(p: type{(:int)<decides> => :any}, xs: list): list := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); if (p[h]) then { (h, filter[p, t]) } else { filter[p, t] } } };
filter[((x: int)<decides> => { x > 1; x }), (1, (2, ()))]`,
  `digits(xs: tuple)<decides> := for (x: xs) { 0 <= int[x]; x <= 9 };
value(xs: digits, i: int, acc: int)<decides>: int := { i >= 0; if (d := xs[i]) then { value[xs, i + 1, 10 * acc + d] } else { acc } };
value[(1, 2, 3), 0, 0]`,
  `shape(s: any)<decides> := { exists tag, a { s = (tag, a); (tag = 0; int[a]) | (tag = 1; exists w, h { a = (w, h); int[w]; int[h] }); s } };
area(s: shape): int := { exists tag, a { s = (tag, a); if (tag = 0) then { a * a } else { a[0] * a[1] } } };
area[(1, (3, 4))]`,
  `pair(p: any)<decides> := { exists a, b { p = (a, b); int[a]; int[b]; p } };
swap(p: pair): pair := (p[1], p[0]);
sortPair(p: pair): pair := if (p[0] <= p[1]) then { p } else { swap[p] };
sortPair[(2, 1)]`,
  `listOf(elem: type{(:any)<decides> => :any}, xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); elem[h]; listOf[elem, t]; xs } };
nat(x: any)<decides> := { 0 <= int[x]; x };
nats(xs: any)<decides> := listOf[nat, xs];
sum(xs: nats): nat := if (xs = ()) then { 0 } else { exists h, t { xs = (h, t); h + sum[t] } };
sum[(1, (2, ()))]`,
  `listOf(elem: type{(:any)<decides> => :any}, xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); elem[h]; listOf[elem, t]; xs } };
sum(xs: ((v: any)<decides> => { listOf[int, v]; v })): int := if (xs = ()) then { 0 } else { exists h, t { xs = (h, t); h + sum[t] } };
sum[(1, (2, ()))]`,
  `list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
total(xs: list[list[int]]): int := if (xs = ()) then { 0 } else { exists h, r { xs = (h, r); sum[h] + total[r] } };
sum(xs: list[int]): int := if (xs = ()) then { 0 } else { exists h, r { xs = (h, r); h + sum[r] } };
total[((1, (2, ())), ((3, ()), ()))]`,
  `list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
nat(n: int)<decides> := { n >= 0; n };
append(xs: list[nat], ys: list[nat]): list[nat] := if (xs = ()) then { ys } else { exists h, r { xs = (h, r); (h, append[r, ys]) } };
append[(1, ()), (2, ())]`,
  `list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
map(f: type{(:int) => :int}, xs: list[int]): list[int] := if (xs = ()) then { xs } else { exists h, r { xs = (h, r); (f[h], map[f, r]) } };
map[((x: int) => x * x), (3, (4, ()))]`,
  `tree(t: any) := ((x: any)<decides> => { if (x = ()) then { x } else { exists l, v, r { x = (l, v, r); tree[t][l]; t[v]; tree[t][r]; x } } });
size(x: tree[any]): int := if (x = ()) then { 0 } else { exists l, v, r { x = (l, v, r); size[l] + 1 + size[r] } };
mirror(x: tree[any]): tree[any] := if (x = ()) then { x } else { exists l, v, r { x = (l, v, r); (mirror[r], v, mirror[l]) } };
size[mirror[((), 1, ((), 2, ()))]]`,
  `list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
reverse(xs: list[any]): list[any] := { go(ys: list[any], acc: list[any]): list[any] := if (ys = ()) then { acc } else { exists h, r { ys = (h, r); go[r, (h, acc)] } }; go[xs, ()] };
reverse[(1, (2, (3, ())))]`,
  `powers(b: int, n: int)<decides>: tuple := { n >= 0; go(k: int)<decides>: tuple := { k >= 0; if (k = 0) then { (1,) } else { rest := go[k - 1]; (b * rest[0],) + rest } }; go[n] };
powers[2, 3]`,
  `below(n: int, xs: any)<decides> := if (xs = ()) then { xs } else { exists h, r { xs = (h, r); int[h] < n; below[n, r]; xs } };
clip(n: int, xs: any)<decides>: ((r: any)<decides> => { below[n + 1, r]; r }) := if (xs = ()) then { () } else { exists h, r { xs = (h, r); if (int[h] < n) then { (h, clip[n, r]) } else { (n, clip[n, r]) } } };
clip[3, (5, (1, ()))]`,
  `f(n: int): int := { go(k: int): int := if (k = 0) then { 0 } else { go[k - 1] }; go[n] };
f[3]`,
  `list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
nat(n: int)<decides> := { n >= 0; n };
dec(xs: list[nat]): list[nat] := if (xs = ()) then { xs } else { exists h, r { xs = (h, r); (h - 1, dec[r]) } };
dec[(1, ())]`,
  `pair(a: any, b: any) := ((p: any)<decides> => { exists x, y { p = (x, y); a[x]; b[y]; p } });
swap(p: pair[int, tuple]): pair[tuple, int] := (p[1], p[0]);
swap[(1, ())]`,
  `option(t: any) := ((o: any)<decides> => { if (o = ()) then { o } else { exists x { o = (x,); t[x]; o } } });
get(o: option[int], d: int): int := if (o = ()) then { d } else { o[0] };
find(xs: tuple, x: int)<decides>: option[int] := { go(i: int)<decides>: option[int] := { i >= 0; if (y := xs[i]) then { if (y = x) then { (i,) } else { go[i + 1] } } else { () } }; go[0] };
get[find[(4, 5, 6), 5], 0 - 1]`,
  `list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
queue(q: any)<decides> := { exists f, b { q = (f, b); list[int][f]; list[int][b]; q } };
rev(xs: list[int], acc: list[int]): list[int] := if (xs = ()) then { acc } else { exists h, r { xs = (h, r); rev[r, (h, acc)] } };
push(q: queue, x: int): queue := (q[0], (x, q[1]));
pop(q: queue)<decides>: queue := { exists f, b { q = (f, b); if (f = ()) then { exists h, r { rev[b, ()] = (h, r); (r, ()) } } else { exists h, r { f = (h, r); (r, b) } } } };
pop[push[push[((), ()), 1], 2]]`,
  `even(n: int)<decides>: int := { n >= 0; e(k: int)<decides>: int := { k >= 0; if (k = 0) then { 1 } else { o[k - 1] } }; o(k: int)<decides>: int := { k >= 0; if (k = 0) then { 0 } else { e[k - 1] } }; e[n] };
even[4]`,
  `f(n: int): int := { go(k: int)<decides>: int := { k >= 0; if (k = 0) then { n } else { exists n { n = k; go[n - 1] } } }; if (r := go[3]) then { r } else { 0 } };
f[7]`,
  `f(n: int): int := { exists m { go(k: int)<decides>: int := { k >= 0; if (k = 0) then { m } else { go[k - 1] } }; r := (if (x := go[1]) then { x } else { 0 }); m = 5; r } };
f[7]`,
  `f(n: int)<decides>: int := { n >= 0; add(m: int, k: int)<decides>: int := { k >= 0; if (k = 0) then { m } else { 1 + add[m, k - 1] } }; a := add[1, n]; b := add[2, n]; a + b };
f[3]`,
  `times(n: int) := ((k: int)<decides> => { k >= 0; if (k = 0) then { 0 } else { n + times[n][k - 1] } });
f(a: int, b: int)<decides>: int := { b >= 0; times[a][b] + times[b][b] };
f[3, 2]`,
  `upto(n: int) := ((x: int)<decides> => { 0 <= x; x <= n; x });
f(n: int, x: int)<decides>: int := { upto[n][x]; n - x };
g(n: int)<decides>: ((r: int)<decides> => { upto[n][r]; r }) := { n > 0; n - 1 };
g[4]`,
  `f(n: int)<decides>: int := { n >= 0; go(k: int, s: any)<decides>: int := { k >= 0; if (k = 0) then { 0 } else { h(x: int): int := x + k; go[k - 1, (s, k)] } }; go[n, ()] };
f[3]`,
  `map(f: type{(:int) => :int}, xs: tuple)<decides>: tuple := for (x: xs) { f[int[x]] };
f(n: int, xs: tuple)<decides>: tuple := { go(k: int, ys: tuple)<decides>: tuple := { k >= 0; if (k = 0) then { ys } else { go[k - 1, map[((x: int) => x + n), ys]] } }; go[2, xs] };
f[10, (1, 2)]`,
  `f(x: int): int := { go(y: any)<decides>: int := { exists x, r { y = (x, r); int[x]; if (r = ()) then { x } else { go[r] } } }; if (z := go[(1, (x, ()))]) then { z } else { 0 - x } };
f[7]`,
  `f(n: int): int := { below(x: int)<decides> := { x < n; x }; g(x: below): int := n - x; if (n > 0) then { g[0] } else { 0 } };
f[4]`,
  `f(n: int): int := { go(k: int) := { if (k <= 0) then { (1 | 2) } else { go[k - 1] } }; one { go[n] } };
f[2]`,
  `f(n: int): tuple := { go(k: int)<iterates> := { k > 0; (k | go[k - 1]) }; all { go[n] } };
f[3]`,
  `f(n: int)<decides>: int := { n >= 0; r := go[n]; go(k: int)<decides>: int := { k >= 0; if (k = 0) then { 0 } else { go[k - 1] } }; r };
f[2]`,
  `f(m: int, xs: tuple)<decides>: tuple := { go(k: int)<decides>: int := { k >= 0; if (k = 0) then { m } else { 1 + go[k - 1] } }; for (x: xs) { go[int[x]] } };
f[5, (1, 2)]`,
  `f(xs: tuple)<decides>: tuple := for (x: xs) { int[x] >= 0; go(k: int)<decides>: int := { k >= 0; if (k = 0) then { x } else { 1 + go[k - 1] } }; go[x] };
f[(1, 2)]`,
  `f(n: int, b: int)<decides>: int := { n >= 0; if (b = 0) then { go(k: int)<decides>: int := { k >= 0; if (k = 0) then { b } else { go[k - 1] } }; go[n] } else { go(k: int)<decides>: int := { k >= 0; if (k = 0) then { n } else { go[k - 1] } }; go[n] } };
(f[2, 0], f[2, 1])`,
  `f(n: int): tuple := all { m := (1 | 2); go(k: int)<decides>: int := { k >= 0; if (k = 0) then { m } else { go[k - 1] } }; go[n] };
f[2]`,
  `adder(n: int) := { go(k: int)<decides>: int := { k >= 0; if (k = 0) then { n } else { 1 + go[k - 1] } }; go };
f(a: int, b: int)<decides>: int := adder[a][b] + adder[b][b];
f[3, 2]`,
  `f(n: int)<decides>: tuple := { n >= 0; exists m { go(k: int)<decides>: any := { k >= 0; if (k = 0) then { m } else { go[k - 1] } }; go[n] = 4; (m, n) } };
f[1]`,
  `f(p: any)<decides>: int := { exists a, b { p = (a, b); int[a]; int[b]; b >= 0; q := (a, b); go(k: int)<decides>: int := { k >= 0; if (k = 0) then { q[0] } else { q[1] + go[k - 1] } }; go[b] } };
f[(3, 2)]`,
  `f(t: int, x: int)<decides>: int := { up(x: int)<decides> := { x >= t; x }; go(x: up): int := if (x = t) then { 0 } else { 1 + go[x - 1] }; go[x] };
f[2, 5]`,
  `list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
nat(x: any)<decides> := { 0 <= int[x]; x };
f(xs: list[nat]): int := { nat(x: any)<decides> := { x < 0; x }; g(ys: list[nat]): int := if (ys = ()) then { 0 } else { 1 }; 5 };
f[(1, ())]`,
];
/** Types that depend on values, such as `vec[n]`. */
export const dependent: readonly string[] = [
  `upto(n: int) := ((x: int)<decides> => { 0 <= x; x <= n; x });
f(n: int, x: upto[n]): int := n - x;
f[4, 1]`,
  `upto(n: int) := ((x: int)<decides> => { 0 <= x; x <= n; x });
g(n: int)<decides>: upto[n] := { n > 0; n - 1 };
g[4]`,
  `upto(n: int) := ((x: int)<decides> => { 0 <= x; x <= n; x });
f(x: upto[3]): upto[4] := x + 1;
f[2]`,
  `vec(n: int) := ((xs: any)<decides> => { if (xs = ()) then { n = 0; xs } else { n > 0; exists h, r { xs = (h, r); int[h]; vec[n - 1][r]; xs } } });
zip(n: int, xs: vec[n], ys: vec[n]): vec[n] := if (xs = ()) then { () } else { exists a, b, r, s { xs = (a, r); ys = (b, s); (a + b, zip[n - 1, r, s]) } };
zip[2, (1, (2, ())), (3, (4, ()))]`,
  `from(low: int) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); low <= int[h]; from[h][r]; xs } } });
insert(low: int, x: int, xs: from[low])<decides>: from[low] := { low <= x; if (xs = ()) then { (x, ()) } else { exists h, r { xs = (h, r); if (x <= h) then { (x, xs) } else { (h, insert[h, x, r]) } } } };
insert[0, 2, (1, (3, ()))]`,
  `list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
upto(n: int) := ((x: int)<decides> => { 0 <= x; x <= n; x });
down(n: int)<decides>: list[upto[n]] := { n >= 0; if (n = 0) then { () } else { (n, down[n - 1]) } };
down[3]`,
  `vec(n: int) := ((xs: any)<decides> => { if (xs = ()) then { n = 0; xs } else { exists h, r { xs = (h, r); int[h]; vec[n - 1][r]; xs } } });
push(n: int, x: int, xs: vec[n]): vec[n] := (x, xs);
push[1, 5, (2, ())]`,
  `vec(n: int) := ((xs: any)<decides> => { if (xs = ()) then { n = 0; xs } else { n > 0; exists h, r { xs = (h, r); int[h]; vec[n - 1][r]; xs } } });
head(n: int, xs: vec[n + 1]): int := xs[0];
head[1, (5, (6, ()))]`,
  `vec(n: int) := ((xs: any)<decides> => { if (xs = ()) then { n = 0; xs } else { n > 0; exists h, r { xs = (h, r); int[h]; vec[n - 1][r]; xs } } });
head(n: int, xs: vec[n]): int := xs[0];
head[2, (5, (6, ()))]`,
  `vec(n: int) := ((xs: any)<decides> => { if (xs = ()) then { n = 0; xs } else { n > 0; exists h, r { xs = (h, r); int[h]; vec[n - 1][r]; xs } } });
rep(n: int, x: int)<decides>: vec[n] := { n >= 0; if (n = 0) then { () } else { (x, rep[n - 1, x]) } };
rep[3, 7]`,
  `vec(t: any, n: int) := ((xs: any)<decides> => { if (xs = ()) then { n = 0; xs } else { n > 0; exists h, r { xs = (h, r); t[h]; vec[t, n - 1][r]; xs } } });
sum(n: int, xs: vec[int, n]): int := if (xs = ()) then { 0 } else { exists h, r { xs = (h, r); h + sum[n - 1, r] } };
total(m: int, n: int, xs: vec[vec[int, n], m]): int := if (xs = ()) then { 0 } else { exists h, r { xs = (h, r); sum[n, h] + total[m - 1, n, r] } };
total[2, 2, ((1, (2, ())), ((3, (4, ())), ()))]`,
  `list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
upto(n: int) := ((x: int)<decides> => { 0 <= x; x <= n; x });
clamp(n: int, xs: list[int])<decides>: list[upto[n]] := { n >= 0; if (xs = ()) then { () } else { exists h, r { xs = (h, r); (if (h < 0) then { 0 } else { if (h > n) then { n } else { h } }, clamp[n, r]) } } };
clamp[3, (5, (0 - 1, (2, ())))]`,
  `list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
upto(n: int) := ((x: int)<decides> => { 0 <= x; x <= n; x });
f(n: any, x: upto[n]): any := x;
f[3, 2]`,
  `upto(n: int) := ((x: int)<decides> => { 0 <= x; x <= n; x });
all_upto(n: int, xs: any)<decides> := { tuple[xs]; for (x: xs) { upto[n][x] }; xs };
rose(n: int) := ((x: any)<decides> => { exists v, ks { x = (v, ks); int[v]; v <= n; tuple[ks]; for (k: ks) { rose[n][k] }; x } });
top(n: int, x: rose[n]): int := n - x[0];
g(n: int, xs: tuple)<decides>: tuple := { all_upto[n, xs]; for (x: xs) { n - x } };
(top[4, (3, ((1, ()), (2, ())))], g[3, (1, 2)])`,
  `upto(n: int) := ((x: int)<decides> => { 0 <= x; x <= n; x });
half(n: int)<decides>: upto[n] := { n >= 0; if (n <= 1) then { 0 } else { 1 + half[n - 2] } };
half[7]`,
  `list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
upto(n: int) := ((x: int)<decides> => { 0 <= x; x <= n; x });
f(n: any)<decides> := { list[upto[n]][()]; n };
f[()]`,
  `up(n: any) := ((x: any)<decides> => { if (x = ()) then { x } else { exists h, r { x = (h, r); int[h] <= n[0]; up[n][r]; x } } });
f(n: any, x: any)<decides> := up[n][x];
f[(3,), (1, ())]`,
  `up(n: any) := ((x: any)<decides> => { if (x = ()) then { x } else { exists h, r { x = (h, r); int[h] < n + 0; up[n][r]; x } } });
f(n: int, x: up[n]): int := if (x = ()) then { 0 } else { n - x[0] };
f[3, (1, ())]`,
  `up(n: any) := ((x: any)<decides> => { if (x = ()) then { x } else { exists h, r { x = (h, r); int[h] < n; up[n + 1][r]; x } } });
g(n: any, x: any)<decides> := { if (up[n][x]) then { x } else { n } };
g[(1, 2), ()]`,
  `up(n: any) := ((x: any)<decides> => { if (x = ()) then { x } else { exists h, r { x = (h, r); int[h] < n; up[n][r]; x } } });
f(x: any)<decides> := { n := if (x = ()) then { () } else { 3 }; up[n][x] };
f[()]`,
  `up(n: any) := ((x: any)<decides> => { if (x = ()) then { x } else { exists h, r { x = (h, r); int[h] < n; up[n][r]; x } } });
f(n: any, x: up[n])<decides> := x;
f[(), ()]`,
  `nat(n: int)<decides> := { n >= 0; n };
le(n: nat) := ((x: any)<decides> => { x <= n; x });
gt(n: int) := ((x: int)<decides> => if (le[n][x]) then { fail } else { x });
g(n: int, x: gt[n]): int := if (x > n) then { 1 } else { 0[0] };
0`,
  `upto(n: int) := ((x: any)<decides> => { int[x]; x <= n; x });
f2(n: any, x: upto[n]): int := x;
g2(n: any, x: int)<decides>: upto[n] := x;
0`,
  `nat(n: int)<decides> := { n >= 0; n };
upto(n: nat) := ((x: any)<decides> => { int[x]; x <= n; x });
f(n: int, x: upto[n]): int := x;
g(n: int, x: int)<decides>: upto[n] := { x <= n; x };
h(n: int): int := if (upto[n][n]) then { 1 } else { 1 = 2; 0 };
next(n: int) := n + 1;
upn(n: next) := ((x: any)<decides> => { int[x]; x <= n; x });
k(n: int, x: upn[n])<decides>: int := { x > n; x };
k2(n: int): upn[n] := n + 1;
k3(n: int, x: upn[n]): int := if (x <= n) then { 1 } else { 1 = 2; 0 };
0`,
  `chk(t: any)<decides> := { t[0]; t };
mk(t: chk) := ((x: any)<decides> => { t[x]; x });
pos(x: int)<decides> := { x > 0; x };
not_pos(x: int)<decides> := if (mk[pos][x]) then { fail } else { x };
f(x: not_pos): int := if (x <= 0) then { 1 } else { 0[0] };
f[5]`,
  `vec(t: any, n: int) := ((xs: any)<decides> => { if (xs = ()) then { n = 0; xs } else { n > 0; exists h, r { xs = (h, r); t[h]; vec[t, n - 1][r]; xs } } });
no(n: any) := ((xs: any)<decides> => if (vec[int, n][xs]) then { fail } else { xs });
f(n: any, xs: no[n]): int := if (n = ()) then { 0[0] } else { 1 };
f[(), ()]`,
  `two(n: int)<iterates> := (n | n + 1);
up(n: int) := ((x: int)<decides> => { x <= n; x });
f(n: int, x: up[n], y: up[x]): int := if (y <= n) then { 1 } else { 0[0] };
f[3, 2, 1]`,
  `nat(n: int)<decides> := { n >= 0; n };
lst(n: nat) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); lst[n - 1][r]; xs } } });
f(n: int, xs: lst[n]): int := 1;
g(n: int, xs: any): int := if (lst[n][xs]) then { 1 } else { 0 };
len(n: int, xs: lst[n]): int := if (xs = ()) then { 0 } else { 1 + len[n - 1, xs[1]] };
short(n: int, xs: lst[n]): int := if (xs = (:any, (:any, :any))) then { if (n >= 1) then { 1 } else { 1 = 2; 0 } } else { 2 };
k(n: int, xs: any)<decides>: lst[n] := { n >= 0; xs = (:any, ()); xs };
k2(n: int, xs: any)<decides>: lst[n] := { xs = (:any, ()); xs };
0`,
  `next(n: int) := n + 1;
lst(n: next) := ((xs: any)<decides> => { if (xs = ()) then { n; xs } else { exists h, r { xs = (h, r); h = n; lst[n][r]; xs } } });
f(n: int, xs: lst[n])<decides>: int := if (xs[0] = n + 1) then { 1 } else { 1 = 2; 0 };
f2(n: int, xs: lst[n])<decides>: int := if (xs[1][0] = n + 1) then { 1 = 2; 0 } else { 1 };
g(n: int): lst[n] := (n + 1, (n + 2, ()));
g2(n: int): lst[n] := (n + 1, (n + 1, ()));
0`,
];
/** Written after the checker could do this, to see how much works at the first try. */
export const dependentUnseen: readonly string[] = [
  `vec(t: any, n: int) := ((xs: any)<decides> => { if (xs = ()) then { n = 0; xs } else { n > 0; exists h, r { xs = (h, r); t[h]; vec[t, n - 1][r]; xs } } });
dot(n: int, xs: vec[int, n], ys: vec[int, n]): int := if (xs = ()) then { 0 } else { exists a, b, r, s { xs = (a, r); ys = (b, s); a * b + dot[n - 1, r, s] } };
dot[3, (1, (2, (3, ()))), (4, (5, (6, ())))]`,
  `vec(t: any, n: int) := ((xs: any)<decides> => { if (xs = ()) then { n = 0; xs } else { n > 0; exists h, r { xs = (h, r); t[h]; vec[t, n - 1][r]; xs } } });
app(m: int, n: int, xs: vec[int, m], ys: vec[int, n]): vec[int, m + n] := if (xs = ()) then { ys } else { exists h, r { xs = (h, r); (h, app[m - 1, n, r, ys]) } };
app[1, 2, (1, ()), (2, (3, ()))]`,
  `list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
entry(x: any)<decides> := { exists k, v { x = (k, v); int[k]; int[v]; x } };
get(k: int, d: list[entry], default: int): int := if (d = ()) then { default } else { exists e, r { d = (e, r); if (e[0] = k) then { e[1] } else { get[k, r, default] } } };
put(k: int, v: int, d: list[entry]): list[entry] := if (d = ()) then { ((k, v), ()) } else { exists e, r { d = (e, r); if (e[0] = k) then { ((k, v), r) } else { (e, put[k, v, r]) } } };
get[2, put[2, 7, put[1, 5, ()]], 0]`,
  `bst(lo: int, hi: int) := ((t: any)<decides> => { if (t = ()) then { t } else { exists l, v, r { t = (l, v, r); lo < int[v]; v < hi; bst[lo, v][l]; bst[v, hi][r]; t } } });
insert(lo: int, hi: int, x: int, t: bst[lo, hi])<decides>: bst[lo, hi] := { lo < x; x < hi; if (t = ()) then { ((), x, ()) } else { exists l, v, r { t = (l, v, r); if (x < v) then { (insert[lo, v, x, l], v, r) } else { if (x > v) then { (l, v, insert[v, hi, x, r]) } else { t } } } } };
insert[0, 10, 3, insert[0, 10, 5, ()]]`,
  `bst(lo: int, hi: int) := ((t: any)<decides> => { if (t = ()) then { t } else { exists l, v, r { t = (l, v, r); lo < int[v]; v < hi; bst[lo, v][l]; bst[v, hi][r]; t } } });
member(lo: int, hi: int, x: int, t: bst[lo, hi]): int := if (t = ()) then { 0 } else { exists l, v, r { t = (l, v, r); if (x = v) then { 1 } else { if (x < v) then { member[lo, v, x, l] } else { member[v, hi, x, r] } } } };
member[0, 10, 3, (((), 3, ()), 5, ())]`,
  `list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
digit(x: int)<decides> := { 0 <= x; x < 10; x };
inc(ds: list[digit]): list[digit] := if (ds = ()) then { (1, ()) } else { exists d, r { ds = (d, r); if (d = 9) then { (0, inc[r]) } else { (d + 1, r) } } };
val(ds: list[digit]): int := if (ds = ()) then { 0 } else { exists d, r { ds = (d, r); d + 10 * val[r] } };
val[inc[(9, (9, ()))]]`,
  `list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
append(xs: list[int], ys: list[int]): list[int] := if (xs = ()) then { ys } else { exists h, r { xs = (h, r); (h, append[r, ys]) } };
flatten(xs: list[list[int]]): list[int] := if (xs = ()) then { () } else { exists h, r { xs = (h, r); append[h, flatten[r]] } };
flatten[((1, (2, ())), ((3, ()), ()))]`,
  `list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
between(lo: int, hi: int) := ((x: int)<decides> => { lo <= x; x <= hi; x });
clamp(lo: int, hi: int, x: int)<decides>: between[lo, hi] := { lo <= hi; if (x < lo) then { lo } else { if (x > hi) then { hi } else { x } } };
every(lo: int, hi: int, xs: list[int])<decides>: list[between[lo, hi]] := { lo <= hi; if (xs = ()) then { () } else { exists h, r { xs = (h, r); (clamp[lo, hi, h], every[lo, hi, r]) } } };
every[0, 5, (9, (3, ()))]`,
  `vec(t: any, n: int) := ((xs: any)<decides> => { if (xs = ()) then { n = 0; xs } else { n > 0; exists h, r { xs = (h, r); t[h]; vec[t, n - 1][r]; xs } } });
push(n: int, x: int, s: vec[int, n]): vec[int, n + 1] := (x, s);
add(n: int, s: vec[int, n + 2])<decides>: vec[int, n + 1] := { n >= 0; exists a, b, r { s = (a, (b, r)); (a + b, r) } };
add[0, push[1, 3, push[0, 4, ()]]][0]`,
  `vec(t: any, n: int) := ((xs: any)<decides> => { if (xs = ()) then { n = 0; xs } else { n > 0; exists h, r { xs = (h, r); t[h]; vec[t, n - 1][r]; xs } } });
map(n: int, f: type{(:int) => :int}, xs: vec[int, n]): vec[int, n] := if (xs = ()) then { () } else { exists h, r { xs = (h, r); (f[h], map[n - 1, f, r]) } };
map[2, ((x: int) => x * x), (3, (4, ()))]`,
  `list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
pair(a: any, b: any) := ((p: any)<decides> => { exists x, y { p = (x, y); a[x]; b[y]; p } });
unzip(xs: list[pair[int, int]]): pair[list[int], list[int]] := if (xs = ()) then { ((), ()) } else { exists h, r { xs = (h, r); u := unzip[r]; ((h[0], u[0]), (h[1], u[1])) } };
unzip[((1, 2), ((3, 4), ()))]`,
  `vec(t: any, n: int) := ((xs: any)<decides> => { if (xs = ()) then { n = 0; xs } else { n > 0; exists h, r { xs = (h, r); t[h]; vec[t, n - 1][r]; xs } } });
take(k: int, n: int, xs: vec[int, n])<decides>: vec[int, k] := { 0 <= k; k <= n; if (k = 0) then { () } else { exists h, r { xs = (h, r); (h, take[k - 1, n - 1, r]) } } };
take[2, 3, (1, (2, (3, ())))]`,
];
/** Functions that are there to show a fact, or use one. */
export const lemmas: readonly string[] = [
  `list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
upto(n: int) := ((x: int)<decides> => { 0 <= x; x <= n; x });
more(n: int, xs: list[upto[n]]): list[upto[n + 1]] := if (xs = ()) then { () } else { exists h, r { xs = (h, r); (h, more[n, r]) } };
down(n: int)<decides>: list[upto[n]] := { n >= 0; if (n = 0) then { () } else { (n, more[n - 1, down[n - 1]]) } };
down[3]`,
  `bst(lo: int, hi: int) := ((t: any)<decides> => { if (t = ()) then { t } else { exists l, v, r { t = (l, v, r); lo < int[v]; v < hi; bst[lo, v][l]; bst[v, hi][r]; t } } });
up(lo: int, hi: int) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); lo < int[h]; h < hi; up[h, hi][r]; xs } } });
join(lo: int, mid: int, hi: int, xs: up[lo, mid], ys: up[mid, hi])<decides>: up[lo, hi] := { lo < mid; mid < hi; if (xs = ()) then { (mid, ys) } else { exists h, r { xs = (h, r); (h, join[h, mid, hi, r, ys]) } } };
flat(lo: int, hi: int, t: bst[lo, hi])<decides>: up[lo, hi] := { if (t = ()) then { () } else { exists l, v, r { t = (l, v, r); join[lo, v, hi, flat[lo, v, l], flat[v, hi, r]] } } };
flat[0, 10, (((), 3, ()), 5, ((), 7, ()))]`,
];
/**
 * Written by a reviewer, before they ran the checker on them. The programs 4, 7
 * and 10 are wrong: they get stuck for arguments that their types accept.
 */
export const byReviewer: readonly string[] = [
  `count(xs: tuple, i: int)<decides>: int := { i >= 0; if (xs[i]) then { count[xs, i + 1] } else { i } };
total(xs: tuple, i: int, acc: int)<decides>: int := { i >= 0; if (x := xs[i]) then { total[xs, i + 1, acc + int[x]] } else { acc } };
largest(xs: tuple, i: int, best: int)<decides>: int := { i >= 0; if (x := int[xs[i]]) then { largest[xs, i + 1, if (x > best) then { x } else { best }] } else { best } };
occurrences(xs: tuple, v: int): int := count[all { x := xs[j: int]; x = v }, 0];
(count[(4, 5, 6), 0], total[(4, 5, 6), 0, 0], largest[(4, 9, 6), 1, 4], occurrences[(1, 2, 1, 1), 1])`,
  `power(base: int, n: int)<decides>: int := { n >= 0; if (n = 0) then { 1 } else { base * power[base, n - 1] } };
gcd(a: int, b: int)<decides>: int := { a > 0; b > 0; if (a = b) then { a } else { if (a > b) then { gcd[a - b, b] } else { gcd[a, b - a] } } };
remainder(a: int, b: int)<decides>: int := { a >= 0; b > 0; if (a < b) then { a } else { remainder[a - b, b] } };
divides(d: int, n: int)<decides>: int := { remainder[n, d] = 0; d };
triangle(n: int)<decides>: int := { n >= 0; if (n = 0) then { 0 } else { n + triangle[n - 1] } };
(power[2, 10], gcd[12, 18], remainder[17, 5], triangle[4], if (divides[3, 12]) then { 1 } else { 0 })`,
  `reverse(xs: any)<decides>: any := { go(rest: any, acc: any)<decides>: any := if (rest = ()) then { acc } else { exists h, t { rest = (h, t); go[t, (h, acc)] } }; go[xs, ()] };
length(xs: any)<decides>: int := { go(rest: any, n: int)<decides>: int := if (rest = ()) then { n } else { exists h, t { rest = (h, t); go[t, n + 1] } }; go[xs, 0] };
last(xs: any)<decides>: any := { exists h, t { xs = (h, t); if (t = ()) then { h } else { last[t] } } };
palindrome(xs: any)<decides>: any := { reverse[xs] = xs; xs };
(reverse[(1, (2, (3, ())))], length[(1, (2, ()))], last[(1, (2, (3, ())))], if (palindrome[(1, (2, (1, ())))]) then { 1 } else { 0 })`,
  `row(m: tuple, i: int)<decides>: tuple := tuple[m[i]];
column(m: tuple, j: int)<decides>: tuple := for (r: m) { r[j] };
width(m: tuple)<decides>: int := { first := tuple[m[0]]; n := all { first[k: int]; k }; if (w := n[0]) then { size[n, 0] } else { 0 } };
size(xs: tuple, i: int)<decides>: int := { i >= 0; if (xs[i]) then { size[xs, i + 1] } else { i } };
transpose(m: tuple)<decides>: tuple := { first := tuple[m[0]]; for (j: int; first[j]) { column[m, j] } };
diagonal(m: tuple)<decides>: tuple := for (i: int; r := m[i]) { r[i] };
(row[((1, 2), (3, 4)), 1], column[((1, 2), (3, 4)), 0], width[((1, 2, 3), (4, 5, 6))], transpose[((1, 2, 3), (4, 5, 6))], diagonal[((1, 2), (3, 4))])`,
  `balanced(cs: tuple, i: int, open: int)<decides>: int := { i >= 0; open >= 0; if (c := cs[i]) then { if (c = 1) then { balanced[cs, i + 1, open + 1] } else { c = 2; open > 0; balanced[cs, i + 1, open - 1] } } else { open = 0; i } };
depth(cs: tuple, i: int, open: int, best: int)<decides>: int := { i >= 0; if (c := cs[i]) then { if (c = 1) then { depth[cs, i + 1, open + 1, if (open + 1 > best) then { open + 1 } else { best }] } else { depth[cs, i + 1, open - 1, best] } } else { best } };
ok(cs: tuple): int := if (balanced[cs, 0, 0]) then { 1 } else { 0 };
(ok[(1, 1, 2, 2, 1, 2)], ok[(1, 2, 2)], depth[(1, 1, 2, 2, 1, 2), 0, 0, 0])`,
  `bit(b: any)<decides> := { int[b]; b >= 0; b <= 1; b };
bits(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); bit[h]; bits[t]; xs } };
value(xs: bits): int := if (xs = ()) then { 0 } else { xs[0] + 2 * value[xs[1]] };
increment(xs: bits): bits := if (xs = ()) then { (1, ()) } else { if (xs[0] = 0) then { (1, xs[1]) } else { (0, increment[xs[1]]) } };
double(xs: bits): bits := (0, xs);
ones(xs: bits): int := if (xs = ()) then { 0 } else { xs[0] + ones[xs[1]] };
(value[increment[(1, (1, ()))]], value[double[(1, (0, (1, ())))]], ones[(1, (0, (1, ())))])`,
  `lookup(d: tuple, key: int)<decides>: any := one { e := d[i: int]; e[0] = key; e[1] };
has(d: tuple, key: int): int := if (lookup[d, key]) then { 1 } else { 0 };
without(d: tuple, key: int): tuple := for (e: d; not_key[e, key]) { e };
not_key(e: any, key: int)<decides>: any := { if (e[0] = key) then { 1 = 2 } else { 0 }; e };
put(d: tuple, key: int, v: any): tuple := ((key, v),) + without[d, key];
keys(d: tuple)<decides>: tuple := for (e: d) { e[0] };
(lookup[((1, 10), (2, 20)), 2], has[((1, 10),), 3], put[((1, 10), (2, 20)), 1, 99], keys[((1, 10), (2, 20))])`,
  `upto(n: int)<iterates>: int := { n >= 1; (upto[n - 1] | n) };
range(n: int): tuple := all { upto[n] };
squares(n: int): tuple := for (k := upto[n]) { k * k };
evens(xs: tuple): tuple := for (x: xs; twice[x]) { x };
twice(x: any)<decides>: any := { half(k: int, acc: int)<decides>: int := { k >= 0; if (k = 0) then { acc } else { k >= 2; half[k - 2, acc + 1] } }; half[int[x], 0]; x };
pairs(n: int): tuple := all { a := upto[n]; b := upto[n]; a < b; (a, b) };
(range[4], squares[3], evens[(1, 2, 3, 4, 6)], pairs[3])`,
  `tree(t: any)<decides> := if (int[t]) then { t } else { exists l, r { t = (l, r); tree[l]; tree[r]; t } };
leaves(t: tree): int := if (int[t]) then { 1 } else { leaves[t[0]] + leaves[t[1]] };
height(t: tree): int := if (int[t]) then { 0 } else { a := height[t[0]]; b := height[t[1]]; 1 + (if (a > b) then { a } else { b }) };
mirror(t: tree): tree := if (int[t]) then { t } else { (mirror[t[1]], mirror[t[0]]) };
fringe(t: tree): tuple := if (int[t]) then { (t,) } else { fringe[t[0]] + fringe[t[1]] };
sum(t: tree): int := if (int[t]) then { t } else { sum[t[0]] + sum[t[1]] };
(leaves[((1, 2), 3)], height[((1, 2), 3)], mirror[((1, 2), 3)], fringe[((1, 2), 3)], sum[((1, 2), 3)])`,
  `smallest(xs: tuple)<decides>: int := { first := int[xs[0]]; rest := for (i: int; x := xs[i]; i > 0) { x }; if (m := smallest[rest]) then { if (m < first) then { m } else { first } } else { first } };
remove(xs: tuple, v: int): tuple := { hit := all { xs[i: int] = v; i }; if (at := hit[0]) then { for (i: int; x := xs[i]; skip[i, at]) { x } } else { xs } };
skip(i: int, at: int)<decides>: int := { if (i = at) then { 1 = 2 } else { 0 }; i };
sort(xs: tuple)<decides>: tuple := if (m := smallest[xs]) then { (m,) + sort[remove[xs, m]] } else { xs = (); () };
sorted(xs: tuple)<decides>: tuple := { for (i: int; x := xs[i]; i > 0) { xs[i - 1] <= int[x] }; xs };
(smallest[(3, 1, 2)], remove[(3, 1, 2, 1), 1], sort[(3, 1, 2)], if (sorted[sort[(2, 1)]]) then { 1 } else { 0 })`,
];
