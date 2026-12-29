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
];
