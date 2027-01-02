import { isDeepStrictEqual } from "node:util";
import { appendFileSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { describe, expect, it } from "vite-plus/test";
import { Machine, parse } from "../../src/index.ts";
import { ScopeError } from "../../src/source.ts";
import { compare, machineRun, mistranslated, moduleFor, runUntested } from "./compare.ts";
import { approveAll, forgetAnswers, limitSearch, rememberIn } from "./core.ts";
import { functionsIn, withoutTests } from "./erase.ts";
import { explain } from "./explain.ts";
import { withGuards } from "./guarded.ts";
import { atMost, constant, integer, place } from "./claims.ts";
import type { Expression } from "../../src/index.ts";
import type { Claim } from "./core.ts";
import { memoryIn } from "./memory.ts";
import type { Memory } from "./memory.ts";
import { misreadings } from "./misread.ts";
import { isFine, notConfirmed, proveProgram } from "./prove.ts";
import { programForErasing } from "./randomErased.ts";
import { programWithVars } from "./randomVars.ts";
import { programWithWays } from "./randomWays.ts";
import { programWithAnswers } from "./randomAnswers.ts";
import { programWithLateNames } from "./randomLate.ts";
import { runAsJavaScript } from "./javascript.ts";
import { withoutVars } from "./vars.ts";
import { mentionsReferences, validateScope } from "../../src/ast.ts";
import { mainName, translate } from "./translate.ts";
import { randomFrom } from "./variants.ts";

const split = `for (i: int; z := xs[i]; i > 0) { z }`;
const append = `app(xs: any, ys: any)<iterates> :=
  ((xs = (); ys) | (exists h, t { xs = (h, t); (h, app[t, ys]) }));`;
const fold = `fold(f: type{(:int, :int) => :int}, z: int, xs: tuple, i: int)<decides>: int :=
  { i >= 0; if (x := int[xs[i]]) then { fold[f, f[z, x], xs, i + 1] } else { z } };`;

const flat = `nat(n: int)<decides> := { n >= 0; n };
  list(t: type) := ((xs: tuple)<decides> => for (x: xs) { t[x] });`;
/** Lists of numbers as pairs, and how often a number is in one. */
const ints = `ints(xs: any)<decides> :=
    if (xs = ()) then { xs } else { exists h, r { xs = (h, r); int[h]; ints[r]; xs } };
  often(k: int, xs: ints): int :=
    if (xs = ()) then { 0 } else { often(k, xs[1]) + (if (xs[0] = k) then { 1 } else { 0 }) };
  same(k: any, xs: any) :=
    ((ys: ints)<decides> => { int[k]; ints[xs]; often(k, ys) = often(k, xs); ys });`;
/** All items but the first, and what is nearly that. */
const rests = `rest(xs: tuple) := all { i: int; i > 0; xs[i] };
  looked(xs: tuple) := all { exists i { i > 0; xs[i] } };
  turned(xs: tuple) := all { exists i { 0 < i; xs[i] } };
  later(xs: tuple) := all { i: int; i > 1; xs[i] };
  whole(xs: tuple) := all { i: int; i >= 0; xs[i] };
  placed(xs: tuple) := all { i: int; i > 0; (xs[i], i) };
  places(xs: tuple) := all { i: int; i > 0; xs[i]; i };
  twice(xs: tuple) := all { i: int; i > 0; xs[i]; xs[i] };
  numbers(xs: tuple) := all { i: int; i > 0; int[xs[i]] };
  above(xs: tuple, n: int) := all { i: int; i > n; xs[i] };
  same(xs: tuple, y: any) := all { i: int; i > 0; y = xs[i]; y };`;
/** Lists whose items are tested, and their sums. */
const sums = `${flat}
  rest(xs: tuple) := all { i: int; i > 0; xs[i] };
  block(size: nat, used := (0 | 1)) := (size, used);
  total(bs: list(block)): nat := if (b := bs[0]) then { b[0] + total(rest(bs)) } else { 0 };
  as_large(bs: any) :=
    ((cs: list(block))<decides> => { list(block)[bs]; total(cs) = total(bs); cs });`;
/** Loops that are nearly all items but the first, and get stuck where they aren't. */
const noRests: Readonly<Record<string, string>> = {
  "an index from outside": "i: int; r := all { i > 0; xs[i] }; i = a; r[1]",
  "an item from outside": "z: int; r := all { i: int; i > 0; xs[i] = z }; z = a; r[1]",
  "a zero from outside": "z: int; r := all { i: int; i > z; xs[i] }; z = a; r[1]",
  "a condition on other values": "r := all { i: int; i > 0; a = b; xs[i] }; r[1]",
  "an item that is also the zero": "r := all { i: int; z: int; z = 0; i > z; xs[i] = z }; r[1]",
};
/** Powers and sums of numbers, and lists of these. */
const powers = `nat(n: int)<decides> := { n >= 0; n };
  numbers(xs: any)<decides> :=
    if (xs = ()) then { xs } else { exists h, r { xs = (h, r); int[h]; numbers[r]; xs } };
  power(b: int, n: nat): int := if (n = 0) then { 1 } else { b * power(b, n - 1) };
  upto(n: nat): nat := if (n = 0) then { 0 } else { n + upto(n - 1) };
  scale(k: int, xs: numbers): numbers :=
    if (xs = ()) then { () } else { (k * xs[0], scale(k, xs[1])) };
  total(xs: numbers): int := if (xs = ()) then { 0 } else { xs[0] + total(xs[1]) };
  product(xs: numbers): int := if (xs = ()) then { 1 } else { xs[0] * product(xs[1]) };
  join(xs: numbers, ys: numbers): numbers :=
    if (xs = ()) then { ys } else { (xs[0], join(xs[1], ys)) };`;
/** Programs of which every function is proved. */
const proved: Readonly<Record<string, string>> = {
  "a var that counts in a loop": `
    ints := type{xs: tuple where for (x: xs) { int[x] }};
    nat := type{n: int where n >= 0};
    count(xs: ints, k: int): nat := {
      var n := 0;
      for (x: xs) { if (x = k) then { set n = n + 1 } else { () } };
      n };
    count((1, 2, 1), 1)`,
  "vars that are set one after the other, and in branches": `
    nat := type{n: int where n >= 0};
    swap(a: int, b: int): type{r: tuple where r = (b, a)} := {
      var x := a; var y := b;
      t := x; set x = y; set y = t;
      (x, y) };
    clamp(n: int, low: int, high: int where low <= high): type{r: int where (low <= r; r <= high)} := {
      var r := n;
      if (r < low) then { set r = low } else { () };
      if (r > high) then { set r = high } else { () };
      r };
    (swap(1, 2), clamp(7, 1, 5))`,
  "a loop that sets a var and gives a value each time": `
    nat := type{n: int where n >= 0};
    ints := type{xs: tuple where for (x: xs) { int[x] }};
    sums(xs: ints): ints := { var t := 0; for (x: xs) { set t = t + x; t } };
    index_of(xs: ints, k: int)<decides>: nat := {
      var at := 0;
      for (x: xs; x = k) { set at = at + 1 };
      at > 0; at };
    sums((1, 2, 3))`,
  "a var that is set in a loop in a loop": `
    grid(w: int, h: int where (w >= 0; h >= 0)): tuple := {
      var cells := ();
      for (y := upto[h]) { for (x := upto[w]) { set cells = cells + ((x, y),) } };
      cells };
    upto(n: int where n >= 0)<iterates>: int := { n > 0; (n - 1 | upto[n - 1]) };
    grid(2, 3)`,
  "the program's own vars": `
    double(n: int): int := n * 2;
    var total := 0; var seen := ();
    for (x := (1 | 2 | 3)) { set total = total + double(x); set seen = seen + (x,) };
    if (total > 5) then { set total = 0 } else { set seen = () };
    (total, seen)`,
  "a recursive function that gives a number and a list": `
    nat := type{n: int where n >= 0};
    walk(n: nat, t: int) := if (n = 0) then { ((), t) } else {
      exists v, u { (v, u) = walk(n - 1, t + n); ((t,) + v, u) } };
    use(n: nat): int := { exists v, t { (v, t) = walk(n, 0); t + 1 } }; 0`,
  "what counts, compares and joins characters": `
    size(s: string): type{n: int where n >= 0} := count(s, 0);
    count(s: string, i: int where i >= 0): type{n: int where n >= i} :=
      if (s[i]) then { count(s, i + 1) } else { i };
    greet(name: string): string := "hello " + name;
    first(s: string)<decides>: char := s[0];
    is_vowel(c: char)<decides>: char := { c = ('a' | 'e' | 'i' | 'o' | 'u'); c };
    same(c: char, d: char): int := if (c = d) then { 1 } else { 0 };
    size("abc")`,
  "whether brackets match": `
    chars(s: any)<decides> := if (s = ()) then { s } else { exists h, r { s = (h, r); char[h]; chars[r]; s } };
    nat := type{n: int where n >= 0};
    depth_after(s: chars, d: nat)<decides>: nat :=
      if (s = ()) then { d }
      else { if (s[0] = '(') then { depth_after[s[1], d + 1] }
      else { if (s[0] = ')') then { d > 0; depth_after[s[1], d - 1] }
      else { depth_after[s[1], d] } } };
    balanced(s: chars): int := if (depth_after[s, 0] = 0) then { 1 } else { 0 };
    balanced(('(', (')', ())))`,
  "a search for a character in a table that is written out": `
    nat := type{n: int where n >= 0};
    digit := type{d: int where (0 <= d; d <= 9)};
    digits := ('0', '1', '2', '3', '4', '5', '6', '7', '8', '9');
    value(c: char)<decides>: digit := { exists d { digits[d] = c; d } };
    show_digit(d: digit): char := digits[d];
    chars(s: any)<decides> := if (s = ()) then { s } else { exists h, r { s = (h, r); char[h]; chars[r]; s } };
    read_digits(s: chars, so_far: nat)<decides>: nat := if (s = ()) then { so_far } else { read_digits[s[1], 10 * so_far + value[s[0]]] };
    read_digits[('4', ('2', ())), 0]`,
  "a list of texts with names": `
    command := type{c: string where c = ("get" | "set" | "quit")};
    reply(c: command): string := if (c = "get") then { "value" } else { if (c = "set") then { "ok" } else { "bye" } };
    key := type{k: string where k[0]};
    entries := type{es: tuple where for (e: es) { exists k, v { e = (k, v); key[k]; string[v] } }};
    find(es: entries, k: key)<decides>: string := one { exists i { es[i][0] = k; es[i][1] } };
    get(es: entries, k: key): string := if (v := find[es, k]) then { v } else { "none" };
    shout(s: string): string := s + "!";
    upper(c: char): char := case_of(c);
    case_of(c: char): char := if (c = 'a') then { 'A' } else { if (c = 'b') then { 'B' } else { c } };
    upper_all(s: string): string := for (c: s) { upper(c) };
    get((("a", "x"), ("b", "y")), "b")`,
  "a list whose type takes its items apart": `
    text := type{s: tuple where for (c: s) { int[c] }};
    pairs := type{es: tuple where for (e: es) { exists k, v { e = (k, v); text[k]; text[v] } }};
    second(es: pairs, i: int)<decides>: text := es[i][1];
    found(c: int)<decides>: int := { (5, 6, 7)[i:int] = c; i };
    second[(((1,), (2,)),), 0]`,
  "what sorting keeps, for every number, beside the function": `
    ints(xs: any)<decides> :=
      if (xs = ()) then { xs } else { exists h, r { xs = (h, r); int[h]; ints[r]; xs } };
    often(k: int, xs: ints): int :=
      if (xs = ()) then { 0 } else { (if (xs[0] = k) then { 1 } else { 0 }) + often(k, xs[1]) };
    put(x: int, xs: ints): ints := if (xs = ()) then { (x, ()) } else {
      if (x <= xs[0]) then { (x, xs) } else { (xs[0], put(x, xs[1])) } };
    sort(xs: ints): ints := if (xs = ()) then { () } else { put(xs[0], sort(xs[1])) };
    put_keeps(k: int, x: int, xs: ints): type{u: int where often(k, put(x, xs)) = often(k, (x, xs))} :=
      if (xs = ()) then { 0 } else { put_keeps(k, x, xs[1]) };
    sort_keeps(k: int, xs: ints): type{u: int where often(k, sort(xs)) = often(k, xs)} :=
      if (xs = ()) then { 0 } else { sort_keeps(k, xs[1]); put_keeps(k, xs[0], sort(xs[1])) }; 0`,
  "that a power of a sum is a product": `${powers}
    sums(b: int, n: nat, m: nat): type{u: int where power(b, n + m) = power(b, n) * power(b, m)} :=
      if (n = 0) then { 0 } else { sums(b, n - 1, m) }; 0`,
  "the sum of the first numbers": `${powers}
    is(n: nat): type{u: int where 2 * upto(n) = n * (n + 1)} := if (n = 0) then { 0 } else { is(n - 1) }; 0`,
  "that a factor can be taken out of a sum": `${powers}
    out(k: int, xs: numbers): type{u: int where total(scale(k, xs)) = k * total(xs)} :=
      if (xs = ()) then { 0 } else { out(k, xs[1]) }; 0`,
  "the product of a join": `${powers}
    of(xs: numbers, ys: numbers): type{u: int where product(join(xs, ys)) = product(xs) * product(ys)} :=
      if (xs = ()) then { 0 } else { of(xs[1], ys) }; 0`,
  "types that rely on what the parameters before them accept": `${powers}
    between(n: nat, m: type{u: nat where u > upto(n)}, k: type{u: nat where (u > n; u < m)}):
      type{u: nat where (u >= n; u < m)} := k;
    says(n: nat) := ((u: int)<decides> => { u = upto(n); u });
    it(n: nat): says(n) := upto(n); 0`,
  "all items but the first, and what is nearly that": `${rests} rest((1, 2, 3))`,
  "that a sum stays the same, whatever part of a list is changed": `${sums}
    same(bs: list(block)): as_large(bs) := bs;
    again(bs: list(block)): as_large(bs) := if (b := bs[0]) then { (b,) + rest(bs) } else { bs };
    split(bs: list(block))<decides>: as_large(bs) :=
      { b := bs[0]; b[0] >= 2; ((2, 1), (b[0] - 2, 0)) + rest(bs) };
    all { split[((3, 0), (5, 1))] }`,
  "that a list is equal to its copy": `
    ints(xs: tuple)<decides> := for (x: xs) { int[x] };
    tail(xs: tuple): tuple := all { i: int; i > 0; xs[i] };
    copy(s: ints): ints := if (e := s[0]) then { (e,) + copy(tail(s)) } else { () };
    same(s: any) := ((u: int)<decides> => { ints[s]; copy(s) = s; u });
    copies(s: ints): same(s) := if (s[0]) then { copies(tail(s)) } else { 0 };
    0`,
  "that what a cache holds is what is computed": `
    nat(n: int)<decides> := { n >= 0; n };
    slow(k: nat): nat := if (k = 0) then { 1 } else { slow(k - 1) + slow(k - 1) };
    entry(k: nat, v: nat)<decides>: any := { v = slow(k); (k, v) };
    list(t: type) := ((xs: tuple)<decides> => for (x: xs) { t[x] });
    right(k: any) := ((v: nat)<decides> => { nat[k]; v = slow(k); v });
    rest(xs: tuple) := all { i: int; i > 0; xs[i] };
    get(k: nat, cache: list(entry)): right(k) :=
      if (e := cache[0]) then { if (e[0] = k) then { e[1] } else { get(k, rest(cache)) } } else { slow(k) };
    get(3, ((2, 4), (3, 8)))`,
  "a loop with a count that goes down, whatever happens to the number": `
    nat(n: int)<decides> := { n >= 0; n };
    steps(n: nat, left: nat): nat := if (left = 0) then { n } else { steps(if (n > 100) then { n - 10 } else { n * 3 + 1 }, left - 1) };
    steps(7, 20)`,
  "that the parts add up": `${flat}
    rest(xs: tuple) := all { i: int; i > 0; xs[i] };
    min(a: int, b: int): int := if (a < b) then { a } else { b };
    sum(xs: list(nat)): nat := if (x := xs[0]) then { x + sum(rest(xs)) } else { 0 };
    adds_up_to(n: any) := ((parts: list(nat))<decides> => { nat[n]; sum(parts) = n; parts });
    split(n: nat, widths: list(nat)): adds_up_to(n) := if (w := widths[0])
      then { here := min(n, w); (here,) + split(n - here, rest(widths)) } else { (n,) };
    split(9, (3, 4))`,
  "a function that joins two items until there is one less": `${sums}
    join(bs: list(block))<decides>: list(block) := { a := bs[0]; b := bs[1];
      if (a[1] = 0; b[1] = 0) then { ((a[0] + b[0], 0),) + rest(rest(bs)) }
      else { (a,) + join[rest(bs)] } };
    tidy(bs: list(block)): list(block) := if (joined := join[bs]) then { tidy(joined) } else { bs };
    tidy(((4, 1), (5, 0), (6, 0)))`,
  "what a type says of a function that calls itself": `${ints}
    insert(k: int, x: int, xs: ints): same(k, (x, xs)) :=
      if (xs = ()) then { (x, ()) } else {
        if (x <= xs[0]) then { (x, xs) } else { (xs[0], insert(k, x, xs[1])) } };
    insert(3, 3, (1, (3, (5, ()))))`,
  "that a list keeps its sum when it is reversed": `
    ints(xs: any)<decides> :=
      if (xs = ()) then { xs } else { exists h, r { xs = (h, r); int[h]; ints[r]; xs } };
    sum(xs: ints): int := if (xs = ()) then { 0 } else { xs[0] + sum(xs[1]) };
    summing(a: any, b: any) :=
      ((ys: ints)<decides> => { ints[a]; ints[b]; sum(ys) = sum(a) + sum(b); ys });
    reverse(xs: ints, done: ints): summing(xs, done) :=
      if (xs = ()) then { done } else { reverse(xs[1], (xs[0], done)) };
    reverse((1, (2, (3, ()))), ())`,
  "that a list with one more item is longer, though only the type calls the function": `${ints}
    length(xs: ints): int := if (xs = ()) then { 0 } else { 1 + length(xs[1]) };
    longer(xs: any) := ((ys: ints)<decides> => { ints[xs]; length(ys) = length(xs) + 1; ys });
    put(x: int, xs: ints): longer(xs) := (x, xs);
    put(1, (2, ()))`,
  "a search that ends because its places run out, as a type says": `
    nat(n: int)<decides> := { n >= 0; n };
    nats(xs: tuple)<decides> := for (x: xs) { nat[x] };
    bit(b := (0 | 1)) := b;
    flags(xs: any)<decides> :=
      if (xs = ()) then { xs } else { exists h, r { xs = (h, r); bit[h]; flags[r]; xs } };
    left(xs: flags): nat := if (xs = ()) then { 0 } else { left(xs[1]) + (1 - xs[0]) };
    fewer(xs: any) := ((ys: flags)<decides> => { flags[xs]; left(ys) < left(xs); ys });
    left_in(xs: any) := ((n: nat)<decides> => { flags[xs]; n = left(xs); n });
    mark(xs: flags, k: nat)<decides>: fewer(xs) := if (xs = ()) then { fail } else {
      if (k = 0) then { xs[0] = 0; (1, xs[1]) } else { (xs[0], mark[xs[1], k - 1]) } };
    next(k: nat): nats := if (k = 0) then { (1, 2) } else { (0, 1) };
    visit(todo: nats, seen: flags, n: left_in(seen)): flags :=
      if (k := todo[0]) then {
        rest := all { i: int; i > 0; todo[i] };
        if (now := mark[seen, k]) then { visit(rest + next(k), now, left(now)) }
        else { visit(rest, seen, n) }
      } else { seen };
    none := (0, (0, (0, ())));
    visit((0,), none, left(none))`,
  "a list that is worked off, and may get longer while there is a budget": `${flat}
    drain(todo: list[nat], n: nat): nat := if (k := todo[0]) then {
      rest := all { i: int; i > 0; todo[i] };
      if (k < n) then { drain(rest + (1, 2, 3), n - 1) } else { 1 + drain(rest, n) }
    } else { 0 };
    drain((1, 2, 3), 4)`,
  "that what a search by a key finds has that key": `${flat}
    below(m: any) := ((n: nat)<decides> => { nat[m]; n < m; n });
    task(id: nat, length: nat, needs: list[below(id)]) := (id, length, needs);
    plan := ((1, 3, ()), (2, 5, (1,)), (3, 2, (1,)), (4, 1, (2, 3)));
    find(id: nat)<decides>: task := one { t: plan; t[0] = id; t };
    sum(xs: list[nat], i: nat): nat := if (x := xs[i]) then { x + sum(xs, i + 1) } else { 0 };
    before(id: nat)<decides>: nat := { t := find[id]; sum(for (n: t[2]) { before[n] + find[n][1] }, 0) };
    before[4]`,
  "a search in a table by the numbers in its rows": `
    mark(m: int)<decides> := { (m = 1) | (m = 2); m };
    cell(c: int)<decides> := { 0 <= c; c <= 2; c };
    board(b: any)<decides> := exists c0, c1, c2, c3 { b = (c0, c1, c2, c3); for (c: b) { cell[c] } };
    lines := ((0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2));
    wins(b: board, m: mark)<decides> := one { line: lines; b[line[0]] = m; b[line[1]] = m; m };
    wins[(1, 0, 1, 2), 1]`,
  "a search in a table of rows that have a tuple in them": `${flat}
    task(name: nat, length: nat, needs: list[nat]) := (name, length, needs);
    plan := ((1, 3, ()), (2, 5, (1,)), (3, 2, (1,)), (4, 1, (2, 3)));
    find(name: nat)<decides>: task := one { t: plan; t[0] = name; t };
    row(i: nat)<decides>: task := plan[i];
    (find[2], row[0])`,
  "what a function that is given another one makes a row of": `${flat}
    entry(key: nat, value: int) := (key, value);
    put(es: list[entry], load: type{(:nat) => :int}, key: nat): list[entry] :=
      es + ((key, load(key)),);
    put((), ((n: nat) => n * n), 5)`,
  "an item of a short tuple, whichever it is": `
    cell(c: int)<decides> := { 0 <= c; c <= 2; c };
    board(b: any)<decides> := exists x, y, z { b = (x, y, z); cell[x]; cell[y]; cell[z]; b };
    at(b: board, i: int)<decides>: cell := b[i];
    put(b: board, i: int, c: cell)<decides>: board := {
      b[i] = 0; for (exists j, d { d = b[j] }) { if (j = i) then { c } else { d } } };
    (at[(1, 2, 0), 1], put[(1, 2, 0), 2, 1])`,
  "a loop over a short tuple, by what each item is known to be": `
    cell(c: int)<decides> := { 0 <= c; c <= 2; c };
    board(b: any)<decides> := exists x, y, z { b = (x, y, z); cell[x]; cell[y]; cell[z]; b };
    full(b: board)<decides>: board := { for (x: b) { x > 0 }; b };
    full[(1, 2, 1)]`,
  "a type that names an outer value first": `
    k := 5;
    t(x: any)<decides> := { k = x; x };
    f(y: t): int := if (y = 5) then { 1 } else { 0[0] };
    u(x: any)<decides> := exists b { x = (k, b); int[b]; x };
    g(y: u): int := if (y[0] = 5) then { y[1] } else { 0[0] };
    f(5) + g((5, 1))`,
  "a call that needs more than the callee's declaration says": `
    int2(p: any)<decides> := exists a, b { p = (a, b); int[a]; int[b]; p };
    closer(p: int2)<decides>: int2 := { for (x: p) { x } = p; p[1] = 0; (p[0] - 1, 0) };
    walk(p: int2): int := if (p[0] <= 0) then { p[0] } else { walk(closer[(p[0], 0)]) };
    walk((3, 1))`,
  "the same in functions that call each other": `
    nat(x: int)<decides> := { x >= 0; x };
    down(n: nat): nat := if (n = 0) then { 0 } else { down[n - 1] };
    step(n: nat, k: int): nat := if (k = 0) then { down[n] } else { n + 1 };
    even(n: nat): nat := if (n = 0) then { 1 } else { odd[step[n, 1] - 2] };
    odd(n: nat): nat := if (n = 0) then { 0 } else { even[step[n, 1] - 2] };
    even(7)`,
  "types that are made with round brackets": `
    up(low: int) := ((n: int)<decides> => { low <= n; n });
    vec(t: any, n: int) := ((xs: any)<decides> => { if (xs = ()) then { n = 0; xs } else {
      n > 0; exists h, r { xs = (h, r); t[h]; vec(t, n - 1)[r]; xs } } });
    f(a: int, b: up(a)): up(a) := b + 1;
    zip(n: int, xs: vec(int, n), ys: vec(int, n)): vec(int, n) :=
      if (xs = ()) then { () } else { (xs[0] + ys[0], zip(n - 1, xs[1], ys[1])) };
    square(x: int, y: int): up(0) := (x - y) * (x - y);
    f(1, 2)`,
  "a distance that gets smaller, also in a tuple": `
    to(a: int, b: int): int :=
      if (a = b) then { a } else { if (a < b) then { to(a + 1, b) } else { to(a - 1, b) } };
    pair(p: any)<decides> := exists a, b { p = (a, b); int[a]; int[b]; p };
    gap(p: pair): int := if (p[0] < p[1]) then { gap((p[0] + 1, p[1])) } else { p[0] - p[1] };
    walk(p: pair, goal: int): pair := if (p[0] = goal) then { p } else {
      if (p[0] < goal) then { walk((p[0] + 1, p[1] + 1), goal) }
      else { walk((p[0] - 1, p[1] + 1), goal) } };
    (to(5, 0), gap((1, 4)), walk((3, 0), 1))`,
  "a type with a choice between numbers, for a tuple of pairs": `
    bit(b := (0 | 1)) := b;
    pair(p: any)<decides> := exists a, b { p = (a, b); bit[a]; bit[b]; p };
    pairs(xs: tuple)<decides> := for (x: xs) { pair[x] };
    flip(xs: pairs): pairs := for (x: xs) { (1 - x[1], x[0]) };
    flip(((0, 1), (1, 1)))`,
  "the first answer of a search, in its declared range": `
    small(n: int)<decides> := { 0 <= n; n <= 3; n };
    pt(p: any)<decides> := exists a, b { p = (a, b); small[a]; small[b]; p };
    two(i: int, n: int)<iterates>: small := (i >= 0; i <= 3; i) | (n > 0; two[i + 1, n - 1]);
    move(s: pt, n: int)<iterates>: pt := s | (n > 0; move[(s[1], s[0]), n - 1]);
    a(n: int)<decides>: small := one { two[0, n] };
    b(n: int)<decides>: pt := one { pt[move[(0, 1), n]] };
    (a[2], b[1])`,
  "numbers that go up and down to one in the program": `
    up(i: int): int := if (i > 9) then { i } else { up(i + 2) };
    down(i: int): int := if (i < -3) then { i } else { down(i - 1) };
    (up(0), down(2))`,
  "an item of a table of pairs": `
    small(n: int)<decides> := { 0 <= n; n <= 3; n };
    pt(p: any)<decides> := exists a, b { p = (a, b); small[a]; small[b]; p };
    turn(a: small, b: small, i: int)<decides>: pt := ((a, b), (b, a))[i];
    turn[1, 2, 1]`,
  "a type of a type of a type, and a function that says it gives one": `
    bit(b := (0 | 1)) := b;
    row(cells: tuple)<decides> := for (c: cells) { bit[c] };
    rule(r: row)<decides> := { r[3]; r };
    code(a: bit, b: bit): int := 2 * a + b;
    step(how: rule, r: row): row := for (c: r) { how[code(c, c)] };
    twice(how: rule, r: row): row := step(how, step(how, r));
    twice((0, 1, 1, 0), (1, 0, 1))`,
  "lists of a type that is written as a choice": `${flat}
    seat(s := (0 | 1)) := s;
    row(xs: list(seat)) := xs;
    free(seats: row): list(nat) := for (exists i, s { s = seats[i]; s = 0 }) { i };
    first(hall: list(row))<decides>: nat := one { exists r { free[hall[r]][0]; r } };
    first[((1, 1), (1, 0))]`,
  "a search over a type that is written as a choice": `
    colour(c := (1 | 2 | 3)) := c;
    differ(done: tuple, c: colour)<decides>: colour := { for (exists i { done[i] = c }) { i } = (); c };
    next(done: tuple)<decides>: colour := one { c: colour; differ[done, c]; c };
    next[(1, 3)]`,
  "lists of lists, made by calls": `${flat}
    more(m: list(list(nat))): list(list(nat)) := for (r: m) { for (x: r) { x + 1 } };
    get(m: list(list(nat)), i: int, j: int): nat := if (r := m[i]; x := r[j]) then { x } else { 0 };
    get(more(((1, 2), (3,))), 0, 1)`,
  "a test of each item by a function where a number gets smaller": `
    even(n: int)<decides>: int := if (n < 2) then { n = 0 } else { even[n - 2]; n };
    allEven(xs: tuple)<decides> := for (x: xs) { even[x] }; 0`,
  "a choice of indices and of values together": `
    nat(n: int)<decides> := { n >= 0; n };
    index(i := (0 | 1 | 2 | 3)) := i;
    row(a: nat, b: nat, c: nat, d: nat) := (a, b, c, d);
    corner(i: index): index := if (i < 2) then { 0 } else { 2 };
    at(cells: row, r: index, c: index): nat := cells[corner(r)] + cells[corner(c) + 1]; 0`,
  "a record that has a list of records": `
    list(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
    positive(n: int)<decides> := { n > 0; n };
    item(id: int, grams: positive) := (id, grams);
    recipe(serves: positive, items: list(item)) := (serves, items);
    serves(r: recipe): positive := r[0];
    serves(4, ((1, 250), (2, 500)))`,
  "a list of lists, and a list of records, as a result": `
    list(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
    two(x: int): list(list(int)) := ((x, x), (x, 1));
    pair(a: int, b: int) := (a, b);
    twice(xs: list(int)): list(pair) := for (x: xs) { (x, x) };
    (two(4), twice(4, 5))`,
  "each item compared with a part of another one": `
    list(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
    pair(a: int, b: int) := (a, b);
    heaviest(xs: list(pair))<decides>: pair := one { i: xs; for (j: xs) { j[1] <= i[1] }; i };
    heaviest[(1, 2), (3, 4)]`,
  "a type with many alternatives, many times": `
    die(d := (1 | 2 | 3 | 4 | 5 | 6)) := d;
    hand(a: die, b: die, c: die, d: die, e: die) := (a, b, c, d, e);
    hand(1, 2, 3, 4, 5)`,
  "a type that rejects some pairs of alternatives": `
    peg(p := (0 | 1 | 2)) := p;
    move(from: peg, to: peg)<decides> := { if (from = to) then { fail } else { (from, to) } };
    first(m: move): peg := m[0];
    first(1, 2)`,
  "a function that calls itself only to see whether that works": `
    rest(xs: tuple) := all { i: int; i > 0; xs[i] };
    all_(ds: tuple)<decides> := if (ds[0]) then { all_[rest(ds)]; ds } else { ds };
    all_[(1, 2)]`,
  "an upper bound on items of a tuple in a tuple": `
    low(n: int)<decides> := { n <= 4; n };
    lows(xs: tuple)<decides> := for (x: xs) { low[x] };
    rows(m: tuple)<decides> := for (r: m) { lows[r] };
    first(m: rows)<decides>: lows := m[0];
    pair(a: low, b: low) := (a, b);
    change(old: pair, d: low): pair := for (exists i, x { x = old[i] }) { if (i = 0) then { d } else { x } };
    (first[((3, 4), (1,))], change((1, 2), 3))`,
  "a tree with a type of two parameters": `
    nat(n: int)<decides> := { n >= 0; n };
    person(salary: nat, reports: tuple)<decides>: any := { for (r: reports) { person[r] }; (salary, reports) };
    sum(xs: tuple, i: nat): nat := if (x := nat[xs[i]]) then { x + sum(xs, i + 1) } else { 0 };
    wages(p: person): nat := p[0] + sum(for (r: p[1]) { wages(r) }, 0);
    wages((5, ((3, ()), (4, ()))))`,
  "a type that tests a list and then calls a recursive function": `${flat}
    total(b: list(nat), i: nat): nat := if (x := b[i]) then { x + total(b, i + 1) } else { 0 };
    light(b: list(nat))<decides> := { total(b, 0) <= 10; b };
    more(b: light, n: int): int := if (light[(n, 1)]) then { total((n, 1), 0) } else { total(b, 0) };
    if (light[(1, 2)]) then { more((1, 2), 3) } else { 0 }`,
  "types and conditions that call a function with a declared range": `
    double(x: int): int := x + x;
    same(a: int, b: int where double[a] = b): int := b;
    from(n: int) := ((x: int)<decides> => { double[n] <= x; x });
    big(x: from(2)): int := if (x >= 4) then { 1 } else { 0[0] };
    (same[1, 2], big[4])`,
  "a loop over items of a type that builds its value again": `
    array(t: type) := ((xs: tuple)<decides> => for (x: xs) { t[x] });
    list(xs: any)<decides> :=
      if (xs = ()) then { () } else { exists c, r { xs = (c, r); (int[c], list[r]) } };
    size(xs: list): int := if (xs = ()) then { 0 } else { 1 + size(xs[1]) };
    sizes(xs: array(list)) := for (x: xs) { size(x) };
    sizes((1, ()), ())`,
  "what a function without calls gives, by its body": `
    min(a: int, b: int): int := if (a < b) then { a } else { b };
    above(low: int) := ((n: int)<decides> => { low < n; n });
    f(low: int, a: above[low], b: above[low]): above[low] := min(a, b);
    f[0, 1, 2]`,
  "a declared range where a parameter has alternatives": `
    mark(m: int)<decides> := { (m = 1) | (m = 2); m };
    other(m: mark): mark := if (m = 1) then { 2 } else { 1 };
    marks(m: mark, xs: tuple): tuple := for (x: xs) { other[m] };
    (other[1], marks[2, (0, 0)])`,
  "a type with a condition on a part that it takes out": `
    list(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, r { xs = (h, r); int[h]; list[r]; xs } };
    queue(q: any)<decides> := { exists f, b { q = (f, b); list[f]; list[b];
      if (f = ()) then { b = () } else { 0 }; q } };
    onto(xs: list, ys: list): list := if (xs = ()) then { ys } else { onto[xs[1], (xs[0], ys)] };
    balance(f: list, b: list): queue := if (f = ()) then { (onto[b, ()], ()) } else { (f, b) };
    add(q: queue, x: int): queue := balance[q[0], (x, q[1])];
    add[add[((), ()), 1], 2]`,
  "types that use an item of an argument": `
    heap(lo: int) := ((h: any)<decides> => if (h = ()) then { h } else {
      exists v, l, r { h = (v, l, r); int[v]; v >= lo; heap[v][l]; heap[v][r]; h } });
    f(lo: int, h: heap[lo])<decides>: heap[h[0]] := h[1];
    g(top: int, h: heap[0] where h[0] = top): heap[top] := h[2];
    (f[0, (1, (), ())], g[1, (1, (), ())])`,
  "a condition that calls a function": `
    nat(x: int)<decides> := { x >= 0; x };
    length(xs: tuple, i: nat): nat := if (xs[i]) then { length[xs, i + 1] } else { i };
    f(xs: tuple, hi: nat where (0 < hi; hi <= length[xs, 0])): nat := hi - 1;
    g(xs: tuple): nat := if (length[xs, 0] > 0) then { f[xs, length[xs, 0]] } else { 0 };
    (f[(1, 2), 2], g[(1, 2, 3)])`,
  "a loop over items of a type that is not taken apart": `
    item(r: any)<decides> := exists a, b { r = (a, b); int[a]; int[b]; r };
    items(s: tuple)<decides> := for (x: s) { item[x] };
    f(xs: items): tuple := for (r: xs; r[1] > 0) { r[0] }; f[((1, 2), (3, 0))]`,
  "loops that leave out what is not equal": `
    f(xs: tuple, k: any)<decides>: tuple := for (x: xs; x = k) { x };
    g(xs: tuple, k: any)<decides>: tuple := for (x: xs; w := k; x = w) { w };
    h(xs: tuple, k: int)<decides>: tuple := for (x: xs) { tuple[x]; for (z: x; z = k) { z } };
    r(xs: tuple): tuple := for (x: xs; y := x) { y };
    (f[(1, 2), 1], g[(1, 2), 1], h[((1, 2),), 1], r[(1, 2)])`,
  "a natural number that gets smaller": `nat(x: int)<decides> := { x >= 0; x };
    fib(n: nat): nat := if (n < 2) then { n } else { fib[n - 1] + fib[n - 2] }; fib[7]`,
  "two arguments, one after the other": `ack(m: int, n: int)<decides>: int := {
      m >= 0; n >= 0;
      if (m = 0) then { n + 1 }
      else { if (n = 0) then { ack[m - 1, 1] } else { ack[m - 1, ack[m, n - 1]] } } };
    ack[2, 2]`,
  "what another function returns": `mod(a: int, b: int)<decides>: int :=
      { a >= 0; b > 0; if (a < b) then { a } else { mod[a - b, b] } };
    gcd(a: int, b: int)<decides>: int :=
      { a >= 0; b >= 0; if (b = 0) then { a } else { gcd[b, mod[a, b]] } };
    gcd[12, 18]`,
  "a tuple inside a tuple":
    "tree(t: any)<decides> := if (int[t]) then { t } else { for (x: t) { tree[x] } }; tree[(1, (2, 3))]",
  "a loop that leaves something out": `rev(xs: tuple): tuple :=
      if (x := xs[0]) then { rest := ${split}; rev[rest] + (x,) } else { () };
    rev[(1, 2, 3)]`,
  "either of two arguments": `ints(a: tuple)<decides> := for (x: a) { int[x] };
    tail(xs: ints): ints := ${split};
    merge(xs: ints, ys: ints): ints :=
      if (x := xs[0]) then {
        if (y := ys[0]) then {
          if (x <= y) then { (x,) + merge[tail[xs], ys] } else { (y,) + merge[xs, tail[ys]] }
        } else { xs }
      } else { ys };
    merge[(1, 4), (2, 3)]`,
  "a function given to a recursive function": `${fold} fold[((a: int, b: int) => a + b), 0, (1, 2), 0]`,
  "one that mentions a local value": `${fold}
    scale(k: int, xs: tuple)<decides>: int := fold[((a: int, b: int) => a + k * b), 0, xs, 0];
    scale[2, (1, 2, 3)]`,
  "a function run from its result": `${append} all { exists a, b { (1, (2, ())) = app[a, b]; (a, b) } }`,
};
/** Programs with types of their own, which may call themselves. */
const typed: Readonly<Record<string, string>> = {
  "a list": `list(xs: any)<decides> :=
      if (xs = ()) then { xs } else { exists h, t { xs = (h, t); int[h]; list[t]; xs } };
    sum(xs: list): int := if (xs = ()) then { 0 } else { exists h, t { xs = (h, t); h + sum[t] } };
    twice(xs: list): list := if (xs = ()) then { xs } else { exists h, t { xs = (h, t); (2 * h, twice[t]) } };
    sum[twice[(1, (2, ()))]]`,
  "a sorted list": `sorted(low: int, xs: any)<decides> :=
      if (xs = ()) then { xs } else { exists h, t { xs = (h, t); low <= int[h]; sorted[h, t]; xs } };
    drop(low: int, xs: any)<decides>: ((r: any)<decides> => { sorted[low, r]; r }) := {
      sorted[low, xs]; exists h, t { xs = (h, t); if (t = ()) then { () } else { (h, drop[h, t]) } } };
    drop[0, (1, (2, ()))]`,
  "a node with a list of children": `rose(t: any)<decides> :=
      { exists v, kids { t = (v, kids); int[v]; tuple[kids]; for (k: kids) { rose[k] }; t } };
    bump(t: rose): rose :=
      { exists v, kids { t = (v, kids); (v + 1, for (k: kids) { bump[k] }) } };
    bump[(1, ((2, ()), (3, ())))]`,
  "types that need each other": `zeros(xs: any)<decides> :=
      if (xs = ()) then { xs } else { exists t { xs = (0, t); ones[t]; xs } };
    ones(xs: any)<decides> :=
      if (xs = ()) then { xs } else { exists t { xs = (1, t); zeros[t]; xs } };
    tail(xs: zeros): ones := if (xs = ()) then { xs } else { exists t { xs = (0, t); t } };
    tail[(0, (1, ()))]`,
};
const list = `list(t: any) := ((xs: any)<decides> =>
    { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
  nat(x: any)<decides> := { 0 <= int[x]; x };`;
/** Programs with functions that are made while another one runs. */
const made: Readonly<Record<string, string>> = {
  "a type that another function makes": `${list}
    append(xs: list[nat], ys: list[nat]): list[nat] :=
      if (xs = ()) then { ys } else { exists h, r { xs = (h, r); (h, append[r, ys]) } };
    append[(1, ()), (2, ())]`,
  "a type made from a type that is made": `${list}
    heads(xs: list[list[nat]]): list[nat] := if (xs = ()) then { xs } else {
      exists h, r { xs = (h, r); if (h = ()) then { heads[r] } else { (h[0], heads[r]) } } };
    heads[((1, ()), ((), ((2, (3, ())), ())))]`,
  "a local function that calls itself": `reverse(xs: tuple): tuple := {
      go(i: int, acc: tuple)<decides>: tuple :=
        { i >= 0; if (x := xs[i]) then { go[i + 1, (x,) + acc] } else { acc } };
      if (r := go[0, ()]) then { r } else { () } };
    reverse[(1, 2, 3)]`,
  "local functions that call each other": `even(n: int)<decides>: int := {
      n >= 0;
      e(k: int)<decides>: int := { k >= 0; if (k = 0) then { 1 } else { o[k - 1] } };
      o(k: int)<decides>: int := { k >= 0; if (k = 0) then { 0 } else { e[k - 1] } };
      e[n] };
    even[4]`,
  "a local function that uses parts of a tuple": `f(p: any)<decides>: int := { exists a, b {
      p = (a, b); int[a]; int[b]; b >= 0; q := (a, b);
      go(k: int)<decides>: int := { k >= 0; if (k = 0) then { q[0] } else { q[1] + go[k - 1] } };
      go[b] } };
    f[(3, 2)]`,
};
const vector = `vec(t: any, n: int) := ((xs: any)<decides> =>
    { if (xs = ()) then { n = 0; xs } else { n > 0; exists h, r { xs = (h, r); t[h]; vec[t, n - 1][r]; xs } } });`;
/** Programs with types that depend on values. */
const dependent: Readonly<Record<string, string>> = {
  "vectors of the same length": `${vector}
    zip(n: int, xs: vec[int, n], ys: vec[int, n]): vec[int, n] := if (xs = ()) then { () } else {
      exists a, b, r, s { xs = (a, r); ys = (b, s); (a + b, zip[n - 1, r, s]) } };
    zip[2, (1, (2, ())), (3, (4, ()))]`,
  "a matrix": `${vector}
    sum(n: int, xs: vec[int, n]): int :=
      if (xs = ()) then { 0 } else { exists h, r { xs = (h, r); h + sum[n - 1, r] } };
    total(m: int, n: int, xs: vec[vec[int, n], m]): int :=
      if (xs = ()) then { 0 } else { exists h, r { xs = (h, r); sum[n, h] + total[m - 1, n, r] } };
    total[2, 2, ((1, (2, ())), ((3, (4, ())), ()))]`,
  "a bound that has a type of its own": `nat(n: int)<decides> := { n >= 0; n };
    upto(n: nat) := ((x: any)<decides> => { int[x]; x <= n; x });
    f(n: int, x: upto[n]): int := x;
    g(n: any, x: upto[n]): upto[n] := x;
    f[3, 2] + g[2, 1]`,
  "a vector as long as two others": `${vector}
    join(m: int, n: int, xs: vec[int, m], ys: vec[int, n]): vec[int, m + n] :=
      if (xs = ()) then { ys } else { exists h, r { xs = (h, r); (h, join[m - 1, n, r, ys]) } };
    join[1, 2, (1, ()), (2, (3, ()))]`,
  "lengths that two bounds make equal": `${vector}
    same(m: int, n: int, xs: vec[int, m])<decides>: vec[int, n] := { m <= n; n <= m; xs };
    same[1, 1, (5, ())]`,
  "a larger bound for every item of a tuple": `
    within(n: int) := ((x: any)<decides> => { tuple[x]; for (k: x) { int[k] <= n; k }; x });
    wider(n: int, m: int, x: within[n])<decides>: within[m + 1] := { n <= m; x };
    wider[1, 2, (0, 1)]`,
  "the items of a search tree in order": `
bst(lo: int, hi: int) := ((t: any)<decides> => { if (t = ()) then { t } else { exists l, v, r { t = (l, v, r); lo < int[v]; v < hi; bst[lo, v][l]; bst[v, hi][r]; t } } });
up(lo: int, hi: int) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); lo < int[h]; h < hi; up[h, hi][r]; xs } } });
join(lo: int, mid: int, hi: int, xs: up[lo, mid], ys: up[mid, hi])<decides>: up[lo, hi] := { lo < mid; mid < hi; if (xs = ()) then { (mid, ys) } else { exists h, r { xs = (h, r); (h, join[h, mid, hi, r, ys]) } } };
flat(lo: int, hi: int, t: bst[lo, hi])<decides>: up[lo, hi] := { if (t = ()) then { () } else { exists l, v, r { t = (l, v, r); join[lo, v, hi, flat[lo, v, l], flat[v, hi, r]] } } };
flat[0, 10, (((), 3, ()), 5, ((), 7, ()))]`,
  "a fact that another function shows": `
list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
upto(n: int) := ((x: int)<decides> => { 0 <= x; x <= n; x });
more(n: int, xs: list[upto[n]]): list[upto[n + 1]] := if (xs = ()) then { () } else { exists h, r { xs = (h, r); (h, more[n, r]) } };
down(n: int)<decides>: list[upto[n]] := { n >= 0; if (n = 0) then { () } else { (n, more[n - 1, down[n - 1]]) } };
down[3]`,
  "a bound for the result": `upto(n: int) := ((x: int)<decides> => { 0 <= x; x <= n; x });
    half(n: int)<decides>: upto[n] :=
      { n >= 0; if (n <= 1) then { 0 } else { 1 + half[n - 2] } };
    half[7]`,
};
/** Functions named f that a type does not make right. */
const untrue: Readonly<Record<string, string>> = {
  "loses the first item of a list": `${sums} f(bs: list(block)): as_large(bs) := rest(bs); 0`,
  "changes the item that it puts in front": `${sums}
    f(bs: list(block)): as_large(bs) :=
      if (b := bs[0]) then { ((b[0] + 1, b[1]),) + rest(bs) } else { bs }; 0`,
  "builds what the type does not accept": `list(xs: any)<decides> :=
      if (xs = ()) then { xs } else { exists h, t { xs = (h, t); int[h]; list[t]; xs } };
    f(xs: list): list := (xs, xs); 0`,
  "breaks the order that a type asks for": `sorted(low: int, xs: any)<decides> :=
      if (xs = ()) then { xs } else { exists h, t { xs = (h, t); low <= int[h]; sorted[h, t]; xs } };
    f(xs: any)<decides>: ((r: any)<decides> => { sorted[0, r]; r }) :=
      { sorted[0, xs]; exists h, t { xs = (h, t); (h + 1, t) } }; 0`,
  "relies on a type that changes its argument": `next(x: int): int := x + 1;
    f(x: next)<succeeds> := { x = 0; x }; 0`,
  "relies on a type that never ends": `loop(x: any)<decides> := { loop[x]; x };
    f(x: loop): int := 1 + x; 0`,
  "changes only some children": `rose(t: any)<decides> :=
      { exists v, kids { t = (v, kids); int[v]; tuple[kids]; for (k: kids) { rose[k] }; t } };
    f(t: rose): rose :=
      { exists v, kids { t = (v, kids); (v, for (k: kids) { k[0] }) } }; 0`,
};
/**
 * What is read from a type has to be all that it accepts. Each of these goes
 * wrong if one step of that is left out, so that something is said to be
 * rejected that the Machine accepts.
 */
const accepting: Readonly<Record<string, string>> = {
  "two reasons to reject a number": `
    not_three(x: any)<decides> := if (x = 3; x >= 0) then { fail } else { x };
    f(x: not_three)<decides> := x; f[2]`,
  "tuples of another length": `
    not_empty(x: any)<decides> := if (x = ()) then { fail } else { x };
    f(x: not_empty)<decides> := x; f[(1,)]`,
  "either of two numbers": `
    small(x: any)<decides> := { if ((x = 1; 0) | (x = 2; 0)) then { 0 } else { 1 = 2 }; x };
    f(x: small)<decides> := x; f[2]`,
  "a maker that is given a number and a function": `
    equals(p: any) := ((x: any)<decides> => { x = p[1]; x });
    f(a: int, x: equals[(a, 0)]): int := x; f[1, 0]`,
  "items of two kinds": `
    natural(x: any)<decides> := { tuple[x]; for (k: x) { if (int[k] > 0) then { k } else { k = 0; k } }; x };
    f(x: natural)<decides> := x; f[(5, 0, 2)]`,
};
/** What newcomers wrote, or what random programs needed, made as small as possible. */
const ordinaryNeeds: Readonly<Record<string, string>> = {
  "a rule for everyone below a person": `
    nat(n: int)<decides> := { n >= 0; n };
    positive(n: int)<decides> := { n > 0; n };
    list(t: type) := ((xs: tuple)<decides> => for (x: xs) { t[x] });
    person(salary: positive, reports: tuple)<decides>: any :=
      { for (r: reports) { person[r] }; (salary, reports) };
    fair(p: person)<decides>: person := { for (r: p[1]) { r[0] <= p[0]; fair[r] }; p };
    0`,
  "numbers in a range, counted one by one": `
    nat(n: int)<decides> := { n >= 0; n };
    grey(n: int)<decides> := { n >= 0; n <= 255; n };
    array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
    count(row: array(int), lo: grey, hi: grey, i: nat): nat :=
      if (g := row[i]) then { (if (lo <= g; g <= hi) then { 1 } else { 0 }) + count(row, lo, hi, i + 1) } else { 0 };
    count((1, 5, 9), 2, 6, 0)`,
  "rounds with a distance inside them": `
    nat(n: int)<decides> := { n >= 0; n };
    ends(d: nat, i: nat, stop: nat where i <= stop)<iterates>: ((r: int)<decides> => { r >= i; r <= stop; r }) :=
      if (d = 0) then { i < stop; i + 1 }
      else { { j := ends[d - 1, i, stop]; j > i; ends[d, j, stop] } | i };
    ends[2, 0, 3]`,
  "a filter with a value of its own, for the rows of an image": `
    grey(n: int)<decides> := { n >= 0; n <= 255; n };
    filter := type{(:grey) => :grey};
    array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
    image(rows: array(array(grey))) := rows;
    brighten(by: int): filter := ((g: grey) => if (g + by > 255) then { 255 } else { if (g + by < 0) then { 0 } else { g + by } });
    apply(f: filter, img: image): image := for (row: img) { for (g: row) { f(g) } };
    apply(brighten(20), ((1, 2), (3, 4)))`,
  "two loops over a table": `
    grey(n: int)<decides> := { n >= 0; n <= 255; n };
    array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
    inc(g: grey): grey := if (g < 255) then { g + 1 } else { g };
    rows := ((1, 2), (3, 4));
    for (row: rows) { for (g: row) { inc(g) } }`,
  "a search in a table of rows": `
    table := ((1, 2), (3, 4));
    f(s: int)<iterates>: int := { t: table; t[0] = s; t[1] };
    0`,
  "an item of a table that a test chose": `
    nat(n: int)<decides> := { n >= 0; n };
    k(a0: nat)<decides>: nat := one { x2: ((10, 1, 0), (0, 1, 0), (2, 1, 3)); x2[2] >= x2[1]; x2[0] };
    0`,
  "a named value from an item as an index": `
    nat(n: int)<decides> := { 0 <= n; n };
    colour(c: int)<decides> := { (c = 0) | (c = 1); c };
    item(p0: colour, p1: nat, p2: int) := (p0, p1, p2);
    items(xs: tuple)<decides> := for (x: xs) { item[x] };
    g(a0: items) := if (x0 := a0[0]) then { (1, 0)[x0[0]] } else { 0 };
    0`,
  "two lists of rows with named values": `
    colour(c: int)<decides> := { (c = 0) | (c = 1); c };
    item(r: any)<decides> := exists p0, p1, p2 { r = (p0, p1, p2); int[p0]; colour[p1]; int[p2]; r };
    items(xs: tuple)<decides> := for (x: xs) { item[x] };
    g(a0: items, a1: items): items := a0;
    0`,
  "a loop with an index into a part": `
    nat(n: int)<decides> := { 0 <= n; n };
    colour(c: int)<decides> := { (c = 1) | (c = 2) | (c = 3); c };
    nats(xs: tuple)<decides> := for (x: xs) { nat[x] };
    shop(p0: colour, p1: nats) := (p0, p1);
    h(a0: shop, i: nat): nat := if (x := a0[1][i]) then { h(a0, i + 1) } else { 0 };
    0`,
  "products of three numbers": `
    nat(n: int)<decides> := { 0 <= n; n };
    f(a: nat, b: nat, c: nat): nat := a * (b * c);
    f2(a: nat): nat := a * (a * a);
    g(a: nat): nat := (a * a) * (if (a >= 2) then { a - 2 } else { 0 });
    h(a: nat): nat := (if (a = 1) then { a } else { a }) * (a * a);
    0`,
  "a bound for a sum over a list of three": `
    colour(c := (1 | 2 | 3)) := c;
    same(a: int, b: int): int := if (a = b) then { 1 } else { 0 };
    sum3(a: int, b: int, c: int): int := a + b + c;
    score(n: int)<decides> := { 0 <= n; n <= 3; n };
    count(x: int, a: int, b: int, c: int): score := sum3(same(x, a), same(x, b), same(x, c));
    count2(x: int, a: int, b: int, c: int): score := sum3(for (y: (a, b, c)) { same(x, y) });
    0`,
  "a game of two players and two heaps": `
    nat(n: int)<decides> := { n >= 0; n };
    heaps(a: nat, b: nat) := (a, b);
    upTo(lo: int, hi: int)<iterates>: int := { lo <= hi; lo | upTo[lo + 1, hi] };
    moves(h: heaps)<iterates>: heaps := exists a, b {
      (a, b) = h;
      { n := upTo[1, a]; (a - n, b) } |
      { n := upTo[1, b]; (a, b - n) }
    };
    winning(h: heaps)<decides>: heaps := one { next := moves[h]; lost[next]; next };
    lost(h: heaps)<decides>: heaps := if (winning[h]) then { fail } else { h };
    0`,
  "two functions that call each other with two numbers": `
    nat(n: int)<decides> := { n >= 0; n };
    moves(a: nat, b: nat)<iterates> := { a > 0; (a - 1, b) } | { b > 0; (a, b - 1) };
    win(a: nat, b: nat)<decides>: tuple := one { exists c, d { (c, d) = moves[a, b]; lost[c, d]; (c, d) } };
    lost(a: nat, b: nat)<decides>: tuple := if (win[a, b]) then { fail } else { (a, b) };
    all { win[2, 1] }`,
  "three parameters of named values": `
    bit(b := (0 | 1)) := b;
    and(a: bit, b: bit): bit := a * b;
    f(a: bit, b: bit, c: bit) := and(and(a, b), c);
    f(1, 0, 1)`,
  "a length that is counted by hand": `
    nat(n: int)<decides> := { n >= 0; n };
    full(xs: tuple)<decides> := { xs[0]; xs };
    size(xs: tuple, i: nat): nat := if (xs[i]) then { 1 + size(xs, i + 1) } else { 0 };
    f(xs: full) := xs[size(xs, 1)];
    f((4, 5))`,
  "the first answer of two calls": `
    nat(n: int)<decides> := { n >= 0; n };
    less(r: any, n: int)<decides> := exists a, b { r = (a, b); nat[a]; nat[b]; a + b < n; r };
    moves(a: nat, b: nat)<iterates>: type{ r: any where less[r, a + b] } := { a > 0; (a - 1, b) } | { b > 0; (a, b - 1) };
    f(a: nat, b: nat)<decides>: type{ r: any where less[r, a + b] } := one { moves[a, b] | moves[a, b] };
    f(1, 1)`,
  "a loop over all answers of a call": `
    item(a: int, b: int)<decides> := { a < b; (a, b) };
    list(ts: tuple)<decides> := { ts[0]; for (t: ts) { item[t] } };
    gen(n: int)<iterates>: list := ((n, n + 1),) | ((n, n + 2), (n, n + 3));
    end(j: list): int := j[0][1];
    best(n: int): tuple := { o := all { gen[n] }; for (k: o) { end(k) } };
    best(1)`,
  "a list of rows with a declared range": `
    item(k: int, n: int): tuple := (k, n);
    items(ts: tuple)<decides> := for (t: ts) { item[t] };
    cost(t: item): int := t[1];
    sum(ts: items, i: int): int := if (t := ts[i]) then { cost(t) } else { 0 };
    sum(((1, 5),), 0)`,
  "all values with a test, of eight": `
    // A family as relations. People are numbers from 1 to 8.
    person(p := (1 | 2 | 3 | 4 | 5 | 6 | 7 | 8)) := p;
    // one result per known parent; the pairs are (parent, child)
    parentOf(c: person)<iterates>: person := exists p {
      (p, c) = ((1, 3) | (2, 3) | (1, 5) | (2, 5) | (3, 6) | (4, 6) | (5, 7) | (6, 8));
      p
    };
    childrenOf(p: person) := all { c: person; parentOf[c] = p; c };
    0`,
};
const untrueMade: Readonly<Record<string, string>> = {
  "takes a type that depends on any value": `
    upto(n: any) := ((x: any)<decides> => { if (x = ()) then { x } else {
      exists h, r { x = (h, r); int[h] <= n; upto[n][r]; x } } });
    f(n: any, x: upto[n])<decides> := x; 0`,
  "gives a vector of another length": `${vector}
    f(n: int, x: int, xs: vec[int, n]): vec[int, n] := (x, xs); 0`,
  "takes the first item of a vector that may be empty": `${vector}
    f(n: int, xs: vec[int, n]): int := xs[0]; 0`,
  "forgets that a type is no type for some values": `
    nat(n: int)<decides> := { n >= 0; n };
    le(n: nat) := ((x: any)<decides> => { x <= n; x });
    gt(n: int) := ((x: int)<decides> => if (le[n][x]) then { fail } else { x });
    f(n: int, x: gt[n]): int := if (x > n) then { 1 } else { 0[0] }; 0`,
  "forgets that a type is no type for some functions": `
    first(t: any)<decides> := { t[0]; t };
    both(t: first) := ((x: any)<decides> => { t[x]; x });
    pos(x: int)<decides> := { x > 0; x };
    neg(x: int)<decides> := if (both[pos][x]) then { fail } else { x };
    f(x: neg): int := if (x <= 0) then { 1 } else { 0[0] }; 0`,
  "compares with a bound that may be a tuple": `
    upto(n: any) := ((x: any)<decides> => { if (x = ()) then { x } else {
      exists h, r { x = (h, r); int[h] <= n; upto[n][r]; x } } });
    f(n: any, x: any)<decides> := upto[n][x]; 0`,
  "breaks a type that another function makes": `${list}
    f(xs: list[nat]): list[nat] :=
      if (xs = ()) then { xs } else { exists h, r { xs = (h, r); (h - 1, f[r]) } }; 0`,
  "gives another type to a function of the first": `${list}
    g(xs: list[nat]): int := 1;
    f(xs: list[int]): int := g[xs]; 0`,
  "has a local function that does not end":
    "f(n: int): int := { go(k: int): int := if (k = 0) then { 0 } else { go[k - 1] }; go[n] }; 0",
  "loops over a function that seems to give back its argument": `
    t(v: any)<decides> := if (v = ()) then { v } else {
      exists h, r { v = (h, r); t[r]; if (v := 7) then { v } else { v } } };
    f(xs: tuple)<decides> := { exists a, b {
      xs[0] = (a, b); r := for (k: xs) { t[k] }; r[0][0] } }; 0`,
  "uses a type that makes ever more types": `bad(t: any) := ((x: any)<decides> => { bad[bad[t]][x]; x });
    f(x: bad[int]): int := 1; 0`,
  "counts one more than what is left of a tuple": `
    nat(n: int)<decides> := { n >= 0; n };
    size(xs: tuple, i: nat): nat := if (xs[i]) then { 1 + size(xs, i + 1) } else { 0 };
    g(xs: tuple): any := { xs[0]; xs[size(xs, 1)] }; 0`,
  "takes a row of a table for a number": `
    table := ((1, 2), (3, 4));
    f(s: int)<iterates>: int := { t: table; t[0] = s; t }; 0`,
  "takes the item after the last of a row": `
    item(k: int, n: int): tuple := (k, n);
    items(ts: tuple)<decides> := for (t: ts) { item[t] };
    f(ts: items, i: int): int := if (t := ts[i]) then { t[2] } else { 0 }; 0`,
  "expects more of all answers than each one gives": `
    gen(n: int)<iterates>: tuple := (n,) | ();
    best(n: int): tuple := { o := all { gen[n] }; for (k: o) { k[0] } }; 0`,
};
/** Programs with a function that goes wrong, and the call that shows it. */
const wrong: Readonly<Record<string, readonly [string, string]>> = {
  "takes a character for a number": ["f(c: char): int := c; f('a')", "f['a'] gets stuck"],
  "adds to a character": ["f(c: char): int := c + 1; f('a')", "f['a'] gets stuck"],
  "takes a character for a tuple": ["f(c: char): tuple := c; f('a')", "f['a'] gets stuck"],
  "puts a number in a text": ['f(s: string): string := s + (1,); f("a")', "f[()] gets stuck"],
  "finds a character twice in a table": [
    "t := ('a', 'b', 'a'); f(c: char)<decides>: int := exists i { t[i] = c; i }; 0",
    "f['a'] gives 2 answers",
  ],
  "has a type that gets stuck": ["f(h: any where h[0] = 1): int := 1; 0", "f[0] gets stuck"],
  "takes the first item found for the only one": [
    `nat(x: int)<decides> := { x >= 0; x };
     item(r: any)<decides> := exists key, count { r = (key, count); nat[key]; nat[count]; r };
     stock(xs: tuple)<decides> := for (x: xs) { item[x] };
     f(s: stock, key: nat, wanted: nat)<decides>: stock := {
       (if (exists r { r = one { x: s; x[0] = key; x } }) then { r[1] } else { 0 }) >= wanted;
       for (r: s) { if (r[0] = key) then { (key, r[1] - wanted) } else { r } } }; 0`,
    "f[((1, 1), (1, 0)), 1, 1] gets stuck",
  ],
  "forgets the last month": [
    `nat(x: int)<decides> := { x >= 0; x };
     month(d: any)<decides> := exists y, m { d = (y, m); nat[y]; int[m]; m >= 1; m <= 12; d };
     f(d: month): month := (d[0], d[1] + 1); 0`,
    "f[(0, 12)] gets stuck",
  ],
  "leaves items out of a loop": [
    `f(xs: tuple, y: int): int := if (ys := for (x: xs; x = y) { x }) then { if (ys = xs) then { 1 } else { 0[0] } } else { 2 }; 0`,
    "f[(1,), 0] gets stuck",
  ],
  "leaves a range only at its limits": [
    `temp(n: int)<decides> := { n >= -50; n <= 60; n };
     band(low: temp, high: temp where low < high) := (low, high);
     step(b: band, t: temp): temp := if (t < b[0]) then { t + 3 } else { t }; 0`,
    "step[(59, 60), 58] gets stuck",
  ],
  "takes a list of rows whose fields are swapped": [
    `nat(n: int)<decides> := { n >= 0; n };
     team(t: int)<decides> := { t >= 1; t <= 4; t };
     match(home: team, away: team, scored: nat, conceded: nat) := (home, away, scored, conceded);
     list(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
     f(ms: list(match)): list(nat) := for (m: ms) { m[2] - m[3] }; 0`,
    "f[((1, 1, 0, 1),)] gets stuck",
  ],
  "gets stuck": ["f(x: int): int := exists y { x + y = 3; 1 }; f[1]", "f[0] gets stuck"],
  "gives two answers": ["f(x: int): int := (x | 2); f[1]", "f[0] gives 2 answers"],
  "may give no answer": ["f(x: int): int := { x > 0; x }; f[1]", "f[0] gives no answer"],
};

/** Steps that programs of others take, each of which was missing once. */
const everyday: Readonly<Record<string, string>> = {
  "a name of a type in a pair from a list": `array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
line := type{(:string, :int)};
f(c: array[line]): tuple := for ((n: string, _) = c[i: int]) { n };
g(c: array[line]): tuple := for (x: c; n := x[0]; string[n]) { n };
h(c: array[line])<decides>: tuple := { (n: string, _) = c[0]; n };
0`,
  "a name of a type before its value": `g(c: string): string := c;
h(c: tuple)<decides>: tuple := { n := (x: string); x = c; n };
k(c: tuple)<decides>: tuple := { (n: string, m: string) = c; n };
h["ab"]`,
  "loops over a list that is written out": `g(n: int): type{t: tuple where (t[2] = n + 3)} := for (x: (1, 2, 3)) { x + n };
h(n: int): type{t: tuple where (t[0] = 2)} := for (x: (1, 2, 3); x > 1) { x };
k(n: int): int := { var v := 0; for (x: (1, 2, 3)) { set v = v + x }; v };
(g(1), h(1), k(1))`,
  "a search through a list that is written out": `low := "abc"; up := "ABC"; f(c: char): char := if (low[i: int] = c) then { up[i] } else { c }; f('a')`,
  "a name of a type in a condition": `ps := (("a", "b"), ("c", "d")); f(k: string): string := if ((name: string, k) = ps[i: int]) then { name } else { k }; f("b")`,
  "constants in loops with vars": `side(d: int)<decides> := { 0 <= d <= 3; d };
t := (1, 2, 3, 4);
a(d: side, xs: string): int := { var s := 0; for (x: xs) { set s = s + t[d] }; s };
b(t: side, xs: string): int := { var s := 0; for (x: xs) { set s = s + t }; s };
c(d: side, xs: string): int := { t := d + 1; var s := 0; for (x: xs) { set s = s + t }; s };
u := 7;
e(d: side, xs: string): int := { var s := 0; for (x: xs; u := 3) { set s = s + u }; s + u };
(a(1, "ab"), b(1, "ab"), c(1, "ab"), e(1, "ab"))`,
  "vars that stay in a range": `nat(n: int)<decides> := { n >= 0; n };
side(d: int)<decides> := { 0 <= d <= 3; d };
turns(s: side, xs: string): int := { var d := s; for (x: xs) { set d = if (d = 3) then { 0 } else { d + 1 } }; d };
drop(s: nat, xs: string): int := { var d := s; for (x: xs) { set d = d - 1 }; d };
both(s: nat, xs: string, t: side): int := { var d := s; var e := t; for (x: xs) { set d = d - 1; set e = if (e = 0) then { 3 } else { e - 1 } }; (5, 6, 7, 8)[e] + d };
0`,
  "a pair made from a var in a loop": `f(k: int): tuple := { var n := k; for (c: (5, 2, 1)) { (q: int, r: int) = (n, c); set n = q - r; r } }; f(1)`,
  "a call with a var, and a pair, in a loop": `g(n: int): tuple := (n, n);
f(k: int): int := { var n := k; for (c: (5, 2, 1)) { (q: int, r: int) = g(n); set n = q - r }; n }; f(1)`,
  "loops whose conditions read a var": `pick(xs: tuple, most: int): tuple := { var left := most; for (x: xs; int[x]; x <= left) { set left = left - x; x } };
size(t: tuple): int := { var n := 0; for (:t) { set n = n + 1 }; n };
widest(ts: tuple): int := { var w := 0; for (t: ts; tuple[t]; n := size(t); n > w) { set w = n }; w };
untilNo(s: string): string := { var go := 1; for (c: s; go = 1) { if (c = '.') then { set go = 0 } else { () }; c } };
(pick((3, 9, 4, 2, 1), 10), widest(((1, 2), (), (3, 4, 5), (6,))), untilNo("ab.cd"))`,
  "a call in a condition after a test": `size(t: tuple): int := 3;
g(ts: tuple): tuple := for (t: ts; tuple[t]; n := size(t)) { n };
h(ts: tuple): tuple := for (ts[i: int] = (t: tuple); n := size(t)) { n };
k(ts: tuple): tuple := for (t: ts; u := tuple[t]; n := size(u)) { n };
0`,
  "choices that may find nothing": `f(g: string, r: int): tuple := for (d := (-2 | -1 | 0 | 1 | 2); g[r + d] = '*') { d };
0`,
  "two searches in an alphabet": `letters := "abcdefghijklmnopqrstuvwxyz";
g(n: int): int := if (0 <= n < 26) then { n } else { 0 };
m(t: string, by: int): string := for (c: t) { if (letters[i: int] = c) then { letters[g(i + by)] } else { c } };
0`,
  "rows of a long table": `table := ((1000, "M"), (900, "CM"), (500, "D"), (400, "CD"), (100, "C"), (90, "XC"), (50, "L"), (40, "XL"), (10, "X"), (9, "IX"), (5, "V"), (4, "IV"), (1, "I"));
nat(n: int)<decides> := { 0 <= n; n };
f(n: nat): string := if ((value: int, symbol: string) = table[i: int]; value <= n) then { symbol } else { "" };
g(n: nat): string := if ((value: int, symbol: string) = table[i: int]; value <= n) then { symbol + g[n - value] } else { "" };
h(n: nat): string := if (value := table[i: int][0]; value <= n) then { h[n - value] } else { "" };
0`,
  "nine choices that may find nothing": `f(g: string, r: int): tuple := for (d := (-4 | -3 | -2 | -1 | 0 | 1 | 2 | 3 | 4); g[r + d] = '*') { d };
0`,
  "a count of neighbours": `array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
field := array[string];
minesAround(grid: field, row: int, column: int): int := {
  var count := 0;
  for (dr := (-1 | 0 | 1); dc := (-1 | 0 | 1); grid[row + dr][column + dc] = '*') {
    set count = count + 1
  };
  count
};
0`,
  "a number that is brought into a range from both sides": `
    wrap(n: int): int := if (n < 0) then { wrap[n + 26] } else { if (n >= 26) then { wrap[n - 26] } else { n } };
    turn(n: int): int := if (n > 180) then { turn[n - 360] } else { if (n <= -180) then { turn[n + 360] } else { n } };
    (wrap(-60), wrap(77), turn(900), turn(-900))`,
};

/** Programs that the translation once took for others: none may be proved wrongly. */
const subtle: Readonly<Record<string, string>> = {
  "an index bound by a later choice": `g(a: int, b: int): int :=
      one { exists i { x := (a, b)[i]; i = (1 | 0); x } };
    h(a: int, b: int): int := { g[a, b] = b; 7 }; 0`,
  "a search whose index a later choice binds":
    "f(xs: tuple): tuple := all { exists i { x := xs[i]; i = (1 | 0); x } }; 0",
  "an index bound by a later call": `k(i: any)<iterates> := { i = (1 | 0); 5 };
    f(xs: tuple): tuple := all { exists i { x := xs[i]; 5 = k[i]; x } }; 0`,
  "a later number that a comparison needs": `down(k: int): int := (k <= 0; 0) | (k > 0; down[k - 1]);
    f(n: int): int := { r := down[y]; y := n - 1; r }; 0`,
  "a call that never makes a choice": `w(a: any)<iterates> := exists h, t { a = (h, t); (h, w[t]) };
    f(a: any)<iterates> := exists b { a = w[b]; b }; 0`,
  "a condition that waits for an index":
    "f(xs: tuple): tuple := all { exists i { if (i = 0) then { 1 } else { 2 }; xs[i] } }; 0",
  "a value that one branch gives": `f(xs: tuple, n: int): tuple :=
      all { exists i, y { if (n = 0) then { y = 1 } else { 2 }; x := xs[i]; y = 5; (y, x) } }; 0`,
  "a choice inside a condition before a search": `f(xs: tuple, n: int): tuple :=
      all { exists i { y := (if (n = 0) then { (1 | 2) } else { 3 }); x := xs[i]; (y, x) } }; 0`,
  "a choice between two searches":
    "f(xs: tuple, ys: tuple): tuple := all { exists i, j { ys[i]; (1 | 2); xs[j]; j } }; 0",
  "a number compared with a function": `inc(x: int): int := x + 1;
    g(p: int): int := { p = inc; 7 };
    h(p: int): int := if (p = int) then { 1 } else { 0 - 7 }; 0`,
  "a name that gets its value beside a loop": `f(xs: tuple)<decides> := { exists y { r := for (x: xs) { y = x; x }; y = 1; r } };
g(xs: tuple)<decides> := { exists y { r := for (x: xs) { y = x; x }; r } };
h(xs: tuple)<decides> := { exists y { r := for (x: xs; y = x) { x }; y = 1; r } };
k(xs: tuple, m: int)<decides> := { exists y { r := for (x: xs) { y := 2; x }; y = m; r } }; 0`,
  "tests before the search that gives the value": `small(x: int)<decides> := if (x < 3) then { x } else { fail };
pair(n: int)<iterates>: any := (n | (n, n) | (2, 1));
one1(n: int): any := (n, n);
a(xs: tuple): tuple := all { exists i, n { small[n]; n = xs[i]; n } };
b(xs: tuple): tuple := all { exists i, n { string[n]; n = xs[i]; n } };
c(m: int): tuple := all { exists n, k { small[n]; (n, k) = pair(m); n } };
d(m: int): tuple := all { exists n, k { int[n]; (n, k) = pair(m); n } };
e(m: int): tuple := all { exists n, k { small[n]; (n, k) = one1(m); n } };
g(xs: tuple, m: int): tuple := all { exists i, n, x { small[n]; x = xs[i]; n = m; x } };
h(xs: tuple, m: int): tuple := all { exists i, n, x { if (n = 1) then { 1 } else { 2 }; x = xs[i]; n = m; x } };
k(xs: tuple, m: int): tuple := all { exists i, n, x { for (y: n) { if (y = 1) then { 1 } else { 2 } }; x = xs[i]; n = x; x } };
l(xs: tuple, m: int): tuple := all { exists i, n, x { for (y: n) { y }; x = xs[i]; n = x; x } };
0`,
  "tests by a type before the search": `small(x: int)<decides> := if (x < 3) then { x } else { fail };
f(xs: tuple): tuple := for ((n: small, k) = xs[i: int]) { n };
g(xs: tuple): tuple := for (xs[i: int] = (n: small, k)) { n };
h(xs: tuple): tuple := all { exists i, n { small[n]; n = xs[i]; n } };
k(xs: tuple): tuple := all { exists i, n { string[n]; n = xs[i]; n } };
0`,
  "tests of text before the search": `b(xs: tuple): tuple := all { exists i, n { string[n]; n = xs[i]; n } };
c(xs: tuple): tuple := all { exists i, n, x { string[n]; x = xs[i]; n = x; x } };
d(xs: tuple): tuple := all { exists i, n, x { int[n]; x = xs[i]; n = x; x } };
0`,
  "a loop whose condition reads what it sets": `f(a: int): int := { var n := 1; for (x := (1 | 2 | 3); x > n) { set n = n + x }; n };
g(a: int): int := { var n := 1; for (x: (1 , 2 , 3); x > n) { set n = n + x }; n };
(f(1), g(1))`,
  "a search after a test that waits": `small(x: int)<decides> := if (x < 3) then { x } else { fail };
over(x: any)<decides> := 2 > x;
few := type{u: int where u >= 1, u <= 3};
f1(n: int)<iterates>: any := { a: small; b: int; x := (5, 6)[b]; (1, 0) = (a, b); x };
f2(n: int)<iterates>: any := { a: small; b: int; a = (1, 6)[b]; b = 0; a };
f3(n: int)<iterates>: any := { a: small; b: int; a = (1, 6)[b]; (1, 0) = (a, b); a };
f4(n: int)<iterates>: any := { a: small; b: int; a = (0, 6)[b]; (1, 0) = (a, b); a };
f5(n: int)<iterates>: any := { a: int; if (a < 3) then { 1 } else { 2 }; b: int; a = (0, 6)[b]; a = 1; b = 0; a };
f6(n: int)<decides>: any := { a: small; a = { all { v2: any; over[v2]; (5,6)[l: int]; v2 = ()[j: int]; v2 }; 0 }; 7 };
f7(n: int)<decides>: any := { a: small; a = { all { ()[j: int] }; 0 }; 7 };
f8(n: int)<decides>: any := { a: small; a = { all { exists v2 { (5,6)[l: int]; v2 = ()[j: int]; v2 } }; 0 }; 7 };
f9(n: int)<iterates>: any := { a: small; b: int; c: any; a = { k: int; k2 := ()[k]; { (b, c) = (b, n); a } }; (a, b) };
f10(n: int)<iterates>: any := { c: small; { k: int; k1 := ()[k]; k }; n };
f11(n: int)<iterates>: any := { c: int; if (c < 3) then { 1 } else { 2 }; { k: int; k1 := ()[k]; k }; n };
f12(n: int)<iterates>: any := { c: int; if (c < 3) then { 1 } else { 2 }; if (n < 3) then { k: int; k1 := ()[k]; k } else { 7 }; n };
f13(n: int)<iterates>: any := { c: int; if (c < 3) then { 1 } else { 2 }; for (x: (1, 2)) { k: int; k1 := ()[k]; k }; n };
f14(n: int)<iterates>: any := { c: int; if (c < 3) then { 1 } else { 2 }; if (n < 3) then { k: int; k1 := (1, 2)[k]; c = k1; k } else { 7 }; n };
f15(n: int)<iterates>: any := { c: int; if (c < 3) then { 1 } else { 2 }; for (x: (1, 2)) { k: int; k1 := (1,)[k]; c = k1; k }; n };
f16(n: int)<iterates>: any := { a: small; b: int; c: int; a = { all { b }[b] }; (1, 0) = (a, b); a = (a * c); 3 };
f17(n: int)<iterates>: any := { a: small; b: int; c: int; a = { all { 0 }[b] }; (1, 0) = (a, b); a = (a * c); 3 };
0`,
  "steps beside a search in a list that is written out": `a(n: int): tuple := for (n = 3; x: (5,6)) { x };
b(n: int): tuple := for (i: int; i = n; x := (5,6)[i]) { x };
c(n: int): tuple := all { n = 3; (5,6)[i: int] };
d(n: int): tuple := for (x: (5,6); y: (7,8)) { x + y + n };
e(n: int): tuple := for (x: ((5,6),(7,8)); y: x) { y + n };
g(n: int): tuple := for (x: ((5,6),(7,8)); y: x; y > n) { y };
h(n: int): tuple := for (x: ((5,6),(),(7,8)); y := x[0]; z: (1, n); z = 1) { y };
k(n: int): tuple := all { i: int; x := (5,6)[i]; j: int; y := ()[j]; x };
l(n: int): tuple := all { exists x, y { (x, y) = (n, 2); (x, 2) = (3, y); (5,6)[i: int] } };
0`,
};

const backwards = (statements: string): string => `
  app(xs: any, ys: any)<iterates> :=
    ((xs = (); ys) | (exists h, t { xs = (h, t); (h, app[t, ys]) }));
  ident(v: any) := v;
  f(w: any, n: int): tuple := all { exists a, b, r, y { ${statements}; (a, b) } }; 0`;
/** Later equations that the Machine tries before it makes a choice in the call. */
const seenAhead = [
  "r = app[a, b]; r = w",
  "r = app[a, b]; n > 0; r = w",
  "r = app[a, b]; (r, 1) = y; y = (w, 1)",
];
/** And some that it does not, so that it never ends. */
const notSeenAhead = [
  "r = app[a, b]; r = ident[w]",
  "r = app[a, b]; r = (w, 1)[0]",
  "w = ident[app[a, b]]",
  "r = y + 1; r = app[a, b]; y = n",
];

describe("the proved checker", () => {
  const outcomeOf = (source: string) =>
    proveProgram(source).find(({ name }) => name === "f")?.outcome.kind;
  it.each(seenAhead)("proves a call run backwards with %s", (statements) => {
    expect(outcomeOf(backwards(statements))).toBe("proved");
  });
  it.each(notSeenAhead)("does not prove one with %s", (statements) => {
    expect(outcomeOf(backwards(statements))).toBe("refused");
  });

  it("finds a definition that is the whole program", () => {
    const source = "f(n: int): int := if (n = 0) then { 1 } else { n * f[n - 1] }";
    const proofs = proveProgram(source);
    expect(proofs.map((proof) => explain(source, proof, proofs))).toEqual([
      expect.stringContaining("f[-1] did not end in the time"),
    ]);
  });

  it.each(Object.entries(subtle))("agrees with the Machine on %s", (_, source) => {
    const compared = proveProgram(source).map((proof) => compare(source, proof, 60));
    expect(compared.flatMap(({ problems }) => problems)).toEqual([]);
    expect(compared.flatMap(({ unfinished }) => unfinished)).toEqual([]);
  });

  it.each(Object.entries(everyday))("proves all of %s", { timeout: 60_000 }, (_, source) => {
    const proofs = proveProgram(source);
    const open = proofs.filter(({ outcome }) => outcome.kind !== "proved").map(({ name }) => name);
    expect(open.filter((name) => name !== "array")).toEqual([]);
    expect(proofs.flatMap((proof) => compare(source, proof, 60).problems)).toEqual([]);
  });
  // Of twice 40 programs by authors who knew only the language. See WORLDS.md.
  it.each([
    "p02",
    "p04",
    "p05",
    "p07",
    "p08",
    "p09",
    "p18",
    "p21",
    "p22",
    "p23",
    "p25",
    "p31",
    "p34",
    "p36",
    "p38",
    "q04",
    "q07",
    "q08",
    "q10",
    "q21",
    "q32",
    "q34",
    "q35",
    "q40",
  ])("proves the whole of the foreign program %s", { timeout: 120_000 }, (name) => {
    const source = readFileSync(new URL(`foreign/${name}.verse`, import.meta.url), "utf8");
    const main = proveProgram(source).find((proof) => proof.name === mainName);
    expect(main?.outcome.kind).toBe("proved");
  });
  it(
    "uses what is in a long table where what is known of its rows isn't enough",
    { timeout: 60_000 },
    () => {
      const numbers = Array.from({ length: 14 }, (_, at) => at * at).join(", ");
      const source = `t := (${numbers}); f(n: int)<decides>: int := { n = 3; 1 }; g(a: int): int := f[t[2] - 1]; 0`;
      expect(proveProgram(source).map(({ name, outcome }) => [name, outcome.kind])).toEqual([
        ["f", "proved"],
        ["g", "proved"],
        [mainName, "proved"],
      ]);
    },
  );
  it("has an answer for a type that speaks of a call's result", { timeout: 60_000 }, () => {
    const source = readFileSync(new URL("foreign/p14.verse", import.meta.url), "utf8");
    const proof = proveProgram(source).find(({ name }) => name === "transpose");
    expect(proof?.outcome.kind).toBe("refused");
  });

  it("does not prove a tuple that contains itself", () => {
    for (const body of ["q = (q,); 1", "q = (p, 1); p = (q, 1); 1", "q = (q,); p = (p,); p = q; 1"])
      expect(outcomeOf(`f(w: any)<decides> := { exists p, q { ${body} } }; 0`)).not.toBe("proved");
  });
  it("does not cover a backwards call that has nothing to start from", () => {
    const source = `rb(xs: any)<iterates> :=
        ((xs = (); ()) | (exists h, t, u { xs = (h, t); u = rb[t]; (1 | 2); (h, u) }));
      f(w: any): tuple := all { exists l { r := rb[l]; r = w; l } }; 0`;
    expect(outcomeOf(source)).toBe("unsupported");
  });

  it("does not call a long run wrong", { timeout: 60_000 }, () => {
    const source = `up(n: int)<decides>: int :=
      { n >= 0; n <= 20 * 20; if (n = 20 * 20) then { 0 } else { up[n + 1] } }; 0`;
    const proofs = proveProgram(source);
    expect(proofs.map((proof) => explain(source, proof, proofs))[0]).toContain(
      "up[0] did not end in the time",
    );
  });

  it("finds a call with a tuple of a declared length that goes wrong", () => {
    const source = `nat(n: int)<decides> := { n >= 0; n };
      light(p: nat, left: nat, button: nat) := (p, left, button);
      tick(s: light): light := (s[0], s[1] - 2, s[2]); 0`;
    const proofs = proveProgram(source);
    const text = proofs.map((proof) => explain(source, proof, proofs)).join("\n");
    expect(text).toContain("tick: WRONG: tick[(");
  });

  it("covers a definition at the end of a program", () => {
    expect(proveProgram("f(x: int): int := x").map(({ name }) => name)).toEqual(["f"]);
  });

  it.each(Object.entries({ ...untrue, ...untrueMade }))(
    "does not prove a function that %s",
    { timeout: 60_000 },
    (_, source) => {
      expect(outcomeOf(source)).not.toBe("proved");
    },
  );
  it.each(
    Object.entries({ ...proved, ...typed, ...made, ...dependent, ...accepting, ...ordinaryNeeds }),
  )("proves %s", { timeout: 120_000 }, (_, source) => {
    // Functions that give one, as `list` does, are checked where they are used.
    const proofs = proveProgram(source).filter(
      ({ outcome }) =>
        outcome.kind !== "unsupported" || !outcome.what.startsWith("it gives a function"),
    );
    expect(proofs.map(({ name, outcome }) => [name, outcome.kind])).toEqual(
      proofs.map(({ name }) => [name, "proved"]),
    );
    // The proof is about a translation, so the Machine has to agree.
    expect(proofs.flatMap((proof) => compare(source, proof, 30).problems)).toEqual([]);
  });

  const slow = { timeout: 60_000 };
  it("has no character among the values of a program that mentions none", () => {
    const outcomesOf = (source: string) => proveProgram(source).map(({ outcome }) => outcome.kind);
    // What is neither an integer nor a tuple doesn't exist here, and the output says so.
    const source =
      "f(x: any): int := if (int[x]) then { x } else { if (tuple[x]) then { 0 } else { () } };";
    expect(outcomesOf(`${source} f(1)`)).toEqual(["proved", "proved"]);
    expect(outcomesOf(`${source} f('a')`)).not.toContain("proved");
  });
  it.each(Object.entries(noRests))("doesn't take a loop for the rest: %s", slow, (_, body) => {
    const source = `f(a: int, b: int): int := { xs := (4, 5, 6); ${body} }; f(1, 2)`;
    const [proof] = proveProgram(source);
    expect(new Machine(parse(source)).run(10_000).status).toBe("stuck");
    expect(proof?.outcome.kind).not.toBe("proved");
  });
  it("takes only a loop over all items but the first for that", slow, () => {
    const source = `${rests} 0`;
    const proofs = proveProgram(source);
    const found = proofs.filter((proof) =>
      explain(source, proof, proofs).includes("the result = the rest of"),
    );
    expect(found.map(({ name }) => name)).toEqual(["rest", "looked", "turned"]);
    // The first calls that are tried have no more than one item, which tells little here.
    expect(proofs.flatMap((proof) => compare(source, proof, 300).problems)).toEqual([]);
  });
  it("does not read a function that is given as a tuple", () => {
    const source = "f(t: type, x: t): any := x; f[int, 3]";
    const [f] = proveProgram(source);
    expect(f?.outcome.kind).toBe("unsupported");
  });
  it("says when a function that may fail never has an answer", () => {
    const source = `f(x: int)<decides>: int := { x > x; x };
      g(x: int)<decides>: int := { x > 0; x };
      h(x: int, y: int)<decides>: int := { x * x * y * y < 0; x }; 0`;
    const proofs = proveProgram(source);
    const [f, g, h] = proofs.map((proof) => explain(source, proof, proofs));
    expect(f).toContain("gives: no answer");
    expect(g).not.toMatch(/no answer/i);
    expect(h).toContain("BUT NO ANSWER was found");
  });
  it("says loudly that a proved program has no answer", () => {
    const source = `f(x: int)<iterates> := { x > x; x }; f[1]`;
    const proofs = proveProgram(source);
    const [f, program] = proofs.map((proof) => explain(source, proof, proofs));
    expect(f).toContain("BUT IT NEVER HAS AN ANSWER");
    expect(program).toContain("BUT IT HAS NO ANSWER");
  });
  it("approves a relation only after those that it can call", () => {
    const [proof] = proveProgram("f(x: int): int := x; f[1]").slice(-1);
    const code = proof?.code ?? [];
    expect(code.length).toBeGreaterThan(1);
    expect(approveAll(code)).toBe(true);
    const lying = code.map((each, at) =>
      at < code.length - 1 ? each : { ...each, body: { kind: "no" } as const },
    );
    expect(approveAll(lying)).toBe(false);
  });
  it("shows only the step, not another case, with a call that goes wrong", () => {
    const source = `cell(c: int)<decides> := { 0 <= c; c <= 2; c };
      board(b: any)<decides> := exists x, y { b = (x, y); cell[x]; cell[y]; b };
      f(b: board, i: int)<decides>: cell := b[i] + 1; 0`;
    const proofs = proveProgram(source);
    const text = proofs.map((proof) => explain(source, proof, proofs)).join("\n");
    expect(text).toMatch(
      /WRONG: f\[.*\n {2}line 3: `: cell`, at `c <= 2` in line 1\n.*\nthe program/,
    );
  }, 60_000);
  it("refuses a program with a name that nothing binds, as the Machine does", () => {
    expect(() => proveProgram("f(x: int): int := x + y; 0")).toThrow(ScopeError);
  });
  it("proves the others where a function runs for too long", () => {
    const source = `down(n: int): int := if (n > 0) then { down(n - 1) } else { 0 };
      f(n: int): int := if (n = 100000000000000000000) then { 0[0] } else { down(1000000000) }; 0`;
    const kinds = proveProgram(source).map(({ name, outcome }) => [name, outcome.kind]);
    expect(kinds).toContainEqual(["down", "proved"]);
    expect(kinds).not.toContainEqual(["f", "proved"]);
  }, 60_000);
  it("names the step in a type of a type, and says when no call was found", () => {
    const source = `cell(c: int)<decides> := { 0 <= c; c <= 2; c };
      row(b: any)<decides> := exists x, y { b = (x, y); cell[x]; cell[y]; b };
      grid(g: any)<decides> := exists r, s { g = (r, s); row[r]; row[s]; g };
      f(g: grid): row := for (r: g) { r[0] + r[1] };
      h(a: int, b: int where exists c { if (c = b) then { 1 } else { 1 = 2 } }): int := 1; 0`;
    const proofs = proveProgram(source);
    const text = proofs.map((proof) => explain(source, proof, proofs)).join("\n");
    // f[((1, 0), (2, 2))] would be (1, 4).
    expect(text).toMatch(
      /WRONG: f\[.*\n {2}line 4: `: row`, at `c <= 2` in line 1\n {2}this may fail/,
    );
    expect(text).toMatch(/h's conditions: not proved[^]*no call that its types accept was found/);
  }, 60_000);
  it("keeps what is proved where running all calls would be too much", () => {
    // Each function calls the one before three times, so f6 would be run 729 times.
    const levels = [1, 2, 3, 4, 5, 6].map(
      (at) => `f${at}(n: nat, k: int): nat :=
        if (k > 1) then { f${at - 1}[n, k] + 1 } else { f${at - 1}[n, 1] + f${at - 1}[n, 2] };`,
    );
    const source = `nat(x: int)<decides> := { x >= 0; x };
      down(n: nat): nat := if (n = 0) then { 0 } else { down[n - 1] };
      f0(n: nat, k: int): nat := if (k = 0) then { down[n] } else { n + 1 };
      ${levels.join("\n")}
      g(n: nat): int := if (f6[n, 100] = n + 7) then { 1 } else { 0[0] }; 0`;
    const unproved = proveProgram(source).filter(({ outcome }) => outcome.kind !== "proved");
    expect(unproved.map(({ name }) => name)).toEqual(["g"]);
  }, 60_000);
  it("doesn't take a step that would get stuck for the reason of no answer", () => {
    const source = `same(x: int)<decides> := x + 0;
      f(xs: tuple): tuple :=
        { ys := for (x: xs) { same[x] }; if (ys = xs) then { ys } else { 0[0] } }; 0`;
    const proofs = proveProgram(source);
    expect(proofs.map((proof) => explain(source, proof, proofs)).join("\n")).toMatch(
      /WRONG: f\[.* gives no answer\n.*\n {2}that this call goes wrong is certain/,
    );
  }, 60_000);
  it("leaves out an alternative that accepts nothing", () => {
    const source = `f(a: int, b: int where if (a = b) then { 1 = 2 } else { 1 }): int := 1; 0`;
    const proofs = proveProgram(source);
    const [f] = proofs.map((proof) => explain(source, proof, proofs));
    expect(f).toContain("a is not b");
    expect(f).not.toContain("nothing");
  });
  it("names the call that is left when the others get smaller", () => {
    const source = `f(xs: tuple, i: int): int := if (x := xs[i]) then {
        if (x = 0) then { f[xs, i + 1] } else {
        f[xs, i] } } else { 0 }; 0`;
    const proofs = proveProgram(source);
    const [f] = proofs.map((proof) => explain(source, proof, proofs));
    expect(f).toContain("line 3: `f[xs, i]`");
  }, 60_000);
  it("names a step that the call it shows gets to", () => {
    const source = `up(low: int) := ((s: any)<decides> => { if (s = ()) then { s } else {
        exists h, r { s = (h, r); int[h]; low < h; up[h][r]; s } } });
      add(low: int, x: int, s: up[low] where low < x): up[low] :=
        if (s = ()) then { (x, ()) } else {
          if (x < s[0]) then { (x, s) } else {
          (s[0], add[s[0], x, s[1]]) } }; 0`;
    const proofs = proveProgram(source);
    const text = proofs.map((proof) => explain(source, proof, proofs)).join("\n");
    expect(text).toMatch(/WRONG: add\[.*\n {2}line 6: `add\[s\[0\], x, s\[1\]\]`/);
  });
  it("doesn't blame a program for what is too deep for the Machine", () => {
    const source = `down(n: int where n >= 0): int := if (n = 0) then { 0 } else { down(n - 1) };
      if (down(210) = 0) then { 1 } else { 0[0] }`;
    const proofs = proveProgram(source);
    const text = proofs.map((proof) => explain(source, proof, proofs)).join("\n");
    expect(text).toContain("down: proved to end");
    expect(text).not.toContain("WRONG");
  }, 60_000);
  it("doesn't give a reason of another kind than what stopped the call", () => {
    // It gets stuck at `x > 0`, for x = (), and not at `0[0]`.
    const source = `k(t: tuple): int := {
      ys := for (i := (0 | 1 | 2 | 3 | 4 | 5); x := t[i]; x > 0) { x };
      if (y := ys[0]) then { if (y > 0) then { 1 } else { 0[0] } } else { 2 } }; 0`;
    const proofs = proveProgram(source);
    const text = proofs.map((proof) => explain(source, proof, proofs)).join("\n");
    expect(text).toMatch(/WRONG: k\[.* gets stuck\n.*\n {2}that this call goes wrong is certain/);
  }, 60_000);
  it("names the step after which there is no answer", () => {
    const source = `pop(n: int)<decides>: int := { n > 0; n - 1 };
      f(n: int): int := { y := n + 1; pop[y] }; 0`;
    const proofs = proveProgram(source);
    const texts = proofs.map((proof) => explain(source, proof, proofs));
    expect(texts[1]).toContain("line 2: `pop[y]`");
  });
  it("says that a condition which is always false accepts nothing", () => {
    const source = "f(x: int where 2 <= 1): int := x; g(x: int where 1 <= 2): int := x; 0";
    const proofs = proveProgram(source);
    const [f, g] = proofs.map((proof) => explain(source, proof, proofs));
    expect(f).toContain("accepts: nothing");
    expect(g).toContain("accepts: x is an integer\n");
  });

  it.each(Object.entries(wrong))("finds a call where it %s", slow, (_, [source, call]) => {
    const proofs = proveProgram(source);
    const texts = proofs.map((proof) => explain(source, proof, proofs));
    expect(texts.join("\n")).toContain(`WRONG: ${call}`);
  });

  it.each([
    `nat(x: int)<decides> := { x >= 0; x }; f(n: nat): nat := n + 1; f[1]`,
    `ints(a: tuple)<decides> := for (x: a) { int[x] };
     first(xs: ints): int := if (x := xs[0]) then { x } else { 0 }; first[(1, 2)]`,
    `vec(n: int) := ((xs: any)<decides> => { if (xs = ()) then { n = 0; xs } else {
       n > 0; exists h, r { xs = (h, r); int[h]; vec[n - 1][r]; xs } } });
     head(n: int, xs: vec[n]): any := if (n > 0) then { xs[0] } else { () }; head[1, (3, ())]`,
    `f(x: any, y := (x | 0)) := y; f[1, 0]`,
  ])("relies on no reading of a type: %#", (source) => {
    /** The proofs if one function's types are read wrongly in one way, if there is such a way. */
    const readWrongly = (wanted: number, way: number) => {
      let at = 0;
      let isWrong = false;
      const proofs = proveProgram(source, (accepts) => {
        const other = at++ === wanted ? misreadings(accepts)[way] : undefined;
        isWrong ||= other !== undefined;
        return other ?? accepts;
      });
      return isWrong ? proofs : null;
    };
    let tried = 0;
    for (const wanted of proveProgram(source).keys())
      for (let way = 0; ; way++) {
        const proofs = readWrongly(wanted, way);
        if (proofs === null) break;
        tried++;
        expect(proofs.flatMap((proof) => compare(source, proof, 30).problems)).toEqual([]);
      }
    expect(tried).toBeGreaterThan(1);
  });

  it("says which step of a function may go wrong", () => {
    const source = `nat(x: int)<decides> := { x >= 0; x };
      f(x: int): nat :=
        x + 1; 0`;
    const proofs = proveProgram(source);
    const [, text] = proofs.map((proof) => explain(source, proof, proofs));
    expect(text).toContain("line 2: `: nat`, at `x >= 0` in line 1");
  });
  it("does not say that a function succeeds if its types were read too narrowly", () => {
    const source = "f(x: int): int := { x > 0; x }; f[1]";
    const positive: Claim = atMost(constant(1n), place(0));
    const [proof] = proveProgram(source, (accepts) => [...accepts, positive]);
    expect(proof?.outcome.kind).toBe("refused");
  });
  it("calls nothing wrong that the types reject, if they were read too widely", () => {
    const source = "nat(x: int)<decides> := { x >= 0; x }; f(n: nat): nat := n; f[1]";
    const proofs = proveProgram(source, (_, arity) => (arity === 1 ? [integer(place(0))] : []));
    const texts = proofs.map((proof) => explain(source, proof, proofs));
    expect(texts[1]).toContain("f: not proved");
    expect(texts.join()).not.toContain("WRONG");
  });

  it("does not approve a promise that was not proved", () => {
    const never = { kind: "constant", value: 0n } as const;
    const loop = (measure: readonly (typeof never)[]) => ({
      name: "loop",
      promises: [{ inputs: [], needs: [], count: "succeeds" as const, gives: [], measure }],
      body: { kind: "call" as const, callee: "loop", args: [] },
    });
    expect(approveAll([loop([])])).toBe(false);
    expect(approveAll([loop([never])])).toBe(false);
  });

  it("does not cover a search that waits for a later one", () => {
    const source = `f(xs: tuple): tuple := all { exists t, i, j {
      x := t[i]; y := xs[j]; t = (y, y + 1); (x, y) } }; 0`;
    expect(outcomeOf(source)).toBe("unsupported");
  });
  it("compares a run that is too deep for the core", () => {
    const source = `count(i: int)<decides>: int :=
        { i >= 0; if (i = 0) then { 0 } else { count[i - 1] } };
      slow(n: int) := ((x: any)<decides> => { int[x]; count[x * x * 20 + 60 + n - n]; x });
      f(n: int, a: slow[n]): int := a + 1; 0`;
    for (const proof of proveProgram(source))
      expect(compare(source, proof, 10).problems).toEqual([]);
  }, 60_000);
  it("gives up on a function with a number that is too large for the search", () => {
    const source = "f(x: int): int := x + 9007199254740993123; 0";
    const last = proveProgram(source).find(({ name }) => name === "f");
    expect(last?.outcome).toEqual({
      kind: "unsupported",
      what: "it takes too long to find a proof",
    });
  });

  it("says nothing of items that a tuple may not have", () => {
    const source = `${flat}
      triple(a: nat, b: nat, c: nat) := (a, b, c);
      pairs(xs: list[triple]) := for (x: xs) { (x[0], x[1]) }; 0`;
    const proofs = proveProgram(source);
    const pairs = proofs.find(({ name }) => name === "pairs");
    const text = pairs === undefined ? "" : explain(source, pairs, proofs);
    expect(text).toContain("pairs: proved");
    expect(text.split("gives:")[1]).not.toContain("the item[2]");
    expect(text).toContain("length of the item = 2");
    expect(text).toContain("for each item of the result, the item[1] is an integer");
  });
  it("gives a call that goes wrong in the core more time", { timeout: 60_000 }, () => {
    const source = `ten := (1, 2, 3, 4, 5, 6, 7, 8, 9, 10);
      f(n: int): int := {
        for (x: ten) { for (y: ten) { for (z: (1, 2, 3, 4, 5, 6, 7)) { x + y * z } } }; 0[n] }; 0`;
    const proofs = proveProgram(source);
    const f = proofs.find(({ name }) => name === "f");
    expect(f === undefined ? "" : explain(source, f, proofs)).toContain("f: WRONG");
  });

  it(
    "finds a call for which it isn't so what a type says of a function",
    { timeout: 60_000 },
    () => {
      // A number that is in the list already gets lost.
      const source = `${ints}
      insert(k: int, x: int, xs: ints): same(k, (x, xs)) :=
        if (xs = ()) then { (x, ()) } else { if (x < xs[0]) then { (x, xs) } else {
          if (x = xs[0]) then { xs } else { (xs[0], insert(k, x, xs[1])) } } }; 0`;
      const proofs = proveProgram(source);
      const insert = proofs.find(({ name }) => name === "insert");
      const text = insert === undefined ? "" : explain(source, insert, proofs);
      expect(text).toMatch(/insert: WRONG: insert\[(-?\d+), \1, \(\1, /);
    },
  );

  it(
    "doesn't say that a type rejects everything if that is all that is proved",
    { timeout: 120_000 },
    () => {
      const source = `${ints}
      endless(xs: ints): int := if (xs = ()) then { 0 } else { endless((1, xs)) };
      odd(xs: any) := ((y: int)<decides> => { ints[xs]; y = endless(xs); y });
      f(xs: ints): odd(xs) := 0; 0`;
      const proofs = proveProgram(source);
      const texts = proofs.map((proof) => explain(source, proof, proofs));
      expect(texts.join("\n")).toContain("ONLY FOR VALUES THAT IT REJECTS");
      expect(texts.join("\n")).not.toContain("NEVER HAS AN ANSWER");
    },
  );

  it("stops looking for calls when the time for it is over", () => {
    // Each argument is fine alone, and only a question tells that they don't fit together.
    const source = `fit(a: any, b: any, c: any, d: any) := ((n: any)<decides> =>
        if (n = ()) then { a = b; b = c; c = d; n }
        else { exists h, r { n = (h, r); fit(a, b, c, d)[r]; n } });
      f(a: any, b: any, c: any, d: any, n: fit(a, b, c, d))<decides> := if (a = b) then { c } else { d }; 0`;
    const proofs = proveProgram(source);
    const proof = proofs.find(({ name }) => name === "f");
    if (proof === undefined) throw new Error("There is no f.");
    limitSearch(0.001);
    try {
      const began = Date.now();
      while (Date.now() - began < 2);
      expect(explain(source, proof, proofs)).toContain("f: proved to end without getting stuck");
      expect(Date.now() - began).toBeLessThan(5_000);
    } finally {
      limitSearch(Infinity);
    }
  }, 60_000);

  it("shows a call that goes wrong also where there was no time for a proof", () => {
    const source = `rest(xs: tuple) := all { i: int; i > 0; xs[i] };
      sum(xs: tuple): int := if (x := xs[0]) then { int[x] + sum(rest(xs)) } else { 0 };
      twice(xs: tuple): tuple := if (x := xs[0]) then { (x, x) + twice(rest(xs)) } else { () };
      g(n: int): int := if (n > 5) then { twice((n,))[2] } else { n };
      h(n: int): int := g(n); 0`;
    // What an earlier test has asked would need no time.
    forgetAnswers();
    limitSearch(0.001);
    try {
      const proofs = proveProgram(source);
      expect(proofs.every(({ outcome }) => outcome.kind !== "proved")).toBe(true);
      limitSearch(60);
      const text = proofs.map((proof) => explain(source, proof, proofs)).join("\n");
      expect(text).toMatch(/^g: WRONG: g\[6\] gives no answer\n.*\bmay be in twice/m);
      expect(text).toMatch(/^sum: WRONG: sum\[\(\(\),\)\] gives no answer$/m);
      expect(text).toMatch(/^twice: not proved\n {2}it takes too long/m);
    } finally {
      limitSearch(Infinity);
    }
  }, 60_000);

  it("shows a call that goes wrong where the type of the result is not proved in time", () => {
    const source = `rest(xs: tuple) := all { i: int; i > 0; xs[i] };
      sum(xs: tuple): int := if (x := xs[0]) then { int[x] + sum(rest(xs)) } else { 0 };
      same_sum(xs: any) := ((ys: tuple)<decides> => { sum(ys) = sum(xs); ys });
      half(xs: tuple): same_sum(xs) := if (xs[2]) then { rest(xs) } else { xs }; 0`;
    forgetAnswers();
    limitSearch(0.001);
    try {
      const proofs = proveProgram(source);
      limitSearch(60);
      const half = proofs.find(({ name }) => name === "half");
      expect(half?.outcome).toMatchObject({ what: expect.stringContaining("the type same_sum") });
      const text = half === undefined ? "" : explain(source, half, proofs);
      expect(text).toMatch(/^half: WRONG: half\[.*\] gets stuck/);
    } finally {
      limitSearch(Infinity);
    }
  }, 60_000);

  it("shows a call that goes wrong of a function that is not covered", () => {
    const source = `small(n: int)<decides> := { 0 <= n; n <= 9; n };
      cell(n: small): int := { r := alloc(n); write(r, 2); if (n > 3) then { read(r)[0] } else { read(r) } };
      letter(c: small): int := if (c = 7) then { 'a' } else { c };
      fine(n: small): int := { r := alloc(n); read(r) };
      letter(7)`;
    const proofs = proveProgram(source);
    const text = proofs.map((proof) => explain(source, proof, proofs)).join("\n");
    expect(text).toMatch(/^cell: WRONG: cell\[[4-9]\] gets stuck$/m);
    expect(text).toMatch(/^letter: WRONG: letter\[7\] gets stuck$/m);
    expect(text).toMatch(
      /^fine: not covered on its own: .*\n.*\n {2}no call that was tried goes wrong$/m,
    );
    expect(text).toMatch(/^the program: WRONG: it gets stuck$/m);
  }, 60_000);
  it("doesn't give a number to a function that takes a function", () => {
    // The Machine's function types accept any value, so they don't tell what was meant.
    const source = `apply(f: type{(:int) => :int}, x: int): any := { s := "a"; f(x) };
      step := type{(:int) => :int};
      named(f: step, x: int): any := { s := "a"; f(x) };
      made(t: any) := (f: any => { g := step[f]; g });
      hidden(f: made(0), x: int): any := { s := "a"; f(x) };
      of(t: type, x: int): any := { s := "a"; t[x] };
      wrong(x: int): any := { s := "a"; x[0] };
      apply((k: int => k + 1), 2)`;
    const proofs = proveProgram(source);
    const text = proofs.map((proof) => explain(source, proof, proofs)).join("\n");
    expect(text.match(/^.*: WRONG/gm)).toEqual(["wrong: WRONG"]);
  }, 60_000);
  it("shows a call that goes wrong where a condition can't be asked about", () => {
    const source = `half(n: int, k: int where (n = k + k; n > 1)): int := if (k = 1) then { 0[0] } else { k }; 0`;
    forgetAnswers();
    limitSearch(0.001);
    try {
      const proofs = proveProgram(source);
      limitSearch(60);
      const text = proofs.map((proof) => explain(source, proof, proofs)).join("\n");
      expect(text).toMatch(/^half: WRONG: half\[2, 1\] gets stuck$/m);
    } finally {
      limitSearch(Infinity);
    }
  }, 60_000);

  it.each([
    "if (u = ()) then { t } else { d < u[0]; t }",
    "if (u[0]) then { d < u[0]; t } else { t }",
    "if (u[0] > d) then { t } else { u = (); t }",
    "if (u = ()) then { t } else { exists e, v { u = (e, v); d < e }; t }",
  ])(
    "proves a sorted list of pairs to be a type: %s",
    (order) => {
      const source = `tower(t: any)<decides> := if (t = ()) then { t } else {
        exists d, u { t = (d, u); int[d]; tower[u]; ${order} } };
      top(t: tower where t[0]): int := t[0]; 0`;
      expect(proveProgram(source).filter(({ outcome }) => outcome.kind !== "proved")).toEqual([]);
    },
    60_000,
  );
  it("takes a count with a type of its own into the type of the result", () => {
    const source = `nat(n: int)<decides> := { n >= 0; n };
      ints(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, r { xs = (h, r); int[h]; ints[r]; xs } };
      size(xs: ints): nat := if (xs = ()) then { 0 } else { 1 + size(xs[1]) };
      number(xs: any) := ((n: nat)<decides> => { ints[xs]; size(xs) = n; n });
      long(n: any) := ((xs: ints)<decides> => { size(xs) = n; xs });
      copy(xs: ints, n: number(xs)): long(n) :=
        if (xs = ()) then { xs } else { (0, copy(xs[1], n - 1)) }; 0`;
    expect(proveProgram(source).filter((proof) => !isFine(proof))).toEqual([]);
  }, 60_000);
  it("isn't misled by a name for something else than the type that it hides", () => {
    // f((), 0) has 1 for n. The type gives back what nat gives, but this nat adds one.
    const source = `nat(n: int)<decides> := { n >= 0; n };
      ints(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, r { xs = (h, r); int[h]; ints[r]; xs } };
      size(xs: ints): int := if (xs = ()) then { 0 } else { 1 + size(xs[1]) };
      next(a: any) := ((n: int)<decides> => {
        ints[a]; size(a) <= n; exists nat { nat = (x: int => x + 1); nat[n] } });
      f(xs: ints, n: next(xs)): int := if (n = 1) then { 0[0] } else { n }; 0`;
    const proof = proveProgram(source).find(({ name }) => name === "f");
    expect(proof?.outcome.kind).not.toBe("proved");
  }, 60_000);
  it("proves what comes first in a result, for each way through a function", () => {
    const source = `meeting(from: int, to: int)<decides> := { from < to; (from, to) };
      agenda(ms: any)<decides> := if (ms = ()) then { ms } else { exists m, rest {
        ms = (m, rest); meeting[m]; agenda[rest];
        if (rest = ()) then { ms } else { m[1] <= rest[0][0]; ms } } };
      free(m: meeting, ms: agenda)<decides>: agenda := if (ms = ()) then { ms } else {
        ((m[1] <= ms[0][0]) | (ms[0][1] <= m[0])); free[m, ms[1]]; ms };
      book(m: meeting, ms: agenda where free[m, ms]): agenda :=
        if (ms = ()) then { (m, ()) }
        else { if (m[0] < ms[0][0]) then { (m, ms) } else { (ms[0], book(m, ms[1])) } }; 0`;
    expect(proveProgram(source).filter((proof) => !isFine(proof))).toEqual([]);
  }, 120_000);
  it("finds that one comparison is enough for all items", () => {
    // What is over before the first meeting is in the way of none: that needs induction.
    const source = `meeting(from: int, to: int)<decides> := { from < to; (from, to) };
      agenda(ms: any)<decides> := if (ms = ()) then { ms } else { exists m, rest {
        ms = (m, rest); meeting[m]; agenda[rest];
        if (rest = ()) then { ms } else { m[1] <= rest[0][0]; ms } } };
      free(m: meeting, ms: agenda)<decides>: agenda := if (ms = ()) then { ms } else {
        ((m[1] <= ms[0][0]) | (ms[0][1] <= m[0])); free[m, ms[1]]; ms };
      before(m: meeting, ms: agenda where ms[0]): agenda :=
        if (m[1] <= ms[0][0]) then { free[m, ms] } else { ms };
      after(m: meeting, ms: agenda where ms[0]): agenda :=
        if (ms[0][1] <= m[0]) then { free[m, ms] } else { ms }; 0`;
    const proofs = proveProgram(source);
    const text = proofs.map((proof) => explain(source, proof, proofs)).join("\n");
    expect(text).toContain("before: proved to end");
    expect(text).toContain("always has an answer if: length of ms = 0; or m[1] <= ms[0][0]\n");
    // It may still be in the way of the next one.
    expect(text).toContain("after: not proved");
  }, 120_000);
  it(
    "tests a parameter again in a type that uses it, also where its own type is a call",
    { timeout: 60_000 },
    () => {
      const source = `list(h: any)<decides> := if (h = ()) then { h } else { exists v, r { h = (v, r); int[v]; list[r]; h } };
      size(h: list): int := if (h = ()) then { 0 } else { 1 + size(h[1]) };
      place(h: any) := ((p: int)<decides> => { list[h]; 0 <= p; p < size(h); p });
      get(h: list, p: place(h)): int := if (p = size(h) - 1) then { h[0] } else { get(h[1], p) };
      fresh(h: list, q: place(h)): type{u: int where get((7, h), q) = u} := get(h, q);
      wrong(h: list, q: place(h)): type{u: int where get((7, h), q) = u} := 7; 0`;
      const proofs = proveProgram(source);
      const kinds = new Map(proofs.map(({ name, outcome }) => [name, outcome.kind]));
      expect(kinds.get("fresh")).toBe("proved");
      const wrong = proofs.find(({ name }) => name === "wrong");
      expect(wrong === undefined ? "" : explain(source, wrong, proofs)).toContain("wrong: WRONG");
    },
  );
  it(
    "proves inequalities between products, and not their false neighbours",
    { timeout: 60_000 },
    () => {
      const isProved = (parameters: string, fact: string) =>
        proveProgram(`f(${parameters}): type{u: int where ${fact}} := 0; 0`).every(
          ({ outcome }) => outcome.kind === "proved",
        );
      const ordered = "a: int, b: int, c: int, d: int where a >= 0, c >= 0, a <= b, c <= d";
      expect(isProved(ordered, "a * c <= b * d")).toBe(true);
      expect(isProved(ordered, "a * c < b * d")).toBe(false);
      expect(isProved("a: int, b: int", "(a + 2 * b) * (a + 2 * b) >= 0")).toBe(true);
      expect(isProved("a: int, b: int", "(a + 2 * b) * (a + b) >= 0")).toBe(false);
      expect(isProved("a: int", "a * a >= a")).toBe(true);
      expect(isProved("a: int", "a * a >= a + 1")).toBe(false);
      expect(isProved("a: int, b: int", "4 * a * b <= (a + b) * (a + b)")).toBe(true);
      expect(isProved("a: int, b: int", "5 * a * b <= (a + b) * (a + b)")).toBe(false);
    },
  );
  it("takes two calls for the same where arithmetic says that their arguments are", () => {
    const lemma = (conditions: string, other = "m") => `
      nat := type{n: int where n >= 0};
      power(b: int, n: nat): int := if (n = 0) then { 1 } else { b * power(b, n - 1) };
      f(b: int, n: nat, h: nat, m: nat where ${conditions}):
        type{u: int where power(b, n) = power(b, ${other})} := 0; 0`;
    const isProved = (source: string) =>
      proveProgram(source).every(({ outcome }) => outcome.kind === "proved");
    expect(isProved(lemma("n = h + m, h = 0"))).toBe(true);
    expect(isProved(lemma("m <= n, n <= m"))).toBe(true);
    expect(isProved(lemma("n + 1 = m + 1"))).toBe(true);
    expect(isProved(lemma("n = h + m, h <= 1"))).toBe(false);
    expect(isProved(lemma("m <= n, n <= m", "m + 1"))).toBe(false);
  });
  it("proves a function with a loop that calls it once more, to say more of it", () => {
    const source = `tree(t: any)<decides> := { exists v, ts { t = (v, ts); int[v]; tuple[ts]; for (u: ts) { tree[u] }; t } };
      sum(xs: tuple, i: int)<decides>: int := { i >= 0; if (x := xs[i]) then { int[x] + sum[xs, i + 1] } else { 0 } };
      total(t: tree)<decides>: int := { exists v, ts { t = (v, ts); v + sum[for (u: ts) { total[u] }, 0] } };
      bad(t: tree): int := { n := total[t]; n > 0; n }; 0`;
    const kinds = new Map(proveProgram(source).map(({ name, outcome }) => [name, outcome.kind]));
    expect(kinds.get("total")).toBe("proved");
    expect(kinds.get("bad")).toBe("refused");
  });
  it("proves nothing with a function parameter that its type doesn't say", () => {
    // The body of such a parameter isn't known. If it were taken to have no answers, all would follow.
    const proofs = proveProgram(`${ints}
      count(xs: ints): int := if (xs = ()) then { 0 } else { 1 + count(xs[1]) };
      seven(xs: any) := ((u: int)<decides> => { ints[xs]; count(xs) = 7; u });
      once(f: type{(:int) => :int}, xs: ints): seven(xs) := f(0);
      twice(f: type{(:int) => :int}, xs: ints): seven(xs) := f(f(0));
      fine(f: type{(:int) => :int}, xs: ints): int := f(count(xs));
      0`);
    const provedOnes = proofs.filter(({ outcome }) => outcome.kind === "proved");
    const names = provedOnes.map(({ name }) => name);
    expect(names).toContain("fine");
    expect(names).not.toContain("once");
    expect(names).not.toContain("twice");
  }, 60_000);
  it("says which way through a function isn't proved, be it that the time is over", () => {
    // That one reverse undoes the other needs what the reverse of a join is.
    const source = `${ints}
      glue(xs: ints, ys: ints): ints := if (xs = ()) then { ys } else { (xs[0], glue(xs[1], ys)) };
      turn(xs: ints): ints := if (xs = ()) then { () } else { glue(turn(xs[1]), (xs[0], ())) };
      again(xs: any) := ((ys: ints)<decides> => { ints[xs]; ys = turn(turn(xs)); ys });
      copy(xs: ints): again(xs) := if (xs = ()) then { () } else { (xs[0], copy(xs[1])) };
      0`;
    limitSearch(5);
    try {
      const proofs = proveProgram(source);
      limitSearch(60);
      const copy = proofs.find(({ name }) => name === "copy");
      const text = copy === undefined ? "" : explain(source, copy, proofs);
      expect(text).toContain("proved when xs = ()\n  missing when xs isn't ():\n");
      expect(text).toContain("it could not show that turn(turn(xs)) = xs\n");
    } finally {
      limitSearch(Infinity);
    }
  }, 120_000);
  it("finds that one recursive type is part of another that tests less, in either order", () => {
    const list = (name: string, tests: string): string =>
      `${name}(xs: any)<decides> := if (xs = ()) then { xs } else {
        exists h, r { xs = (h, r); int[h]; ${tests} ${name}[r]; xs } };`;
    const uses = `count(xs: ints): int := if (xs = ()) then { 0 } else { 1 + count(xs[1]) };
      fine(xs: nats): int := count(xs);
      wrong(xs: ints): nats := xs; 0`;
    const types = [list("nats", "h >= 0;"), list("ints", "")];
    for (const order of [types, [...types].reverse()]) {
      const proofs = proveProgram(`${order.join("\n")}\n${uses}`);
      const kinds = new Map(proofs.map(({ name, outcome }) => [name, outcome.kind]));
      expect(kinds.get("fine")).toBe("proved");
      expect(kinds.get("wrong")).toBe("refused");
      // What is said comes in the order of the program.
      expect([...kinds.keys()].slice(0, 2)).toEqual(order.map((type) => type.split("(")[0]));
    }
  });
  it("names what is missing also where a function has no cases, and not an easier fact", () => {
    // That the list is one shorter is easy. That the text stays the same takes a fact about `glue`.
    const source = `${ints}
      glue(xs: ints, ys: ints): ints := if (xs = ()) then { ys } else { (xs[0], glue(xs[1], ys)) };
      turn(xs: ints): ints := if (xs = ()) then { () } else { glue(turn(xs[1]), (xs[0], ())) };
      count(xs: ints): int := if (xs = ()) then { 0 } else { 1 + count(xs[1]) };
      line(l: any)<decides> := exists a, b { l = (a, b); ints[a]; ints[b]; l };
      text(l: line): ints := glue(turn(l[0]), l[1]);
      moved(l: any) := ((r: line)<decides> => { line[l]; text(r) = text(l); count(r[0]) = count(l[0]) - 1; r });
      left(l: line where (l[0] = (:any, :any))): moved(l) := (l[0][1], (l[0][0], l[1]));
      0`;
    limitSearch(10);
    try {
      const proofs = proveProgram(source);
      limitSearch(60);
      const left = proofs.find(({ name }) => name === "left");
      const text = left === undefined ? "" : explain(source, left, proofs);
      expect(text).toContain("it could not show that text(l) = text((l[0][1], (l[0][0], l[1])))");
    } finally {
      limitSearch(Infinity);
    }
  }, 120_000);
  it("doesn't say that something is missing if it is known to be false", () => {
    // `hard(xs[1])` is larger than 0, so nobody has to show that it isn't.
    const source = `${ints}
      pos(k: int)<decides> := { k > 0; k };
      hard(xs: ints): pos := if (xs = ()) then { 1 } else { h := hard(xs[1]); h * h * h - h + 1 };
      0`;
    limitSearch(5);
    try {
      const proofs = proveProgram(source);
      limitSearch(20);
      const text = proofs.map((proof) => explain(source, proof, proofs)).join("\n");
      expect(text).toContain("hard: not proved");
      expect(text).not.toContain("it could not show that hard(");
    } finally {
      limitSearch(Infinity);
    }
  }, 60_000);
  it("approves nothing because of what it remembers", () => {
    const source = "twice(n: int): type{ r: int where r = n + n } := n + 1; 0";
    const liar: Memory = {
      recall: (question) => (question.startsWith("(check ") ? "ok" : undefined),
      keep: () => {},
      forget: () => {},
    };
    const nothing: Memory = { recall: () => undefined, keep: () => {}, forget: () => {} };
    rememberIn(liar);
    try {
      const [twice] = proveProgram(source);
      expect(twice?.outcome).toMatchObject({ kind: "unsupported", what: notConfirmed });
    } finally {
      rememberIn(nothing);
    }
  });
  it("remembers answers, but not those of another checker", () => {
    const folder = mkdtempSync(join(tmpdir(), "worlds-"));
    try {
      const [path, checker] = [join(folder, "kept", "answers.txt"), join(folder, "checker")];
      writeFileSync(checker, "one");
      const first = memoryIn(path, checker);
      first.keep("question", "an answer");
      expect(first.recall("question")).toBe("an answer");
      appendFileSync(path, "half a li");
      const second = memoryIn(path, checker);
      expect(second.recall("question")).toBe("an answer");
      second.keep("another", "ok");
      expect(memoryIn(path, checker).recall("another")).toBe("ok");
      // A line that another program changed, or that two runs wrote into each other.
      writeFileSync(path, readFileSync(path, "utf8").replace("an answer", "no answer"));
      const damaged = memoryIn(path, checker);
      expect(damaged.recall("question")).toBeUndefined();
      expect(damaged.recall("another")).toBe("ok");
      damaged.forget();
      expect(damaged.recall("another")).toBeUndefined();
      expect(memoryIn(path, checker).recall("another")).toBeUndefined();
      writeFileSync(checker, "two");
      expect(memoryIn(path, checker).recall("question")).toBeUndefined();
    } finally {
      rmSync(folder, { recursive: true });
    }
  });
  it("names the equation that is missing, and proves all once it is stated as a function", () => {
    const program = (lemma: string, call: string) => `ints(xs: any)<decides> :=
        if (xs = ()) then { xs } else { exists h, r { xs = (h, r); int[h]; ints[r]; xs } };
      append(xs: ints, ys: ints): ints := if (xs = ()) then { ys } else { (xs[0], append(xs[1], ys)) };
      alike(xs: any) := ((ys: ints)<decides> => { ints[xs]; ys = append(xs, ()); ys });
      ${lemma}
      copy(xs: ints): alike(xs) := { ${call}xs }; 0`;
    const textOf = (source: string): string => {
      const proofs = proveProgram(source);
      return proofs.map((proof) => explain(source, proof, proofs)).join("\n");
    };
    expect(textOf(program("", ""))).toContain("it could not show that append(xs, ()) = xs\n");
    const lemma = `same_as(xs: any) := ((u: int)<decides> => { ints[xs]; append(xs, ()) = xs; u });
      nothing_after(xs: ints): same_as(xs) := if (xs = ()) then { 0 } else { nothing_after(xs[1]) };`;
    expect(textOf(program(lemma, "nothing_after(xs); "))).not.toContain("not proved");
  }, 60_000);
  it("proves all once more with the promise that one comparison is enough", () => {
    // `go` gives what its last call gives. A promise that it succeeds must not hide what that is.
    const proofs = proveProgram(`srt(xs: any)<decides> :=
        if (xs = ()) then { xs }
        else { exists h, r { xs = (h, r); int[h]; srt[r]; if (r = ()) then { xs } else { h <= r[0]; xs } } };
      go(k: int, xs: srt)<decides>: int := if (xs = ()) then { k } else { k <= xs[0]; go[k, xs[1]] };
      more(k: int, xs: srt)<decides>: int := if (xs = ()) then { k } else { k <= xs[0]; more[k, xs[1]] + 1 };
      0`);
    expect(proofs.filter((proof) => !isFine(proof)).map(({ name }) => name)).toEqual([]);
    expect(proofs.find(({ name }) => name === "go")?.outcome).toMatchObject({
      kind: "proved",
      enough: [{ count: "succeeds" }, { count: "succeeds" }],
    });
  }, 60_000);
  it("looks at each item of a table as long as the months of a year", () => {
    const table = (last: string) => `positive(n: int)<decides> := { n > 0; n };
      length(m: int where (1 <= m; m <= 12)): positive :=
        (31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, ${last})[m - 1]; 0`;
    const [right, wrong] = ["31", "0"].map((last) =>
      proveProgram(table(last)).find(({ name }) => name === "length"),
    );
    expect(right?.outcome.kind).toBe("proved");
    expect(wrong?.outcome.kind).toBe("refused");
  });
  it("calls no call wrong if it takes too long to see that its types accept it", () => {
    // The sum doesn't fit in a year, which takes the Machine more than 10,000 steps to find.
    const source = `year(y: int)<decides> := { y >= 0; y <= 99; y };
      month(m: int)<decides> := { m >= 1; m <= 12; m };
      nat(n: int)<decides> := { n >= 0; n };
      rest(n: nat, k: int where k > 0): nat := if (n < k) then { n } else { rest(n - k, k) };
      leap(y: year)<decides> := { rest(y, 4) = 0; y };
      length(y: year, m: month): nat :=
        if (m = 2) then { if (leap[y]) then { 29 } else { 28 } }
        else { (31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31)[m - 1] };
      before(y: year, m: month): nat :=
        if (m = 1) then { 0 } else { before(y, m - 1) + length(y, m - 1) };
      find(y: year, m: month, n: nat where before(y, m) + n <= 365): month :=
        if (n <= length(y, m)) then { m } else { find(y, m + 1, n - length(y, m)) }; 0`;
    limitSearch(5);
    try {
      const proofs = proveProgram(source);
      limitSearch(60);
      const text = proofs.map((proof) => explain(source, proof, proofs)).join("\n");
      expect(text).not.toContain("WRONG");
    } finally {
      limitSearch(Infinity);
    }
  }, 120_000);
  it("gives the reason of a measure that works, not that another one doesn't", () => {
    const source = `ints(xs: any)<decides> :=
        if (xs = ()) then { xs } else { exists h, r { xs = (h, r); int[h]; ints[r]; xs } };
      put(k: int, xs: ints): int :=
        if (xs = ()) then { k } else { if (xs[0] = k) then { 0[0] } else { put(k + 1, xs[1]) } }; 0`;
    const proofs = proveProgram(source);
    const text = proofs.map((proof) => explain(source, proof, proofs)).join("\n");
    expect(text).toMatch(
      /^put: WRONG: .*\n.*`if \(xs\[0\] = k\) then \{ 0\[0\] \}.*\n {2}something used as a tuple/m,
    );
    expect(text).not.toContain("gets smaller at every");
  }, 60_000);

  it("says that a function is proved only because it accepts no call", () => {
    const source = `above(a: any) := ((y: int)<decides> => { int[a]; y > y + a * a; y });
      f(a: int, b: above(a)): int := 0[0];
      g(a: int): int := a; 0`;
    const proofs = proveProgram(source);
    const texts = proofs.map((proof) => explain(source, proof, proofs).split("\n")[0]);
    expect(texts).toContain("f: proved to end without getting stuck, BUT IT ACCEPTS NO CALL");
    expect(texts).toContain("g: proved to end without getting stuck");
  });

  it("says when no call was found that a function accepts, or that fits its conditions", () => {
    const source = `power(b: int, n: int where n >= 0): int := if (n = 0) then { 1 } else { b * power(b, n - 1) };
      none(a: int where a * a = 50): int := a;
      root(a: int where a * a = 49): int := a;
      step(b: int, n: int, s: int where (n >= 0; s = power(b, n))): int := s * b;
      never(b: int, n: int, s: int where (n >= 0; s = power(b, n); s * s < 0)): int := s * b;
      root(7)`;
    const proofs = proveProgram(source);
    const text = proofs.map((proof) => explain(source, proof, proofs).split("\n")[0]).join("\n");
    expect(text).toMatch(/^none: .*BUT NO CALL was found that it accepts$/m);
    expect(text).toMatch(/^root: proved to end without getting stuck$/m);
    expect(text).toMatch(/^step's conditions: proved to end without getting stuck$/m);
    expect(text).toMatch(/^never's conditions: .*BUT/m);
  });
  it("tries the tuple that the case spells out", { timeout: 60_000 }, () => {
    const source = `f(t: tuple, i: int): int := if (t = ((1, 2), (3,)); x := t[i][0]) then {
      if (x = 1; i = 0) then { 1 } else { 0[0] } } else { 2 }; 0`;
    const proofs = proveProgram(source);
    const f = proofs.find(({ name }) => name === "f");
    const text = f === undefined ? "" : explain(source, f, proofs);
    expect(text).toContain("f: WRONG: f[((1, 2), (3,)), 1] gets stuck");
  });

  it("says that it does not cover a program with references", () => {
    const proofs = proveProgram("r := alloc(1); r");
    expect(proofs.map(({ outcome }) => outcome)).toMatchObject([{ what: "the built-in alloc" }]);
  });
  it("calls nothing wrong that only needs a definition that it doesn't cover", () => {
    // `g` comes after a `var` that a function reads, and `later` has two values. Without them a
    // call of `f` gets stuck.
    for (const source of [
      "f(x: int): int := g(x) + 1; var n := 0; g(x: int): int := x * 2; h(x: int): int := x + n; f(3)",
      "f(x: int): int := x + later; later := (1 | 2); f(3)",
    ]) {
      const proofs = proveProgram(source);
      const f = proofs.find(({ name }) => name === "f");
      expect(f?.outcome.kind).toBe("unsupported");
      const text = f === undefined ? "" : explain(source, f, proofs);
      expect(text).not.toContain("WRONG");
      expect(text).toContain("can't be run without the rest of the program");
    }
  });
  it("knows the value of a name that functions and types use", () => {
    const source = `
      double(n: int): int := n + n;
      limit := double(5) + 1;
      a(n: type{r: int where r < limit}): type{r: int where r < 11} := n;
      b(n: type{r: int where r < limit}): type{r: int where r < 10} := n;
      c(n: int): type{r: int where r > 10} := n * 0 + limit;
      a(3) + c(3)`;
    const outcomes = Object.fromEntries(
      proveProgram(source).map(({ name, outcome }) => [name, outcome.kind]),
    );
    expect(outcomes).toMatchObject({ a: "proved", c: "proved", [mainName]: "proved" });
    expect(outcomes["b"]).not.toBe("proved");
  });
  it("leaves out no function in what it reports", () => {
    const source = `
      f(x: int): int := x;
      a := g(1);
      g(n: int): int := n + a;
      var n := 0;
      h(x: int): int := f(x) + n;
      f(3)`;
    const outcomes = Object.fromEntries(
      proveProgram(source).map(({ name, outcome }) => [name, outcome]),
    );
    expect(outcomes).toMatchObject({
      f: { kind: "proved" },
      g: { what: "a function that is needed for the value of a, and needs it" },
      h: { what: "what is defined after a var" },
    });
  });
  it("tells apart a function after a var and one of the same name", () => {
    const source =
      "f(n: int): int := n; exists z { var c := 0; z = 3; f(n: int): int := n - 1; f(2) }";
    expect(proveProgram(source).map(({ name, outcome }) => [name, outcome.kind])).toEqual([
      ["f", "proved"],
      ["f''1", "proved"],
      [mainName, "proved"],
    ]);
  });
  it("knows a value that only other values use", () => {
    const source = `
      double(n: int): int := n + n;
      four := double(2);
      same := four;
      both := (four, (same, ()));
      f(x: int): type{r: int where r = 4} := x * 0 + both[1][0];
      f(1)`;
    expect(proveProgram(source).every(isFine)).toBe(true);
  });
  it("finds that the program is stuck where the value of a name is", () => {
    const source = `
      half(n: int where n > 0): int := n;
      x := half(0 - 1);
      f(n: int): int := n + x;
      7`;
    const kinds = proveProgram(source).map((proof) => [proof.name, isFine(proof)]);
    expect(Object.fromEntries(kinds)).toMatchObject({ half: true, f: false, [mainName]: false });
  });
  describe("knows what a + b is for tuples", () => {
    it.each(["tuple", "string", "ints"])("as %s", (type) => {
      const source = `
        ints(xs: tuple)<decides> := for (x: xs) { int[x] };
        given(a: ${type}, b: ${type}): type{u: ${type} where (u = a + b)} := a + b;
        right(a: ${type}, b: ${type}, c: ${type}): type{u: ${type} where (u = a + (b + c))} := (a + b) + c;
        before(a: ${type}): type{u: ${type} where (u = a)} := () + a;
        after(a: ${type}): type{u: ${type} where (u = a)} := a + ();
        first(a: ${type}, b: ${type}, h: any, t: ${type} where (a = (h,) + t)):
          type{u: ${type} where (u = (h,) + (t + b))} := a + b;
        (given((), ()), right((), (), ()), before(()), after(()))`;
      expect(proveProgram(source).every(isFine)).toBe(true);
    });
    it.each([
      "swapped(a: tuple, b: tuple): type{u: tuple where (u = b + a)} := a + b; swapped((1,), (2,))",
      "once(a: tuple, b: tuple): type{u: tuple where (u = a + b)} := (a + b) + b; once((1,), (2,))",
      "other(a: tuple, b: tuple, h: any, t: tuple where (a = (h,) + t)): type{u: tuple where (u = t + b)} := a + b; other((1, 2), (), 1, (2,))",
    ])("but not %s", (source) => {
      expect(proveProgram(source)[0]?.outcome.kind).not.toBe("proved");
    });
  });
  it("proves facts about flat tuples the way one would by hand", { timeout: 60_000 }, () => {
    const source = `
      rest(xs: tuple): tuple := all { i: int; i > 0; xs[i] };
      reverse(xs: tuple): tuple := if (xs = ()) then { () } else { reverse(rest(xs)) + (xs[0],) };
      of_join(a: tuple, b: tuple): type{u: int where (reverse(a + b) = reverse(b) + reverse(a))} :=
        if (a = ()) then { 0 } else { of_join(rest(a), b) };
      twice(xs: tuple): type{u: int where (reverse(reverse(xs)) = xs)} :=
        if (xs = ()) then { 0 } else { twice(rest(xs)); of_join(reverse(rest(xs)), (xs[0],)) };
      onto(xs: tuple, done: tuple): type{u: tuple where (u = reverse(xs) + done)} :=
        if (xs = ()) then { done } else { onto(rest(xs), (xs[0],) + done) };
      onto((1, 2, 3), ())`;
    expect(proveProgram(source).every(isFine)).toBe(true);
    const wrong = source.replace("reverse(b) + reverse(a)", "reverse(a) + reverse(b)");
    const outcomes = proveProgram(wrong).map(({ name, outcome }) => [name, outcome.kind]);
    expect(Object.fromEntries(outcomes)).toMatchObject({ of_join: "refused", onto: "proved" });
  });
  it("proves loops with vars as they are mostly written", { timeout: 120_000 }, () => {
    const source = `
      nat(n: int)<decides> := { n >= 0; n };
      ints(xs: tuple)<decides> := for (x: xs) { int[x] };
      pair(e: any)<decides> := { exists a, b { e = (a, b); int[a]; int[b] }; e };
      pairs(es: tuple)<decides> := for (e: es) { pair[e] };
      named(e: any)<decides> := { exists s, n { e = (s, n); string[s]; nat[n] }; e };
      book(es: tuple)<decides> := for (e: es) { named[e] };
      rows(xs: tuple)<decides> := for (x: xs) { ints[x] };
      size(xs: tuple): nat := { var n := 0; for (x: xs) { set n = n + 1 }; n };
      f13(xs: ints, k: int): int := { var at := 0 - 1; for (i: int; xs[i] = k) { set at = i }; at };
      f16(xs: ints, ys: ints): int := { var t := 0; for (i: int; x := xs[i]; y := ys[i]) { set t = t + x * y }; t };
      f18(xs: ints): ints := { var t := 0; ys := for (x: xs; x > 0) { x }; for (y: ys) { set t = t + y }; (t, size(ys)) };
      f20(es: pairs): int := { var best := (0, 0); for (e: es) { if (e[1] > best[1]) then { set best = e } else { () } }; best[0] };
      f21(xs: ints): ints := { double(ys: ints): ints := for (y: ys) { y * 2 }; var out := (); for (y: double(xs)) { set out = out + (y,) }; out };
      g1(s: string): ints := { var counts := (); var run := 0; for (c: s) { if (c = ' ') then { set counts = counts + (run,); set run = 0 } else { set run = run + 1 } }; counts + (run,) };
      g5(xs: ints, n: int): rows := { var left := (); var right := (); for (x: xs) { if (x <= n) then { set left = left + (x,) } else { set right = right + (x,) } }; (left, right) };
      g6(es: book): book := { var out := (); for (e: es) { name := e[0]; amount := e[1]; set out = out + ((name, amount + 1),) }; out };
      g10(n: nat)<decides>: nat := { n < 100; var a := 0; var b := 1; for (i: (1, 1, 1, 1)) { c := a + b; set a = b; set b = c }; b };
      g15(words: tuple where (for (w: words) { string[w] })): string := { var out := ""; for (w: words) { if (out = "") then { set out = w } else { set out = out + " " + w } }; out };
      g21(xs: ints): int := { var state := (0, 0); for (x: xs) { set state = (state[1], state[0] + x) }; state[0] + state[1] };
      0`;
    expect(
      proveProgram(source)
        .filter((proof) => !isFine(proof))
        .map(({ name }) => name),
    ).toEqual([]);
  });
  it("knows a table of the program, or of a function, in each loop over it", () => {
    const source = `
      h(k: int): int := { var c := 0; for (x: (1, 2)) { set c = c + k }; c };
      bs := ((50, 40), (20, 25)); nums := (5, 6);
      a(n: int): tuple := for (b: bs) { h(b[0]) };
      b(n: int): int := { var left := n; own := ((50, 40), (20, 25)); for (b: own) { set left = b[0] }; left };
      c(n: int): tuple := for (b: bs; n > b[1]) { h(b[0]) };
      d(n: int): int := { var c := 0; for (b: bs; n > b[1]) { set c = h(b[0]) }; c };
      e(n: int): int := { own := ((90, 1), (0, 2)); if (b: own; n >= b[0]) then { b[1] } else { 0 } };
      f(n: int): int := { var left := n; for (b: nums) { set left = b }; left };
      0`;
    expect(proveProgram(source).every(isFine)).toBe(true);
  });
  it("lets a function turn a negative number around before it counts down", () => {
    const source = `
      f(n: int): int := if (n < 0) then { f[0 - n] } else { if (n < 3) then { n } else { f[n - 2] } };
      g(n: int, k: int): int := if (n < 0) then { g[0 - n, k + 1] } else { if (n < 3) then { k } else { g[n - 2, k] } };
      (f(0 - 7), g(0 - 7, 0))`;
    expect(proveProgram(source).every(isFine)).toBe(true);
    // Here it is turned around again and again.
    const forever = "f(n: int): int := if (n < 1) then { f[0 - n] } else { f[n - 2] }; 0";
    expect(proveProgram(forever)[0]?.outcome.kind).not.toBe("proved");
  });
  describe("means the same in the core as on the Machine, be it proved or not", () => {
    it.each([
      ["conditions with many ways", programWithWays, 15],
      ["names that get their value late", programWithLateNames, 60],
      ["vars", programWithVars, 15],
    ])("for random programs: %s", { timeout: 120_000 }, (_, make, wanted) => {
      const random = randomFrom(11);
      for (let done = 0; done < wanted;) {
        const source = make(random);
        try {
          parse(source);
        } catch {
          // A name that is declared twice in a block.
          continue;
        }
        done++;
        limitSearch(1);
        const proofs = proveProgram(source);
        limitSearch(20);
        const wrong = proofs.flatMap((proof) => mistranslated(source, proof, 20));
        limitSearch(Infinity);
        expect([source, wrong]).toEqual([source, []]);
      }
    });
  });
  it("comes to an end with an equation that leads to longer and longer ones", () => {
    const conditions = ["a + b = a + b + a", "a + b + a = a + b", "a + (1,) = (1,) + a + (1,)"];
    for (const condition of conditions) {
      const source = `f(a: tuple, b: tuple where (${condition})): int := 0; 0`;
      expect(proveProgram(source).every(isFine)).toBe(true);
    }
  });
  it("knows what an empty tuple in a var is", () => {
    const source = `
      f(a: tuple): int := { var x := (); for (y: ((), ())) { set x = y }; size(x) };
      size(xs: tuple): int := if (xs = ()) then { 0 } else { 1 }; f(())`;
    expect(proveProgram(source).every(isFine)).toBe(true);
  });
  it("is not misled by what a var or another loop was before", () => {
    for (const source of [
      `main(k: int): int := { var v := 0; for (i: "ab") { 0 }; for (i: (0, 1)) { set v = v + i }; v };
       main(1)`,
      `f(xs: tuple): int := { var out := (); for (x: xs) { set out = (x, out) }; set out = 0; out };
       f((1, 2))`,
    ])
      expect(proveProgram(source).every(isFine)).toBe(true);
  });
  it("translates a function in the same way, whatever is defined after it", () => {
    const source = `
      step(n: int): int := { m := n + 1; m * 2 };
      steps(n: int): int := if (n <= 0) then { 0 } else { step(steps(n - 1)) };`;
    const bodyIn = (program: string) =>
      translate(parse(program))
        .flat()
        .flatMap((each) => (each.name === "steps" && "body" in each ? [each.body] : []));
    const later = "after(n: int, m: int where (steps(n) = m)): int := m; 0";
    expect(bodyIn(source + later)).toEqual(bodyIn(source + "0"));
  });
  it("tests what comes after where in the types that need it", () => {
    const half = `half(n: int where (n >= 0))<decides>: int :=
      if (n = 0) then { 0 } else { n > 1; 1 + half[n - 2] };`;
    const source = `${half}
      same(n: int, m: int where (n >= 0; half[n] = m)): type{u: int where (half[n] = u)} := m; same(4, 2)`;
    expect(proveProgram(source).every(isFine)).toBe(true);
    // With two answers the condition accepts an argument twice, and that can't be said again.
    const twice = `some(x: int)<iterates>: int := (x | x);
      f(n: int where some[n])<iterates>: type{u: int where (u = n)} := n; all { f[3] }`;
    expect(new Machine(parse(twice)).run(1_000).answers.map(({ text }) => text)).toEqual([
      "(3, 3)",
    ]);
    expect(proveProgram(twice).at(-1)?.outcome.kind).not.toBe("proved");
  });
  describe("proves nothing of a name that gets its value too late", () => {
    it.each([
      "u: int; 3 = (u <= 4); u",
      "a: int; b: int; a = (3 <= b); b = a; b",
      "less(x: any)<decides> := x <= 4; u: int; 3 = less[u]; u",
      "low := type{u: int where u >= 3; u <= 4}; low[3]",
      "item(i: int)<decides>: type{u: int where u >= 3; u <= 4} := (3, 4)[i]; item[0]",
    ])("%s", (source) => {
      expect(new Machine(parse(source)).run(1_000).status).toBe("stuck");
      expect(proveProgram(source).at(-1)?.outcome.kind).not.toBe("proved");
    });
    it.each([
      "u: int; u = 3; 3 = (u <= 4); u",
      "low := type{u: int where u >= 3, u <= 4}; low[3]",
      // The item of a loop has a value, so this loop is known to give the items.
      `digits(xs: tuple)<decides> := for (x: xs) { 0 <= int[x]; x <= 9 };
       at(xs: digits, i: int)<decides>: type{d: int where d <= 9} := xs[i];
       at[(1, 2, 3), 0]`,
    ])("but all of this: %s", (source) => {
      expect(new Machine(parse(source)).run(1_000).status).toBe("complete");
      expect(proveProgram(source).every(isFine)).toBe(true);
    });
    it("and what is proved of a random program is right", { timeout: 120_000 }, () => {
      const random = randomFrom(3);
      const seen = { stuck: 0, complete: 0 };
      while (seen.stuck < 150 || seen.complete < 50) {
        const source = programWithLateNames(random);
        let program: Expression;
        try {
          program = parse(source);
        } catch {
          // A name that is declared twice in a block.
          continue;
        }
        const { status, answers } = new Machine(program).run(5_000);
        // Most have no answer, and say little.
        if (status === "limited" || answers[0]?.text === "()") continue;
        const isProved = proveProgram(source).at(-1)?.outcome.kind === "proved";
        if (status === "stuck") {
          seen.stuck++;
          expect([source, isProved]).toEqual([source, false]);
        }
        if (!isProved) continue;
        seen.complete++;
        const functions = functionsIn(program);
        const code = runAsJavaScript(withoutTests(program, functions), functions, 5_000);
        if ("uncompiled" in code) continue;
        expect([source, code]).toEqual([source, { answers: answers.map(({ text }) => text) }]);
      }
    });
  });
  describe("writes a proved program as JavaScript", () => {
    const asCode = (source: string) => {
      const program = withoutVars(parse(source));
      const functions = functionsIn(program);
      return runAsJavaScript(withoutTests(program, functions), functions, 5_000);
    };
    it("gives the same answers for random programs", { timeout: 120_000 }, () => {
      const random = randomFrom(7);
      for (let compared = 0; compared < 400;) {
        const source = [programWithAnswers, programForErasing, programWithVars][compared % 3]?.(
          random,
        );
        if (source === undefined) throw new Error("No such program.");
        let program: Expression;
        try {
          program = parse(source);
          validateScope(program);
        } catch {
          // A name that is declared twice in a block.
          continue;
        }
        const functions = functionsIn(withoutVars(program));
        const untested = withoutTests(withoutVars(program), functions);
        const { status, answers } = new Machine(untested).run(10_000);
        if (status !== "complete") continue;
        const code = asCode(source);
        // Nothing makes sure that these programs end, whatever a function is given.
        if ("uncompiled" in code) continue;
        compared++;
        expect(code).toEqual({
          answers: answers.map(({ text }) => text.replaceAll(/<function [^>]*>/g, "<function>")),
        });
      }
    });
    it.each([
      // A function that calls itself at its end goes round, however long.
      [
        "f(n: int, t: int): int := if (n <= 0) then { t } else { f(n - 1, t + 1) }; f(30000, 0)",
        "30000",
      ],
      // This is left to the Machine, as g gives a its value.
      [
        "f(n: int)<decides>: int := { a: int; g(y: int)<decides> := { n }; a = g[a]; a }; f[3]",
        null,
      ],
      // But not while another way is left.
      [
        "f(n: int)<decides>: int := if (n = 0) then { 1 = 2; 0 } else { (f[n - 1] | { n = 2; 9 }) }; f[3]",
        "9",
      ],
      [
        "f(n: int): int := { go(k: int): int := if (k <= 0) then { n } else { go(k - 1) }; go(3) }; f(7)",
        "7",
      ],
      ["xs := (3, 1, 2); all { i: int; xs[i] > 1; i }", "(0, 2)"],
      ["exists a { ({ a = 1 } | 2); a = 3; a }", null],
      ["f(x: int)<iterates>: int := (x | x + 1); for (y := f[1]) { y * y }", "(1, 4)"],
      ["for (x: (1, 2)) { (x | 3) }", null],
      // Inside, x is another name, also while it waits for y.
      ["exists x, y { x = 1; (exists x { x = y + 1; y = 4; x }) + x }", "6"],
      ["exists x, y { z := (exists x { x = (y, 2); x }); y = 4; x = 1; (z, x) }", "((4, 2), 1)"],
      // The call gives p one of its values before y gets one.
      [
        `f(p: any)<decides>: any := ({ p = 1; 10 } | { p = 2; 20 });
         all { exists y { r := f[y]; y = (2 | 1); (y, r) } }`,
        null,
      ],
      [`for (c: "ab") { (c, 'z') }`, `("az", "bz")`],
    ])("gives what the Machine gives: %s", { timeout: 60_000 }, (source, answer) => {
      const { answers } = new Machine(parse(source)).run(200_000);
      const code = asCode(source);
      if (answer === null) expect(code).toHaveProperty("uncompiled");
      else expect(code).toEqual({ answers: [answer] });
      if (!source.includes("30000") && answer !== null)
        expect(answers.map(({ text }) => text)).toEqual([answer]);
    });
    it("makes a module whose functions test what they are given", async () => {
      const source = `
        digit(d: any)<decides> := { int[d]; 0 <= d; d <= 9; d };
        digits(ds: tuple)<decides> := for (d: ds) { digit[d] };
        number(ds: digits, i: type{i: int where 0 <= i}, n: int): int :=
          if (d := ds[i]) then { number(ds, i + 1, 10 * n + d) } else { n };
        vowel(c: char)<decides>: char := one { c = ('a' | 'e' | 'i' | 'o' | 'u'); c };
        either(n: int)<iterates>: int := (n | 0 - n);
        first(s: string)<decides>: char := s[0];
        louder(s: string): string := s + "!";
        number((4, 2), 0, 0)`;
      const proofs = proveProgram(source);
      expect(proofs.map(({ outcome }) => outcome.kind)).not.toContain("refused");
      const text = moduleFor(source, proofs, false);
      const made: unknown = await import(`data:text/javascript,${encodeURIComponent(text)}`);
      const exported = new Map<string, unknown>(Object.entries(made ?? {}));
      expect(exported.get("default")).toBe(42n);
      const call = (name: string, ...args: readonly unknown[]): unknown => {
        const found = exported.get(name);
        if (typeof found !== "function") throw new Error(`No function ${name}.`);
        return Reflect.apply(found, undefined, args);
      };
      expect(call("number", [1, 2, 3n], 0, 0)).toBe(123n);
      expect(call("number", [1, 20], 0, 0)).toBeUndefined();
      expect(call("number", [1, 2], -1, 0)).toBeUndefined();
      expect(call("digits", "ab")).toBeUndefined();
      expect(call("either", 3)).toEqual([3n, -3n]);
      expect(() => call("digit", 1.5)).toThrow(TypeError);
      // A text and a character are different values, and each answer can be passed on.
      expect(call("louder", call("louder", "ab"))).toBe("ab!!");
      expect(String(call("vowel", call("first", "ab")))).toBe("a");
      expect(call("vowel", "a")).toBeUndefined();
      expect(call("vowel", call("char", "b"))).toBeUndefined();
      expect(() => call("char", "ab")).toThrow(TypeError);
    });
  });
  describe("rewrites vars that stay in one function", () => {
    it("knows what a var holds from the types of functions, and of items", () => {
      const source = `
        one_if(c: char): int := if (c = 'a') then { 1 } else { 0 };
        count(s: string): int := { var n := 0; for (c: s) { set n = n + one_if(c) }; n };
        rev(s: string): string := { var r := ""; for (c: s) { set r = (c,) + r }; r };
        last(s: string)<decides>: char := { var l := s[0]; for (c: s) { set l = c }; l };
        nums := type{t: tuple where for (x: t) { int[x] }};
        turned(s: nums): nums := { var r := (); for (c: s) { set r = (c,) + r }; r };
        (count("banana"), rev("abc"), last["abc"], turned((1, 2)))`;
      const proofs = proveProgram(source);
      expect(proofs.filter(({ outcome }) => outcome.kind !== "proved")).toEqual([]);
      expect(runUntested(source, proofs, 60, false)).toMatchObject({
        answers: [`(3, "cba", 'c', (2, 1))`],
      });
    });
    it("tells a local name from the function that it hides", () => {
      const top = "g(x: int): int := x + 100;";
      const loop = "var t := 0; for (x: xs) { set t = t + g(1) }; t";
      const wrong = `nat(n: int)<decides> := { n >= 0; n }; ${top}
        f(xs: tuple): int := { g(a: int): nat := a - 5; ${loop} }; f((1, 2))`;
      const outcomes = new Map(
        proveProgram(wrong).map(({ name, outcome }) => [name, outcome.kind]),
      );
      expect(outcomes.get("f")).not.toBe("proved");
      for (const source of [
        `${top} f(xs: tuple): int := { g(a: int): int := a * 2; ${loop} }; f((1, 2))`,
        `${top} f(g: int, xs: tuple): int := { var t := 0; for (x: xs) { set t = t + g }; t }; f(2, (1, 2))`,
      ])
        expect(run(withoutVars(parse(source)))).toEqual(["complete", "4"]);
    });
    it.each([
      [
        "a name that means a function with several answers",
        `two(x: int)<iterates>: int := (x | x + 1);
         h(k: int)<iterates>: low := { o := two; var t := 1; y := o[3]; set t = t + y; t };`,
      ],
      [
        "a function inside that has several answers and doesn't say so",
        "h(k: int)<iterates>: low := { two(x: int) := (x | x + 1); var t := 1; y := two[3]; set t = t + y; t };",
      ],
      [
        "an argument without a value",
        `item(i: int)<decides>: type{u: int where u >= 3, u <= 4} := (3, 4)[i];
         h(k: int)<iterates>: low := { var t := 1; i: int; j := item[i]; set t = t + j; t };`,
      ],
      [
        "a function of the program that has several answers and doesn't say so",
        `two(x: int) := (x | x + 1);
         h(k: int)<iterates>: low := { var t := 1; y := two[3]; set t = t + y; t };`,
      ],
      [
        "a type in a local name, which takes no item and gives no value",
        `item(i: int)<decides>: type{u: int where u >= 3, u <= 4} := (3, 4)[i];
         g(k: int)<decides>: low := { var t := 1; y := item[k]; set t = t + y; t };
         h(n: int)<iterates>: int := { t := int; j: int; z := t[j]; g[j] };`,
      ],
      [
        "a function that is called before its parameter has a value",
        `g(k: int)<decides>: low := { var t := 1; y := (3, 4)[k]; set t = t + y; t };
         h(n: int)<iterates>: int := { j: int; g[j] };`,
      ],
      [
        "the same with the call further out",
        `g(k: int)<decides>: low := { var t := 1; y := (3, 4)[k]; set t = t + y; t };
         of(k: int)<decides>: int := g[k];
         h(n: int)<iterates>: int := { j: int; of[j] };`,
      ],
    ])("proves nothing of a var beside several answers: %s", (_, source) => {
      // The second answer adds to what the first one left in t, so it is 8 and not 5.
      const program = `low := type{n: int where n <= 5}; ${source} all { h[0] }`;
      expect(run(parse(program))).toEqual(["stuck"]);
      const main = proveProgram(program).find(({ name }) => name === mainName);
      expect(main?.outcome.kind).not.toBe("proved");
    });
    it("takes a type that only calls itself", () => {
      const source =
        "loop(t: any)<decides> := { loop[t]; t }; f(t: loop): int := { var n := 0; set n = n + 1; n }; 0";
      expect(() => proveProgram(source)).not.toThrow();
    });
    const run = (program: Expression) => {
      const { status, answers } = new Machine(program).run(20_000);
      // An unknown in an answer has another number in another program.
      return [status, ...answers.map(({ text }) => text.replace(/\?'u\d+#\d+/g, "?"))];
    };
    it("gives the same answers for random programs", { timeout: 60_000 }, () => {
      const random = randomFrom(5);
      for (let compared = 0; compared < 400;) {
        const program = parse(programWithVars(random));
        const made = withoutVars(program);
        if (made === program || mentionsReferences(made)) continue;
        const written = run(program);
        if (written[0] === "limited") continue;
        compared++;
        const rewritten = run(made);
        if (isDeepStrictEqual(rewritten, written)) continue;
        // In `1 = { f(()); x }` the call is stuck, and the equation fails. To read a var x the Machine
        // waits for the call, and otherwise it fails. What is stuck like this is never proved, and
        // neither is a loop of which a type was guessed that is wrong.
        expect([written[0], rewritten[0]]).toContain("stuck");
        const main = proveProgram(made).find(({ name }) => name === mainName);
        expect(main?.outcome.kind).not.toBe("proved");
      }
    });
    it.each([
      "a := (1 | 2); var n := 0; x := (1 | 2 | 3); set n = n + x; n",
      "var c := 0; next() := { set c = c + 1; c }; (next(), next())",
      "xs := (1, 2); var n := 0; i: int; x := xs[i]; set n = n + x; n",
    ])("leaves one alone that takes turns, or is used elsewhere: %s", (source) => {
      expect(mentionsReferences(withoutVars(parse(source)))).toBe(true);
      expect(proveProgram(source).at(-1)?.outcome.kind).not.toBe("proved");
    });
    it("calls no call of a loop's function wrong, as nobody wrote it", () => {
      const source = `f(n: any): any := { var a := n; for (x: (1, 2)) { set a = a + x }; a }; f(1)`;
      const proofs = proveProgram(source);
      const texts = proofs.map((proof) => explain(source, proof, proofs));
      expect(texts.join("\n")).toContain("f: WRONG: f[()] gets stuck");
      expect(texts.join("\n")).not.toMatch(/^a loop in f.*WRONG/m);
    });
  });
  describe("runs a proved program without the tests that its proof makes needless", () => {
    /** The answers as written, and without the tests, and how many steps each takes. */
    const runs = (source: string) => {
      const proofs = proveProgram(source);
      expect(proofs.every(isFine)).toBe(true);
      const main = proofs.find(({ name }) => name === mainName);
      if (main?.definition === undefined) throw new Error("The program has no last expression.");
      const { steps: before, ...written } = machineRun(source, main.definition, [], 1_000_000);
      const { steps: after, ...untested } = runUntested(source, proofs, 60, false);
      return { written, untested, before, after };
    };
    const same = (source: string, answers: readonly string[]) => {
      const { written, untested } = runs(source);
      expect(written).toEqual({ answers });
      expect(untested).toEqual({ answers });
    };
    it("leaves out a lemma and the types of a list", { timeout: 60_000 }, () => {
      const source = `${ints}
        total(xs: ints): int := if (xs = ()) then { 0 } else { xs[0] + total(xs[1]) };
        same_total(xs: any) := ((ys: ints)<decides> => { ints[xs]; total(ys) = total(xs); ys });
        put(x: int, xs: ints): same_total((x, xs)) :=
          if (xs = ()) then { (x, ()) } else { if (x <= xs[0]) then { (x, xs) } else { (xs[0], put(x, xs[1])) } };
        sort(xs: ints): same_total(xs) := if (xs = ()) then { () } else { put(xs[0], sort(xs[1])) };
        sort((5, (3, (4, (1, ())))))`;
      const { written, untested, before, after } = runs(source);
      expect(untested).toEqual(written);
      expect(after * 10).toBeLessThan(before);
    });
    it("keeps a type that gives back another value than it is given", () => {
      same("twice(n: int): int := n * 2; f(x: twice): int := x; f(3)", ["6"]);
      same("twice(n: int): int := n * 2; f(x: int): twice := x; f(3)", ["6"]);
      same("next(n: int): int := n + 1; same(n: next): int := n; f(x: same): int := x; f(3)", [
        "4",
      ]);
      const branch = "low(n: int): int := if (n > 2) then { 2 } else { n }; f(x: low): int := x;";
      same(`${branch} (f(1), f(9))`, ["(1, 2)"]);
    });
    it("keeps the tests of a call that fails by them", () => {
      const source = `
        half(n: int where n > 0): int := n - 1;
        f(n: int): int := if (m := half[n]) then { m } else { 7 };
        (f(3), f(0))`;
      same(source, ["(2, 7)"]);
    });
    it("keeps a call that may fail, though nobody uses its value", () => {
      const source = `
        half(n: int where n > 0): int := n - 1;
        f(n: int): int := if (m := half[n]) then { 1 } else { 7 };
        (f(3), f(0))`;
      same(source, ["(1, 7)"]);
    });
    it("keeps a value that only the branch after a condition uses", () => {
      const source = `
        next(n: int): int := n + 1;
        f(n: int): int := if (m := next(n); n > 0) then { m } else { 7 };
        all_next(xs: tuple): tuple := for (x := xs[i:int]; m := next(i)) { m };
        (f(3), f(0), all_next((5, 5)))`;
      same(source, ["(4, 7, (1, 2))"]);
    });
    it("keeps an equation with a name that a condition, or the other side, gives a value", () => {
      const source = `
        same(x: tuple)<decides> := { for (v: x) { v = 3; v }; x };
        f(n: int)<decides>: int := if (m := n; m > 0) then { m = 3; n } else { n };
        g(n: int)<decides>: int := exists m { m = { m = 3; n }; n };
        all { same[(1, 2)] | same[(3, 3)] | f[1] | f[3] | g[1] | g[3] }`;
      same(source, ["((3, 3), 3, 3)"]);
    });
    it("keeps a value that is used before the step that gives it", () => {
      const source = `
        next(n: int): int := n + 1;
        f(n: int): int := exists m, k { k = m + 1; m = next(n); k };
        f(3)`;
      same(source, ["5"]);
    });
    it("gives the same answers for random programs", { timeout: 60_000 }, () => {
      // See randomErased.ts for why these need no proof.
      const random = randomFrom(4);
      let compared = 0;
      while (compared < 400) {
        const program = parse(programForErasing(random));
        const written = new Machine(program).run(20_000);
        if (written.status !== "complete") continue;
        compared++;
        const untested = new Machine(withoutTests(program, functionsIn(program))).run(20_000);
        const textsOf = ({ answers }: typeof written) => answers.map(({ text }) => text);
        expect([untested.status, textsOf(untested)]).toEqual(["complete", textsOf(written)]);
        const guarded = new Machine(withGuards(program)).run(20_000);
        expect([guarded.status, textsOf(guarded)]).toEqual(["complete", textsOf(written)]);
      }
    });
    it("finds which calls that may fail never do so because of their arguments", () => {
      const source = (argument: string) => `
        list(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, r { xs = (h, r); int[h]; list[r]; xs } };
        pop(n: int, s: list)<decides>: list := if (n = 0) then { s } else { n > 0; pop[n - 1, s[1]] };
        get(s: any): any := if (r := pop[2, ${argument}]) then { r } else { 0 };
        (get((1, (2, (3, ())))), get((1, ())), get((1, (2, 3))))`;
      const runs = [source("list[s]"), source("s")].map((program) => {
        const proofs = proveProgram(program);
        expect(proofs.map(({ outcome }) => outcome.kind)).not.toContain("refused");
        return [false, true].map((isThorough) => runUntested(program, proofs, 60, isThorough));
      });
      for (const run of runs.flat()) expect(run).toMatchObject({ answers: ["((3, ()), 0, 0)"] });
      const [inside, outside] = runs.map(([asked, trusted]) => {
        if (asked === undefined || trusted === undefined) throw new Error("No runs.");
        return asked.steps / trusted.steps;
      });
      expect(inside).toBeGreaterThan(1.5);
      // Here the type rejects the last of the three, so that test has to stay.
      expect(outside).toBeGreaterThan(1);
    });
    it("knows which function a name means where a type is written", () => {
      const source = `
        mk(k: int) := ((x: int) => x);
        other(k: int) := ((x: int) => x + k);
        f(p: int where (mk := other)): mk(1) := p;
        f(5)`;
      same(source, ["6"]);
    });
    /** As if all functions were proved, for programs that the checker doesn't prove yet. */
    const withAllTaken = (source: string) => {
      const program = parse(source);
      const { status, answers } = new Machine(withoutTests(program, functionsIn(program))).run(
        9_000,
      );
      return { status, answers: answers.map(({ text }) => text) };
    };
    it("starts a function only once its argument has a value", () => {
      const head = "f(p: int): int := ({ p < 1; 20 } | { p >= 1; 30 });";
      expect(withAllTaken(`${head} y: int; r := f(y); y = (2 | 0); r`)).toEqual({
        status: "complete",
        answers: ["30", "20"],
      });
    });
    it("relies on two things that the checker refuses", () => {
      // A call of f may be given what its type refuses, if something next to it fails.
      const besideFailure = `
        nat(n: int)<decides> := { n >= 0; n };
        down(n: nat): int := if (n = 0) then { 0 } else { down(n - 1) };
        x := down(0 - 1); 1 = 2; x`;
      // A result with an unknown in it, which then counts as known.
      const withUnknown = "pair(p: int): any := exists u { (p, u) }; pair(1); 0";
      for (const source of [besideFailure, withUnknown])
        expect(proveProgram(source).some(({ outcome }) => outcome.kind !== "proved")).toBe(true);
    });
    it("tests no parameter again in a type if that could give several answers", () => {
      const source = `
        twice(x: int)<iterates> := (x | x);
        f(n: twice)<iterates>: type{u: int where u >= n} := n;
        all { f[1] }`;
      const { answers } = new Machine(withGuards(parse(source))).run(9_000);
      expect(answers.map(({ text }) => text)).toEqual(["(1, 1)"]);
    });
    it("tests no parameter again if its type means something else where it is written", () => {
      // Inside of mk, idt is not the function that gives back its argument.
      const source = `
        nat(n: int)<decides> := { n >= 0; n };
        idt(x: any) := x;
        half(x: int)<decides> := { x > 10; x - 10 };
        mk(idt: any) := ((x: int)<decides> => idt[x]);
        says(q: mk(half)) := ((u: int)<decides> => { u = q; u });
        f(n: int): any := if (t := says[n][5]) then { 1 } else { 0 };
        f(15)`;
      const { answers } = new Machine(withGuards(parse(source))).run(9_000);
      expect(answers.map(({ text }) => text)).toEqual(["1"]);
      const wrong = source.replace(": any := if", ": nat := if").replace("{ 1 }", "{ 0 - 1 }");
      const outcomes = new Map(
        proveProgram(wrong).map(({ name, outcome }) => [name, outcome.kind]),
      );
      expect(outcomes.get("f")).not.toBe("proved");
    });
    it("tells apart names that a program declares twice", () => {
      const source =
        "f(n: int): int := n * n; exists z { z = 3; f(n: int): int := n - 1; f(0 - 2) }";
      expect(withAllTaken(source)).toEqual({ status: "complete", answers: ["-3"] });
      same(source, ["-3"]);
    });
    it("lets a recursion go deeper than the Machine lets checks nest", { timeout: 60_000 }, () => {
      const source = `nat(n: int)<decides> := { n >= 0; n };
        count(n: nat): nat := if (n = 0) then { 0 } else { 1 + count(n - 1) };
        count(400)`;
      const { written, untested } = runs(source);
      expect(written).toEqual({ stopped: "nested too deep" });
      expect(untested).toEqual({ answers: ["400"] });
    });
    it("keeps all answers, and their order", () => {
      same(
        "pick(n: int)<iterates>: int := (n | n + 1 | n); f(n: int): tuple := all { pick[n] }; f(2)",
        ["(2, 3, 2)"],
      );
    });
    it("keeps what a later step needs", () => {
      const source = `
        pos(n: int)<decides> := { n > 0; n };
        f(n: pos, m: int where (k := m + n; k > 0)): int := { u := n + 1; if (v := u - 1; v > 1) then { v + k } else { u } };
        (f(1, 2), f(3, 2))`;
      same(source, ["(2, 8)"]);
    });
    it("leaves a name alone that hides a function", () => {
      const source = `
        g(n: int): int := n + 1;
        f(n: int): int := { h := g(n); exists g { g = (7, 8); g[0] + h } };
        f(1)`;
      same(source, ["9"]);
    });
    it("lets a call with an unknown argument find its value", () => {
      const source = `
        single(x: any)<decides> := { x = 1; x };
        f(n: single)<decides>: int := n;
        g(n: int)<decides>: int := exists x { f[x]; x + n };
        g[2]`;
      same(source, ["3"]);
    });
  });
});
