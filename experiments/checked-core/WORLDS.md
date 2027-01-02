# Checking whole programs

This layer checks ordinary funl programs, with no directions, measures
or facts written by the author. For each function it shows that every
call its parameters accept **ends**, **never gets stuck** and **has as
many answers as the function declares**. If it can't, it runs the function on
small arguments and shows a call that goes wrong, if it finds one. "Every
call" means every call with integers and tuples of them, and with characters too if the program
mentions any (see [below](#text)). A caller in the same
program that passes a function to an `any` parameter is checked for that
function.

```sh
npm run prove -- program.verse   # or - for standard input
```

```text
fact(n: int): int := if (n = 0) then { 1 } else { n * fact[n - 1] }

fact: not proved
  line 1: `fact[n - 1]`
  nothing was found that gets smaller at every recursive call
  when n is not 0 and 0 > n
  fact[-1] did not end in the time that it was given, but no call that was tried goes wrong
```

With `nat(x: int)<decides> := { x >= 0; x }` and `fact(n: nat)` it is proved.
"WRONG" is reserved for what a finished run on the Machine did: it got stuck
or gave another number of answers. A run that doesn't end may just be long.
Runs stop after 10,000 steps or two seconds (later for the program itself and where the core language has found a mistake), so the number of steps in that
message can differ between machines. What is proved can't.
"No call that was tried goes wrong" means just that: the function may
well be fine. The line is the first step that the checker couldn't show to go right,
and "when" is the case it was looking at. Both are found by trying, and only
help the reader.

**What "ends" leaves out.** The proof knows nothing of limits. The Machine gives up with an
error where searches nest more than 200 deep, which each `f(x)` adds to. So `down(5000)` is
proved to end, for `down(n: nat): nat := if (n = 0) then { 0 } else { down(n - 1) }`, and
gives an error in funl. A program can also be too slow to wait for.

And "proved" is only about what the types say. A function that always gives the wrong
number is proved if its type is `int`.

## The idea

There is one interpreter, [`interp`](worlds/Core.v). It has choice,
failure, `if`, `one`, `all`, `for`, and equations that wait until enough is
known. It doesn't know what a value is:

- run on **values**, it is the evaluator,
- run on **symbols**, it is the checker. It then asks questions such as
  "is `n` equal to 0?", and explores both answers when what it knows doesn't
  settle them. Each combination of answers is a **world**.

A call isn't entered if the function calls itself or has a declared range. It is taken by its
**promise**: what it needs, how many answers it gives, what is true of them, and what gets smaller. So
recursion ends the exploration instead of making it infinite, and a program is checked one function
at a time. A promise says more than what is declared: for
`min(a: int, b: int): int := if (a < b) then { a } else { b }` the checker also finds that the result
is at most a and at most b.

That can still be too little. So the search goes in **rounds**. What wasn't proved is tried again, now with
the calls in it run instead, then with the calls in those, at most three deep and only while the body
stays small, up to 800 steps. The largest proof that needed this so far had 682. A recursive call is never run
like that. What a type calls is always run, as a promise is too little to show that a type rejects something. Starting from the promises matters: with a function
of six alternatives run inside a recursive one, a program about water jugs had no answer after
8 minutes. Now it takes 8 seconds, and no call has to be run. To check `fact`:

| World   | What happens                        | To show                      |
| ------- | ----------------------------------- | ---------------------------- |
| `n = 0` | one answer, 1                       | 1 is an integer              |
| `n > 0` | `fact[n - 1]`, taken by its promise | `n - 1 >= 0` and `n - 1 < n` |
| `n < 0` | skipped, `nat` doesn't accept `n`   |                              |

[`approved_promises`](worlds/Approved.v) is the theorem: if the checker
approves a program, every promise holds. The call ends, isn't stuck, and gives
the promised number of answers with the promised facts. It uses no axioms, and
`coqchk` accepts it. The program that runs in `scripts/worlds/worlds.cjs`
is extracted from that same Coq code.

There is a second version, `quick.cjs`, in which places and counts are machine integers.
It is up to twice as fast and does all the searching. Nothing relies on it:
a function is only said to be proved after the first version has approved it. The one
exception is the parameter in a function such as `g(f: type{(:int) => :int})`: a stand-in for
`f` is taken at its word, and all the rest is approved. It is also taken to say the same each time
that it is called with the same arguments. Every function that the checker covers does, but one that
counts its calls in a reference doesn't, and then the program that passes it is not approved.

## Who has to be right

| Part                                                                              | Trusted | If it is wrong                            |
| --------------------------------------------------------------------------------- | ------- | ----------------------------------------- |
| Coq, extraction, js_of_ocaml                                                      | yes     | anything                                  |
| Translation from funl                                                             | **yes** | something is proved about another program |
| Joining relations that call each other (`groups.ts`), and printing (`explain.ts`) | yes     | the sentence says more than was proved    |
| Testing parameters once more in types (`guarded.ts`)                              | yes     | something is proved about another program |
| Writing a program without its vars (`vars.ts`)                                    | yes     | something is proved about another program |
| Whether a program has characters (`letters.ts`)                                   | yes     | calls with characters are left out        |
| Leaving out needless tests (`erase.ts`), for `--run` only                         | yes     | a run gives another answer                |
| Writing a proved program as JavaScript (`compile.ts`), for `--run` and `--js`     | yes     | a run gives another answer                |
| Reading a type as claims (`types.ts`), see below for functions as parameters      | no      | a function isn't proved                   |
| Guesses of facts and measures                                                     | no      | a function isn't proved                   |
| Search for useful consequences                                                    | no      | a function isn't proved                   |

The translation (`translate.ts`, `meaning.ts`, `loops.ts`) is the
weak link. It is tested, not proved: the proved functions run on both the
Machine and the Coq evaluator, and the answers and their order have to agree
with each other and with the promise. `scripts/worlds-corpus.ts` does this for the
guide and the catalogue, `scripts/worlds-fuzz.ts` for random programs. These
runs don't cover everything. A few small arguments are tried, a call that
the Machine doesn't finish is listed instead of compared, and functions with function
parameters are compared through their callers only.

The first version of this layer passed 33,000 such comparisons, and was still
wrong. A review by hand then found four kinds of programs that were "proved"
and went wrong on the Machine, and a second review a fifth. Three had one cause: the translation estimated what
is known at each point, and relied on it.

```text
all { exists i { x := xs[i]; i = (1 | 0); x } }     # (3, 4) for xs = (3, 4)
```

The Machine doesn't know `i` when it gets to `xs[i]`, so it tries every item in
order. The translation saw that `i` gets a value later and gave `(4, 3)`. Now an
estimate is never relied on. Where the translation takes something as known,
it adds a goal that asks for it, and the proved checker refuses if it isn't so.
Where it can't tell, the program isn't covered. The fuzzer now writes such
programs too. With `--types` it writes recursive types, and functions that take
their values apart, many with a mistake. In 160 programs of its first version
nothing that was proved went wrong. 107 functions were refused. For all but 4 of
them it found a call that goes wrong, of the function or of one that it calls. As
a test of the test, a bug was put into a copy of the translation (a type that changes its argument was taken for one that doesn't).
The fuzzer found it within 40 programs. That says little about other
bugs: a sixth review found one of nearly the same kind, that the fuzzer couldn't
write. A loop such as `for (k: kids) { tree[k] }` was taken to give `kids`
itself, because `tree` looked like a function that gives back its argument:

```text
t(v: any)<decides> := … if (v := 7) then { v } else { v }     # another v
```

What a function looks like is only a guess now. The loop is accepted if it is
proved that the function gives back its argument. The fuzzer writes such types
too.

### Types are run, not only read

To prove something of `f(x: nat)`, the checker needs to know what `nat` accepts, as
claims about x. `types.ts` reads those from the text of the type. For a long
time that was trusted, and most of the serious errors were in it: a type was said to
accept less than it does, so the function was proved for too few arguments.

Now two things are proved of every function:

1. for all that its types are **said to accept**, it does what it promises,
2. its types, run on their own, **reject everything else** and don't get stuck.

For the second, the function is also translated without its body, so that only the
types run. If too little is said to be accepted, some other argument gets past
them, and that proof fails. If too much is said, the first proof fails, or the
function also keeps its promise for the arguments that the types reject. Before a call is
called WRONG, the Machine runs the types on it, so a wrong reading can't
accuse a right function either.

A first version of this asked in 2 that the whole function gives no answer. A
review showed what that hides: `f(x: int): int := { x > 0; x }` gives no answer for 0,
which breaks its promise. If `int` were read as "an integer above 0", that would have
counted as rejecting 0.

This was tested by reading types wrongly on purpose: leaving out a claim, saying the
opposite, or adding one. `--misread` does this for random programs, and a test
does it for every claim of four small ones. Without the second proof this finds
false proofs quickly (37 of 287 functions), with it none so far.

This relies on two things. Where a function's types end and its body begins is taken
from the parser, as the Machine does. And if the types reject known arguments, a call
gives no answer, whatever the body is: the Machine lets a failure win over a step
that is stuck.

Two things are outside of this. Local functions have only the first proof,
and the checker shows for each call of one that its arguments are among those. The type
of a parameter that is a function, as in `f: type{(:int) => :int}`, can't be run on
all functions. It is still trusted, but only for what is printed about
the function on its own: each call with a known function is proved again for that
function.

The second proof cost nothing in the end: the same functions of the guide and the
examples are proved. It needed two changes, which also simplify other proofs:

- `for (x: xs) { int[x] }` was a loop on the index, so what it says could only be said
  of the items from there on. Now the body is a test of one item, and the loop
  gives an answer if each item passes. It gives back xs itself.
- A type that isn't read as claims about its parts was copied into the function.
  Now it is called.

The first of these brought a new error with it, which the same review found:
`for (x: xs; x = k) { x }` leaves items out, and was taken for a test. All tests and
random programs had passed. Whether a loop is a test is still
decided by its form, but it isn't relied on now. The checker has to show that the condition
leaves nothing out and that the body gives back the item.

Since a reading isn't relied on, it can also be incomplete. The condition in
`f(xs: tuple, hi: nat where hi <= length[xs])` calls a function, so it is no claim that the
checker knows. Then all that is asked of the arguments becomes a type of its own,
"f's conditions". The checker runs it where it matters: to prove f, and where f is called.
This is not done for local functions, for functions that take functions, or for a condition
that calls f itself.

### What the tests can notice

Many random runs without a problem say little if the tests can't notice one. So 23
safeguards of the translation were removed, one at a time. **The random programs
noticed none of that, and the unit tests noticed 8.** There were two blind spots in
the comparison with the Machine:

- It skipped each call that the proof says isn't accepted. If a type is read too
  narrowly, a function is proved for fewer arguments than its types accept, and
  that was never looked at. An earlier hole was of this kind. Now the Machine must
  give no answer for such a call, and must not get stuck.
- The values it tried for types such as `vec[int, n]` were no vectors, as it gave
  the type its arguments in the wrong order.

Both are fixed, and all that was proved before still agrees. Each of 15 safeguards
now has a small program in `worlds.test.ts` that goes wrong without it. Without
three others the checker only accepts less, and a test shows that for two. Three
back each other up: a test notices when two of them are gone. The last two can't be
reached, as far as a reviewer and I can see.

`--tests` and `--values` are new kinds of random programs: types that are only a
test, and types that depend on a value. They find a few of the removed safeguards
and miss most. **So what the tests show is mainly what a person thought of.** What
is proved in Coq doesn't depend on them, but the translation does.

## Beyond first-order functions

The core has relations and nothing else. Four things turn into more of
them, when a call needs them:

- **Loops.** A `for`, or a range such as `i: int` that is found by `xs[i]`,
  becomes a recursive relation over the tuple.
- **Functions given to recursive functions.** `fold[f, …]` gets a version of
  `fold` for that `f`. If `f` mentions local values, they become more arguments.
- **Functions made while another one runs**, if they call themselves. A local
  `go` in `reverse` becomes the relation `reverse/go`, with the values it
  mentions as more arguments.
- **Functions run backwards.** `(1, 2) = app[a, b]` calls `app` with a known
  result and unknown arguments, which is a relation of its own with its own
  promise, `app` from its result.

The last one leans on a departure that funl had already. In Verse,
`exists a, b { … = app[a, b] }` may search forever, since a choice is taken
before later equations are looked at. The Machine tries later equations
[before it takes a choice](../../docs/feature-map.md), but it doesn't go back to
comparisons that are already waiting:

```text
down(k: int): int := (k <= 0; 0) | (k > 0; down[k - 1])
f(n: int): int := { r := down[y]; y := n - 1; r }     # runs forever
```

Nor does it look into function calls, so `r := app[a, b]; r = ident[w]` runs
forever as well, though `r = w` doesn't. The translation therefore assumes as little as
it can. Later equations count only if they compare or build tuples directly and come
before any other call. Even then the function has to end with its comparisons
left out, by the shape of tuples alone, and must not call itself without making a
choice. The first is proved. **That this is enough for the Machine to end is an
argument about the Machine, not a theorem**, and it says nothing about Verse.
Two of the errors found in review were in this argument, so it is
the first place to look for another.

## A type is a function

In Verse a type is any function. `x: list` says that `list[x]` has an answer.
So a type may call itself, and the checker has to reason about it as about any
other recursive function:

```text
sorted(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, t {
  xs = (h, t); int[h]; sorted[t];
  if (t = ()) then { xs } else { h <= int[t[0]]; xs } } };
sort(xs: ints): sorted := …      # insertion sort, proved to give a sorted list
```

For each function of the program that can be a type there is a new fact,
"`sorted` accepts `v`". By definition it is true of the values for which the
function has an answer, so nothing has to be assumed about it. It is used in
three ways:

- A promise may **need** it (`xs: ints`) or **give** it (`: sorted`).
- The function itself gets two more promises. On what it accepts it has one
  answer, on the rest none.
- When a run would be refused, the checker **unfolds** such a fact: it runs the
  type's body on the value. Where that ends otherwise than the fact says, the
  world is impossible. Where the body asks a question, both answers are tried.
  So `sorted` accepts `(h, t)` turns into `h` is an integer, `sorted` accepts
  `t`, and `h <= t[0]` unless `t` is `()`.

Unfolding has to stop, as the tail of a list has a tail. Only facts about
values at most one or two tuples deep are unfolded, and at most 12 at a time.
What is said of every item of a tuple is said of the items that a run mentions.
These limits are guesses. They decide what is proved, not what is true.

In the same way the checker **looks at each item** of a tuple whose length is known and
at most 10, when an index into it isn't known: for `b[i]` in a board of 9 cells it takes
one case for each value of `i`. And what is known of each of its items is known of
every item, so `{ for (x: b) { x > 0 }; b }` gives a board again. The two rules don't meet
everywhere: a loop over a board that must not fail, "not every cell is 0", and boards
inside of boards are often not proved. Any question may be asked before a run is refused, so
the cases don't have to be trusted. The rule about every item is proved.

A type may also ask something of every item, as in `for (k: kids) { rose[k] }`.
That is a relation of its own: it has one answer, the tuple, if the type has an
answer for each item. That the tuple is what the loop gives is up to
`loops.ts`, which asks for a proof that the type gives back its argument. So a node can have a list of children, and
`(v + 1, for (k: kids) { bump[k] })` is proved to be such a node again.

A function can also **make** types. It isn't a relation itself, but each type
that it makes for known functions is one:

```text
list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else {
  exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
append(xs: list[nat], ys: list[nat]): list[nat] := …

list: not covered (it gives a function, which is checked where it is used)
list<nat>: proved to end without getting stuck
append: proved to end without getting stuck
  accepts: list<nat> accepts xs; list<nat> accepts ys
  gives: one answer; list<nat> accepts the result; …
```

`list[list[int]]` and `pair[int, tuple]` work in the same way. Inside the body,
`list[t]` is recognised as the type that is being checked, since it is the same
text about the same functions.

The argument may also be a value. Then it is one more input of the relation:

```text
vec(t: any, n: int) := ((xs: any)<decides> => { if (xs = ()) then { n = 0; xs } else {
  n > 0; exists h, r { xs = (h, r); t[h]; vec[t, n - 1][r]; xs } } });
zip(n: int, xs: vec[int, n], ys: vec[int, n]): vec[int, n] := …
total(m: int, n: int, xs: vec[vec[int, n], m]): int := …     # an m by n matrix

vec<n, int>: proved to end without getting stuck
  gives: at most one answer; the result = xs; …
```

For a type such as `vec[int, n]` the claim also says what `vec` asks of n itself,
here that it is an integer. A first version left that out, as the function's body
checks it anyway. That was wrong: in `if (upto[n][x]) then { fail } else { x }`
the claim is negated, and x is also accepted if `upto[n]` is no type at all. A
review found a function that was "proved" and gets stuck for such an x.

As a type `vec<n, int>` has to end for any n, also for a tuple. So the relation
has no answer unless the values that it computes with or compares are integers.
On the Machine it would get stuck there, so each call has to prove that they are.

The checker doesn't find facts that need an induction of their own. That is why
`vec` says `n > 0`, though no list has a negative length. In the same way it
doesn't know that a `list[upto[n]]` is a `list[upto[n + 1]]`. But a function can
show that, as it is proved by induction itself:

```text
more(n: int, xs: list[upto[n]]): list[upto[n + 1]] :=
  if (xs = ()) then { () } else { exists h, r { xs = (h, r); (h, more[n, r]) } };
down(n: int)<decides>: list[upto[n]] :=
  { n >= 0; if (n = 0) then { () } else { (n, more[n - 1, down[n - 1]]) } };
```

For a tuple no such function is needed: if every item is at most n, the checker
sees that every item is at most n + 1, by looking at one arbitrary item.

`more` gives back what it gets, so this has a price when the program runs. The
types can also say that something is in order: a search tree with bounds,
`bst[lo, hi]`, whose items `flat` puts into a list `up[lo, hi]` that rises.

A type that needs ever more types, such as
`bad(t)` with `bad[bad[t]]` in it, is not covered.

Limits:

- A function can be such a type if it has at most one answer and ends for every
  value. Verse doesn't ask for the second, but a type that doesn't end says
  nothing that could be checked.
- A type may get stuck on a value instead of failing: `pos(x: any)<decides> := x > 0`
  does for a tuple. As on the Machine, that counts against `f(x: pos)` too.
- If a type changes its argument, as `next(x: int) := x + 1` does, then
  `f(x: next)` gets the changed value, as in Verse.
- A result type that depends on the arguments has to be a function of the result
  only: `upto[n]`, or `((r: any)<decides> => { sorted_from[low, r]; r })`.
- What is proved is what the type says. That `sort` gives back the same numbers
  is not in `sorted`. It can be said, though: see below.

## Saying what a function has to do

A type can run any function of the program, also a recursive one. So it can say what
the result has to do with the arguments, and no syntax is needed for that:

```text
often(k: int, xs: ints): int :=                          # how often k is in xs
  if (xs = ()) then { 0 } else { often(k, xs[1]) + (if (xs[0] = k) then { 1 } else { 0 }) };
same(k: any, xs: any) :=
  ((ys: ints)<decides> => { int[k]; ints[xs]; often(k, ys) = often(k, xs); ys });

insert(k: int, x: int, xs: ints): same(k, (x, xs)) :=
  if (xs = ()) then { (x, ()) } else {
    if (x <= xs[0]) then { (x, xs) } else { (xs[0], insert(k, x, xs[1])) } };
sort(k: int, xs: ints): same(k, xs) :=
  if (xs = ()) then { xs } else { insert(k, xs[0], sort(k, xs[1])) };
```

This says that sorting loses no number and invents none. "For every k" is a parameter
that the function only hands on. If `insert` drops a number that is there already, the answer is
`insert: WRONG: insert[0, 0, (0, (0, ()))] gets stuck`.

Three things can be said in this way:

- **What comes out**, as above, or that a list keeps its sum when it is reversed.
- **Why it ends.** With `fewer(xs)`, "a list with fewer zeros than xs", as the result type of the function
  that takes a place, and a parameter `n: left_in(seen)` for how many are left, a graph search is proved
  to end, because its places run out. Nothing can guess that, and the ninth newcomer's `open` failed for it.
- **A lemma**: a function whose type says something of several calls, and whose result nobody needs. Its proof
  is its own recursion.

The checker needed one general rule for this. When a proof is stuck, it already ran the body of a type on
values that are said to be accepted. Now it does the same with a call of an earlier function: if the call is known to have
an answer, then the body gave it. First it looks into calls whose arguments are values that the function itself has, then also into those
that are up to four steps away from these.

Looking into calls makes many more cases. So it comes last, with a limit on their number, and only where a type of the function, or of one that it calls,
says something about other values, as `fewer(xs)` does, or runs an ordinary function. That makes a difference that an author can see: `len((0, xs)) > len(xs)` in a body is proved only if there is such a type. In
return, programs without them are searched as before, and as fast.

A function that speaks of itself in its own type isn't covered: the type has to come from earlier functions. That also
rules out that a lemma is used to prove itself, other than by recursion on something smaller.

**What helps a proof**, as the twelfth newcomer found out the hard way:

- Write a function that a property is about as a recursion on the rest of the list, `rest(xs: tuple) := all { i: int; i > 0; xs[i] }`, and not as a `for`. Every proof about lists that they got needed this.
- If a loop ends because of something that has to be computed, give it along as a parameter whose type says what it is: `n: size_of(ns)`.
- If a property is true because it is true for the rest, call the lemma for the rest. One lemma for each case is often proved where one for all isn't.
- If a new value is built from the result of a recursive call, say in the type how its first item follows from the arguments. An order that is kept usually needs it.
- Put a `where` in parentheses: `(x: int where x > 0), y: int`, and each of its conditions too, `((a = ()) | (b < c))`. Without them, `where` takes in the parameters that follow.
- All functions share the time. To work on one, leave out what doesn't matter for it, or give more seconds: `npm run prove -- FILE 900`.
- The case that is shown is where the search stopped. It may be an easy one, such as the empty list, and what is missing is elsewhere.

**Equations.** Equal arguments give equal results, so with m = n + 1, `tri(m - 1)` is `tri(n)`. In a world, all values that are
known to be equal are written as the simplest of them ([`Equal.v`](worlds/Equal.v)), and the same call is then only one call. Two
earlier attempts were each too slow, and I wrote here that search was the obstacle. It was, but it could be
repaired: when a world is refused or closed, the checker now notes **which of its answers mattered** and skips the other half of each question
that didn't. All of that is proved.

**All items but the first.** `all { i: int; i > 0; xs[i] }` is how a flat list is taken apart. For the checker it was any loop, of which
it knew only facts about every item. Now it is a value, "the rest of xs", whose items are those of xs, moved by one. So
`total(rest(xs))` in a body and in a type are the same call. Recognising the loop (`restOf` in [`loops.ts`](../../scripts/worlds/loops.ts)) is part of the translation, so it is trusted and tested, not proved.

## Departures

- A declared range hides nothing. With `inc(x: int): int := x + 1`, Verse knows
  only that `inc(x)` is an integer. Here `inc(x) > x` is known as well, so
  `f(x: int)<succeeds> := inc(x) > x` is accepted and Verse rejects it.
- Nor does a declared effect always, unless the function is recursive. A call of
  `half(n: int)<decides>: int := { n > 0; n }` that can't fail, as n is positive there, is accepted
  where one answer is needed. Verse rejects it, as `half` is declared to be able to fail.
- Ending is part of what is checked. Verse, and funl's `verify`, accept
  `fact(n: int)`. A generator that never ends on purpose, such as `from` in the
  language guide, is not proved.
- An index that gets its value after `xs[i]` makes a program "not covered" in
  some cases where Verse has a meaning for it.
- Functions that call each other or themselves are proved from their
  promises. Verse verifies a function by running it.

## What it covers

| Programs                    | Functions | Proved here | Proved by `verify` |
| --------------------------- | --------- | ----------- | ------------------ |
| 31 ordinary programs        | 54        | 54          | 13                 |
| The guide and the catalogue | 124       | 95          | 83                 |

The [ordinary programs](../../scripts/worlds/examples.ts) include quicksort,
merge, gcd, Ackermann, permutations, primes, trees, digits and folds. They
were used to develop the checker, and gaps they showed were closed, so 54 of 54 is
no estimate for other programs. For that, 25 more were written and run once:
**32 of their 35 functions were proved at the first try**. One of the others was wrong (`transpose`
fails on `(1,)`), and two were right: `log`, which is proved now, and `bubble`.
The same person wrote the programs and the checker, so this is still a kind estimate.

Programs with types of their own were tested the same way. 17 programs guided the
work (lists, expression trees, search trees, JSON, statements that contain
expressions). Then 12 more were written, among them lambda terms, a heap, a
file system, matrices and a zipper. At the first run **36 of their 39 functions
were proved, and the other three are wrong**. One of those was a surprise: a
test for regular expressions, `(nullable[a] | nullable[b])`, gives two answers
if both sides are nullable, though it is declared to give one at most. The same
warning applies: one person wrote both.

Local functions and types that are made came after that, with 46 more programs
in `examples.ts`, and 29 more for types that depend on values. They were used to
find and close gaps, so they are tests and no estimate.

After that 12 programs with such types were written, for vectors, dictionaries,
search trees, digits and a stack. **At the first run 11 of them were proved
completely**, one after a name in it was changed that is a reserved word. The last
one joins two vectors. For that the checker had to see that `vec[int, n]` is
`vec[int, m + n]` if m is 0. Now it does. The same warning applies again.

A better estimate comes from a reviewer, who didn't write the checker but had
tried to break it for nine rounds. They wrote 10 ordinary programs in their own
style, with loops over indices, accumulators and plain tuples, before they ran the
checker on them. **At the first run 6 of the 10 were proved completely.** The other
four:

- Three have a real mistake, which the checker showed with a call that gets stuck
  on the Machine: `m: tuple` allows a matrix with a number as a row, for example.
  With small changes, in up to three places, two of them are proved.
- The third of these is a selection sort. Its `remove[xs, m]` gives back xs if m
  isn't in it, so the sort only ends because `smallest` gives an item of xs. The
  checker doesn't see that. With a `remove` that fails if there is nothing to remove,
  selection sort is proved.
- One calls a function that is declared `<decides>` but never fails for that call,
  where an answer is promised. The Verse language refuses that as well: the effect
  that is declared is all that a caller may know. The calculus has no declared
  effects, and there the program just runs.

### A newcomer

The hardest test so far: an agent that knew neither the checker nor its code wrote
eight programs of about 30 lines, only from the language guide. They are an
inventory, scoped expressions, a compiler to a stack machine, heapsort, matrices, binary
search, reachability in a graph, and dates. **At the first run 64 of their 81 functions were
proved**, and three of the programs completely. The rest could be repaired,
mostly by saying more in a type. One function was given up: inserting into a sorted tuple.

The verdict was that the proving was better than expected and the rest was not good enough:
messages without a place, up to 18 minutes for a failure, and too few calls that
show an error. This was changed after that:

| Then                                                       | Now                                               |
| ---------------------------------------------------------- | ------------------------------------------------- |
| 64 of 81 functions proved                                  | 69 of 81                                          |
| "a part that has to give one answer may give none"         | the line, the step, and the case                  |
| up to 1,083 s for a program (matrices)                     | up to 92 s, most take 7 to 30                     |
| the one real mistake was refused without a call to show it | `ship[((1, 1, 1), (1, 0, 1)), (1, 1)] gets stuck` |
| of 8 mistakes put in later, 3 without such a call          | all 3 have one                                    |

"Now" is no estimate, as the checker was changed for these very programs. The first
number is. What is left of the 81: a stock that needs an argument about sums, the real mistake,
a search in a graph that needs an argument about the nodes that are left, and
an insertion into a sorted tuple. Two functions fail as `drain` calls `pop`, which is
declared `<decides>`, where it can't fail. Four belong to a binary search, whose
`half(n)` only says that it is at most n. With `r + r <= n` in its type three of the four
are proved.

Three things matter more than the number:

- "Proved" says that a function keeps to its types and ends. Two mistakes were
  put in that the types don't mention, leap years that are wrong by a month for example,
  and both programs were proved.
- What works well is lists built from pairs, with types that depend on values. Loops
  over plain tuples can't be proved to keep an order: neither
  `for (x: xs; x <= k) { x }` nor `for (x: xs) { x + 1 }` is shown to give an ascending tuple.
  That would need facts about two items at once, with an induction of their own. The same
  programs over lists such as `sorted[low]` are proved in 2 seconds.
- When a function is wrong or unclear, the checker takes longest, and that is when one waits.

### A second newcomer

The checker was changed for the first newcomer's programs, so another agent, that also knew
nothing of it, wrote eight others: a bank, run lengths, intervals, tic-tac-toe, change for an
amount, a queue, types for lambda terms, and the layout of a paragraph. **At the first run 42 of
their 59 functions were proved (71%), and 56 after repairs (95%).** The first newcomer had
79% at the first run. (I took that for the expectation at the time. The fourth newcomer showed that it isn't.)

- One real mistake was found: `fill[0, (), 0, 0, 0]`, a paragraph of width 0.
- Of 10 mistakes that they put in, 6 were shown with a call that goes wrong and 1 was not
  proved. **3 were still proved**: the types say nothing about them. In one of those a `<decides>`
  function always fails, which its declaration allows.
- 725 random calls of 29 proved functions went as promised.

They would use it for lists and tuples with invariants, but not for data with a few
possible states, and not while editing, as an answer takes 1 to 37 seconds.

Their complaints had a few general causes, which were removed:

| Cause                                                                      | Now                                                     |
| -------------------------------------------------------------------------- | ------------------------------------------------------- |
| an item of a short tuple at an unknown index was any value                 | each item is looked at                                  |
| `min(a, b): int` told a caller nothing but "an integer"                    | it runs at its call                                     |
| a declared range wasn't covered if a parameter has alternatives            | it is, if the range is the same for all of them         |
| a type that tests a part that it takes out was misread, and nothing proved | it is read or run as it is                              |
| the line that was named had nothing to do with the call that was shown     | the checker is asked again, about that call alone       |
| "outside its declared range"                                               | the step of the type that fails, and the case it was in |
| "nothing gets smaller", at a call where something does                     | names the call that is left with the best measure       |
| no word about a `<decides>` function that never has an answer              | "gives: no answer", or how many calls had none          |

With this the queue and tic-tac-toe are proved completely but for one function,
`game`. It ends because the board fills up, which is a count of empty cells that nobody
guesses. The price is time: tic-tac-toe takes two to three minutes, and took seconds when
most of it wasn't covered. As before, the first number is the estimate, not this one.

### A third newcomer

The numbers "at the end" above are for programs that the checker was changed for. To see whether that
helps others, a third agent wrote eight more programs: fractions, a search tree, polynomials,
queens, a robot on a grid, blackjack, digits, and an elevator. **At the first run 66 of their 88
functions were proved (75%)**, 8 were not, 2 were not covered, and the 12 of the robot had no
answer within 10 minutes. (All 12 are proved after 11.) At the end all 90 functions were proved,
with at most 4 repairs for a program.

So three newcomers got 79%, 71% and 75% at the first run. **The changes in between closed the gaps that
were seen, and didn't visibly move that number**, as far as three small samples can show. What a new
program needs is usually something new.

- All 8 that weren't proved are right. Most needed a stronger type: `gcd` that says `g <= a`, or
  `split` that says `10 * q + r = n`.
- Of 10 mistakes that they put in, 5 were shown with a call that goes wrong, 2 were not proved, and
  3 were still proved, as the types don't mention them. All calls shown as WRONG were wrong.
- 2,060 random calls of 103 proved functions went as promised.

They would run it after each function they write, for missing cases, ranges that are off by one, and
endless recursion. They wouldn't take it for evidence that a result is right unless the type says it, and
would avoid it for states of several numbers with many branches (23 seconds to 11 minutes)
and for generic arrays such as `array(int)` of the guide, which often fail with an unclear message.
What they missed most is the _fact_ that is missing, where the message only names the step.

After that two things were changed: long runs show how far they are, and a call that takes many steps
"did not end in the time that it was given", as it may just be long.

### A fourth newcomer

Then I wrote down a prediction before the next agent began: 70 to 80% proved, at most a quarter of the causes
the checker's own fault, no answer later than 2 minutes. **All three were wrong.** Of 87 functions
in eight programs (an auction, a cellular automaton, ballots, bowling, water jugs, a melody, a hanging mobile and
traffic lights) **49 were proved at the first run (56%)**, 11 were not, 15 were not covered, and the 12 of the
jugs had no answer in 10 minutes. No function had a mistake, and few types said too little. Nearly every cause
was a gap in the checker, in ordinary ways to write funl:

| What the programs do                                      | Why it failed                                        | Now                                            |
| --------------------------------------------------------- | ---------------------------------------------------- | ---------------------------------------------- |
| a type such as `for (x: xs) { pair[x] }`                  | the item is built again as `(a, b)`                  | the parts are compared                         |
| `bit(b := (0 \| 1)) := b`                                 | it promises an answer, and as a type may have none   | it has a promise for each of the two           |
| `one { moves[s, n] }` with a declared range               | nothing was guessed about the search                 | what it calls and what is declared are guesses |
| a type of a type of a type, `rule`, `row`, `bit`          | a function didn't say that its result is a `row`     | it is a guess, which is proved                 |
| `if (i > 9) then … else { up(i + 2) }`                    | only distances between arguments were tried          | also the distance to a number in the program   |
| `((a, b), (b, a))[i]`                                     | an equation of tuples said nothing about their parts | it does, in the proved part                    |
| a function of six alternatives, called by a recursive one | it was run inside, 500 s and more                    | it is taken by its promise first, 8 s          |

These are general rules. None of them is about one program. With them 85 of the 87 are proved as they were
first written. The two others are a type with too many alternatives, and a traffic light that turns red after
going round its phases, which no number shows.

What was learnt from it helped the older programs too. As they were first written, this many functions of all
newcomers are proved now:

| Newcomer | First run      | Now            | What is left                                                                                                                                                        |
| -------- | -------------- | -------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 1        | 64 of 81 (79%) | 74 of 81 (91%) | a mistake; an argument about sums; a difference that isn't negative; an insertion that keeps the order; a search in a graph, which ends as fewer nodes are left (3) |
| 2        | 42 of 59 (71%) | 51 of 59 (86%) | a mistake (2); strings (3); an insertion that keeps the order (2); a game that ends as the board fills up                                                           |
| 3        | 66 of 88 (75%) | 86 of 88 (98%) | the digits of a number add up to less than it; a recursive function that is declared `<decides>` and has to give an answer, which Verse rejects as well             |
| 4        | 49 of 87 (56%) | 85 of 87 (98%) | see above                                                                                                                                                           |

The numbers under "Now" are no estimate, as the checker was changed after it had failed on these programs. But the
last column says something about where the limit is: what is left are mistakes, what isn't covered, and
arguments that a person would have to make as well. A tool like Dafny asks the programmer for those, and
here there is no way yet to write them but in a type.

It also showed what a measurement is worth. I had found that running every call proves nothing more, and
wrote that down. That was so for the examples, and while something else was in the way. With these
programs it was wrong.

### A fifth newcomer

Before the fifth agent began I predicted 65 to 80%, and wrote that less than 65% would mean that the changes only
fitted the programs that I had seen. Their eight programs are a cinema, a knapsack, a map to colour, an org
chart, a payroll, primes, rainfall and a sudoku. **At the first run 61 of 101 functions and types were proved (60%).**
21 were not, 5 were not covered, and the 14 of the sudoku had no answer in 10 minutes. So the prediction was wrong
again, and by my own rule the changes for the fourth newcomer didn't help a new one visibly.

They looked for the cause of each failure. None was a mistake in a program. 18 of the 26 come from the first two rows,
which are gaps in the checker:

| What the programs do                                                         | Why it failed                                        | Now                                               |
| ---------------------------------------------------------------------------- | ---------------------------------------------------- | ------------------------------------------------- |
| a list of a type that is a choice, `list(colour)`, or a list of lists        | a type that a type calls was opaque where it was run | it is run, up to three deep                       |
| a recursive type such as `tree(value: int, kids: tuple)`, used for one value | types with several parameters weren't taken apart    | they are                                          |
| `c: colour` that tries each colour, and then a test                          | nothing is known of `c` when it is tried             | the type is run there                             |
| rows of numbers that are at most 4                                           | no guess had a bound that only a type mentions       | what a type says of one value is tried for others |
| two parameters `r: index, c: index`, each one of four                        | 16 cases, and more than 8 are refused                | "`index` accepts it" is what is known             |

The other failures needed a fact that the program states nowhere, such as how a tax compares with the income.

What they found out by using it:

- 12 mistakes were put in. 6 were shown with a call that goes wrong, 3 were not proved and **3 were still proved**, as no
  type mentions them: a drought that is counted wrong, a test for primes that accepts 4, and a colouring
  that ignores the neighbours.
- 2,280 random calls went as promised. Of about 4,800 facts that were checked one was false as it was printed:
  "the result[0] is an integer" for a result that may be empty. Such facts are left out now.
- All 102 functions of the repaired programs were proved, after at most 22 changed lines each. In three programs the
  repair was a _weaker_ type. That is a danger: it is the easiest way to get "proved".

A guide program that these changes broke showed one more: `for (x: xs) { even[x] }`, where `even` ends as its
number gets smaller, was refused because that number is no bound for the whole tuple. For a function that is already
known to end nobody needs to know. This was changed in the proved part.

They would use it for integers, flat lists and recursion over an index, and for its WRONG reports. They
wouldn't take "proved" for evidence that a program is right.

A search now stops after 300 seconds, or as many as one says, and reports what it has. Before, one slow function
took the results of all others with it.

### A sixth newcomer, and a control

Two first runs of 56% and 60% raised a doubt: did each repair only fit the programs that had asked for it? A
first run can't tell, as newcomers' programs differ in difficulty. So this time I wrote down before the start what
would count as an answer. The older versions of the checker would run on the same unseen programs, and if the last
version were at most 3 points better than the one before it, the changes had only fitted what I had seen.

The eight programs are tennis scores, rectangles, Huffman codes, the towers of Hanoi, recipes, a merge sort, a playlist
and dice. Every version had 900 seconds or more for each:

| Version of the checker from before | newcomer 1 | 2 and 3  | 4        | 5        | 6            |
| ---------------------------------- | ---------- | -------- | -------- | -------- | ------------ |
| functions and types proved, of 112 | 25 (22%)   | 36 (32%) | 37 (33%) | 43 (38%) | **67 (60%)** |

So the changes do help programs that nobody had seen, and what the fifth newcomer showed helped most. These programs are
also harder: the version that proved 60% of the fifth newcomer's functions proves 38% of these.

The other predictions fared badly. The newcomer's own first run, stopped after 300 seconds each, gave **69 of 112 (62%)**, just below
the 62 to 78% that I had expected. And I had said that fewer than half of the failures would be gaps in the checker, but
most were. One of the 43 hid a real mistake: `decode` never ends for a tree that is one leaf.

| What the programs do                                                      | Why it failed                                                                  | Now                                             |
| ------------------------------------------------------------------------- | ------------------------------------------------------------------------------ | ----------------------------------------------- |
| a record with a list of records, `recipe(serves: nat, items: list(item))` | nothing was guessed about the items of `r[1]`, only about those of a parameter | it is (13 functions)                            |
| five dice, each `(1 \| 2 \| 3 \| 4 \| 5 \| 6)`                            | a value was looked at once for each side, 6 \* 6 \* 6 \* 6 \* 6 times          | "`die` accepts it" is used first (11 functions) |
| `for (j: xs) { j[1] <= i[1] }`, where i is an item too                    | what is said of every item wasn't tried for a single one                       | it is                                           |
| a list of lists, or of records, as a result                               | what a loop may need was only guessed from the parameters                      | also from the declared range                    |
| a type that rejects a pair of equal pegs                                  | a vague promise, "it may answer", hid the exact one, "it never does for these" | the exact ones come first                       |
| the tail of a sorted tuple is sorted                                      | it needs an induction over how the places of two tuples correspond             | **not proved** (9 functions)                    |

With these repairs 96 of the 112 are proved as they were first written. What is left are the nine about order, two for
which there isn't enough time, `readOne`, which has too many cases for the checker, with `decode` after it, and three that need a
fact that the program doesn't state.

What the newcomer found out by using it:

- Two crashes, one of them with a program of three lines. Each lost the report about every other function. Both are fixed, and a proof that
  the check at the end doesn't confirm is now reported like any other gap, not as a crash.
- 3,205 random calls went as promised, and none of 16,873 printed facts was false. All WRONG reports about functions were right.
- 12 mistakes were put in. 6 were shown with a call that goes wrong, 1 was not proved, and **5 were still proved**: no type mentions that a
  merge sort may lose items.
- Most of the time went into bending programs into shapes that the checker likes, not into mistakes.

A stopped search isn't reproducible: what is found in 300 seconds depends on the machine. Each function now gets at most a third of
the time that is left, so that a slow one leaves some for the others. The final check has no such limit, and what it approves is proved
anywhere.

### A seventh newcomer

I ran the same test again, with the same rule: at most 3 points more than the version before, on programs that nobody had seen, would mean
that repairing what a newcomer hits has levelled off. The programs are about parking, a binary adder, trains, a family, mastermind, nim,
a cipher and a hike. The version from before the sixth newcomer's repairs proved 44 of the 99 functions and types, and the version
after them **52 of 99**. So there was still something to gain. All of the gain was in one program, and I had expected 60 to 80%, so the first
runs were not getting better: 79, 71, 75, 56, 60, 62 and now 52%. The programs that newcomers write differ more than the versions of the
checker do.

Two of the eight programs gave no answer in ten minutes. The newcomer made each failure as small as possible, which gave ten
programs of three to six lines. All ten are proved now:

| What the programs do                                                             | Why it failed                                                                               | Now                                               |
| -------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------- | ------------------------------------------------- |
| eight people, `(1 \| 2 \| … \| 8)`, and `all { c: person; parentOf[c] = p; c }`  | each person may be in the list or not, and all 512 ways through three choices were followed | with many, only what is so of each answer is said |
| `if (xs[i]) then { 1 + size(xs, i + 1) } else { 0 }`                             | that it counts what is left of xs is only so for an i that is not past the end              | such a function has two promises, one for these i |
| `ws := all { gen[n] }; for (w: ws) { w[0] }`                                     | the loop wasn't told what `gen` gives                                                       | it is                                             |
| `t: table; t[0]`, with a table of pairs                                          | the loop wasn't told what is in the table                                                   | it is                                             |
| a list of items, for a type with a declared range, `item(k: int, n: int): tuple` | that the test gives back the item wasn't seen through the range                             | it is                                             |
| two functions on two numbers that call each other                                | each was tried with another measure                                                         | the same one is tried for both first              |

The two silent programs had two more causes, and neither had to do with what can be proved. One was a loop in the translation that took
exponential time. The other was the check at the end, which approved everything that a function calls once more for each of its cases. Now a
relation is approved once, and a program that needed more than ten minutes takes three.

Of the first versions **83 of 99** are proved now. That number is no estimate, as I have seen the programs. What it does show is what is left:
8 of the other 16 are real mistakes, each shown with a call that goes wrong, such as a list that is declared as any `tuple`. The other 8 need a
fact that nobody would expect a checker to find ("the timetable is finite, so a journey ends"), call one of those, or take too long.

What the newcomer found out by using it:

- 7 of the 8 programs could be repaired until all was proved, in 33 runs of the checker. Of 31 changes about 20 were made only to suit the checker, and
  one corrected a mistake that the newcomer had missed.
- 2,764 random calls went as promised, none of 16,447 printed facts was false, and all 21 calls that were reported WRONG went wrong.
- 12 mistakes were put in. 7 were shown with a call, 1 was not proved, and **4 were still proved**, as no type mentions them.
- **A program was proved, and had no answer.** A wrong equation made everything fail, and what always fails goes never wrong. That is true and
  misleading, so such a function is now reported as "proved …, BUT IT NEVER HAS AN ANSWER", and the program likewise.

### An eighth newcomer

The same test and the same rule again, for programs about a knight's moves, dominoes, a thermostat, a football league, a library, a roster, pixel images and
regular expressions. The newcomer's first run with the new version proved **86 of 97** functions and types, 89%. I had written down that I expected 60 to 80%, so
I was wrong again, in the other direction this time. The version from before the repairs proved 81 of the same 97. So
these programs were easier for the checker than those of the seventh, and only 5 points are due to the repairs: just more than the 3 that would have meant that this has
levelled off. Those 5 points are +7 in the roster and −2 in the images.

**The −2 is something that I had broken.** `count` adds 1 to a number that isn't negative, and the checker failed to see that the sum isn't negative either. Better rules had
given it so many facts about products that it gave up before it came to the two that matter. In a program of the fifth newcomer
something else was lost in the same way. Both are proved again, not with a higher limit, but by looking first at the facts that are only about what is asked, and
by not repeating for `x` what is said of `t[0]` if they are equal. My own tests had not noticed either.

Of the 11 that weren't proved none was wrong. 2 causes were types that say too little, such as `reverse(xs: tuple): tuple` for a list of
greys. The others were gaps, and are closed: loops within loops over numbers in a range, a function type with a name of its own, and a loop in rounds,
each of which moves on through a text. So a matcher for regular expressions that backtracks is proved now, with a type that says only that a match ends
between its start and the end of the text.

The random calls (4,192, and 23,541 printed facts) showed nothing false. Of 12 mistakes that were put in, 3 were shown with a call and 3 were only
"not proved". For two of those three a failing call exists, which the newcomer found by hand. Their wish was that _not proved_ would tell whether the program or the
checker is at fault. So the search for a failing call now starts from what the types say, with numbers at the limits and rows of the
declared form, and goes on from the calls that come closest to the case where the checker gave up. It finds `step[(59, 60), 58]`, the only corner where
`t + 3` leaves a range that ends at 60. Of the same 12 mistakes 5 are shown with a call now, 1 (a list that never gets shorter) with the endless call, and 1 is
"never has an answer", which the checker proves. **The other 5 are mistakes that no type mentions**, such as heating where it should cool. No checker of this
kind can find them.

### A ninth newcomer, and where this levels off

Once more, with programs about minesweeper, a project plan, molecules, poker, a cache, a memory allocator, crops and package versions. I had written
down beforehand: 0 to 8 points more than the version before, a first run of 70 to 92%, nothing false, and mistakes that a type mentions
shown with a call in 3 of 4 cases.

The version from before the eighth newcomer's repairs proved 64 of 93, and the version after them **66 of 93**. That is 2 points more, so by the
rule **this way of working has levelled off**. (The newcomer's own first runs, counted by the tool, which leaves out functions that only give a
function, proved 66 of 87, 76%.) All three
comparisons on programs that neither version had seen:

| Repairs after      | tested on the programs of | before   | after    | points |
| ------------------ | ------------------------- | -------- | -------- | ------ |
| the sixth newcomer | the seventh               | 44 of 99 | 52 of 99 | +8     |
| the seventh        | the eighth                | 81 of 97 | 86 of 97 | +5     |
| the eighth         | the ninth                 | 64 of 93 | 66 of 93 | +2     |

The first runs were 79, 71, 75, 56, 60, 62, 52, 89 and 76%. How hard the programs are makes a larger difference than a
round of repairs does. What to expect of a new program of 30 lines is about 50 to 90% at the first try.

The new version was also slower, twice as slow for poker. It proposed limits for loops also where the types already give them. It no
longer does.

The newcomer looked for the cause of each of the 21 that were not proved. 8 only call one of the other 13:

| Cause                                                                           | Functions | Can it be repaired?                                    |
| ------------------------------------------------------------------------------- | --------- | ------------------------------------------------------ |
| it ends because something runs out: cells of a board, packages, tasks of a plan | 4         | not by guessing, somebody has to say what gets smaller |
| it relies on "every list has a largest item"                                    | 1         | the same                                               |
| too many cases, or too slow                                                     | 3         | each a little, by hand                                 |
| a type that says too little, `what: any`                                        | 2         | in the program: `part_mass[(7,), 2]` does get stuck    |
| a gap: a table whose rows have tuples in them, and types nested three deep      | 3         | the table is repaired, the nesting isn't               |

I repaired what was general: tables, loops that take their rows apart, and the slowness. That gave one function more, 67 of 93, though I had seen the programs
by then. After the seventh newcomer the same work had gained 31.

So most of what is left isn't about funl. It is what any checker needs help with, if nobody may write a measure or a lemma.

With changes to the programs all 91 functions were proved, in 14 runs, though two of the eight main expressions were not. Only 4 changes were better code, and the others were made to suit the checker. Two of
those made the program worse: a counter that ends a search early without a word, and a check that turns a wrong row of a table into "no answer".

What else it showed:

- 5,205 random calls of proved functions went as promised.
- **Some printed facts were false**, for the first time. For a list of pairs it said "the item[2] is an integer". In the proof an item that isn't there
  counts as 0, so nothing false was proved, but nobody can know that who reads it. Such a line is now left out unless the length is known. That
  also hid lines that were true, so the length of the rows that a loop writes is proved too, if all of them are written in one way.
- Of 12 mistakes that were put in, 4 were shown with a call and 1 was only "not proved", although the search had found the call: the Machine needed
  13,847 steps for it, and got 10,000. It gets more now, and the mistake is shown. 2 more were only hinted at, with "no answer". The other 5 change the
  meaning and keep the types.
- The newcomer had one real mistake: `a[0] < b[0] | (…)` is `a[0] < (b[0] | …)`. **The checker proved that function**, as its type only says
  that it gives a version. Random calls against a second version of the program found it at once.

Their verdict: they would use it for code that passes structured data around, for indexes, shapes, "exactly one answer" and recursion that must end. They wouldn't use it as
evidence that a program is right, nor while editing, as a run takes from half a minute to seven.

### A tenth newcomer, who says what is meant

The question was whether [types that say what a function has to do](#saying-what-a-function-has-to-do) help an ordinary programmer. The newcomer wrote
eight programs, about sharing costs, a ferry, matching, an editor, a counting game, a cache, a loan and seating, and in plain words two
properties of each. Only then were they told how to state these as types, on one page. Beforehand I had written down: 30 to 45% of the stated properties proved, a third can't be
stated, and below 25% I call this a demonstration for small list functions and no tool.

| Properties                     | of 16                                   |
| ------------------------------ | --------------------------------------- |
| stated                         | 16, in 2 to 24 lines                    |
| proved as first stated         | **1**, and 0 by the version before      |
| proved after at most 3 changes | 4                                       |
| proved after a fourth          | 5, of which the version before proves 1 |

So I was wrong twice: all could be stated, and far fewer were proved. 1 of 16 is well below my limit, and 4 of 16 with the author's help is just on it. For proofs,
that version was a demonstration and no tool. What was proved: paying keeps the sum of all balances, a loan's debt gets smaller until it is paid, moving a cursor keeps the text, typing and then undoing changes nothing,
and a search ends as it runs out of places. The last one only with another algorithm than the newcomer's. Two of these outputs also warn that no call with an answer was found, though there is one. What wasn't: a stable matching, balances that end at zero, a cache that is never stale,
a table where nobody is forgotten.

Why not, by the newcomer's analysis. [Later](#an-eleventh-newcomer-and-what-was-really-missing) I looked at the places themselves. The first and the last two were right, and
the second was not: the case of an empty list is where the search happened to stop.

- A list as a flat tuple hardly works. All proofs about lists needed nested pairs, `(1, (2, ()))`, which changes the whole program for the tool's sake.
- An empty list, which is obvious to a person, is often where a proof gets stuck.
- That two lists have the same size doesn't tell the checker that one has a first item if the other has.
- What a test such as `right[c]` means is lost inside a type.
- It takes too long: values with four parts, results with two.
- Equal arguments give equal results, as said above.

**Finding mistakes went much better.** I put one mistake into each of the 16 versions, and removed the program's own examples from those with stated types, as an example that goes wrong would be no find.

| 16 mistakes                                           | shown with a call that goes wrong |
| ----------------------------------------------------- | --------------------------------- |
| in the 14 programs without stated types that they fit | 0                                 |
| with stated types                                     | 10                                |

Such a call is small: `seatings[(2,), ((2, 2),)]` for a round table where the last guest was not compared with the first, which the newcomer's own
examples didn't notice. This needs no proof, and also works for the properties that aren't proved. It isn't new either: the version before finds the
same 10. Only nobody had stated anything. Nothing was called wrong that is right, and no property turned out to be false. One of the 16, the stable matching, took too long for a full answer.

There is a price. The types run whenever the program runs, and count at each call, so examples had to be made smaller.

As a control, programs that state nothing: 94 of 104 of the newcomer's functions as first written, before and after, and 68 of 87 of the ninth newcomer's, before and
after, in the same time. Of 1,080 functions made at random 1,067 are proved, before and after, and none that is wrong. (Three were lost and three gained. On a machine that did nothing else it was 1,076, so what is proved depends a little on time.)

The newcomer's verdict: "I would use this as a counterexample finder with built-in specifications. I would not plan on getting proofs, except for simple arithmetic and 'why does it end' with
a plain number."

### An eleventh newcomer, and what was really missing

After the tenth I first asked how far a proof can go at all. I wrote what their unproved properties claim by hand as formulas for the solver z3, on flat lists, with
the promise of each function assumed for its recursive calls. It proved all 10 that I wrote down, in 1.2 seconds or less, and none of the 10 with a mistake in them. I had expected 2.
So the statements are strong enough for a proof by induction, and what was missing was in the checker. (Two warnings: I chose the encoding, and one of the ten in a form of
my own.) I didn't put a solver into the checker, as then the solver would have to be trusted too. Three things came out of it, all proved in Coq: which answers mattered, equations, and the
rest of a list as a value, as [described above](#saying-what-a-function-has-to-do).

After the first two, six of the tenth newcomer's last versions were proved whole, and I expected 4 of 16 from an eleventh newcomer, who wrote about rules, pegs, a road trip,
clocks, a tariff, gift draws, a memory allocator and candies. **None of the 16 was proved.** The gains had come on programs that their author had
already rewritten for the checker, with pairs for lists and with lemmas. New programs use flat lists and `rest(xs)`, which seven of the 16 did. With the rest of a list as a value
three are proved, exactly as they were written: splitting a bill loses no unit, a plan for a trip never runs dry, and allocating keeps the size of the heap. As I
looked at these programs for the repair, that says nothing of new ones.

That third step needs a part that nothing proves: the translation has to see that a loop is "all items but the first". My first version looked for the parts of that loop
and ignored others. **A reviewer proved two false things with it**, for example of `{ i: int; r := all { i > 0; xs[i] }; i = 2; r[1] }`, which gets stuck, and I
found a third. Now one exact shape is accepted and all else refused, and `--loops` makes random loops that are nearly that shape. It finds two of these mistakes in the first version within 60 programs. What is trusted should have had a test of its own from the start.

### A twelfth newcomer

So a twelfth wrote eight programs and 16 properties, while the version was frozen: bubble sort, a countdown game, a diff of lists, a duel, a hash set, a sand pile, snakes and ladders, and
delivery vans.

| At the first run                                    | expected | result         |
| --------------------------------------------------- | -------- | -------------- |
| properties proved as stated, of 16                  | 3        | **1**          |
| planted mistakes that were proved, of 16            | 0        | 0              |
| planted mistakes shown with a call of a function    | 12       | **13**         |
| functions and types proved, where nothing is stated | 80%      | 79 of 90 (88%) |

The other 3 mistakes were only seen because the program's own example goes wrong. The reasons for the 15 that weren't proved:

- 7 need a lemma that only the author can find, such as that a larger bound keeps being one,
- 4 say something about the result of a function that isn't seen to end. "If it ends, then it is right" can't be said or proved here,
- 3 are about what a `for` gives. That one `for` undoes another isn't seen, while for a function that calls itself with the rest of the list it is.
  I tried to treat each `for (x: xs)` as such a function. It proved an example of mine, no program of a newcomer, and
  broke two tests, so I took it out again,
- 1, the duel, was stuck because the checker looked into calls only where a type calls a function by name. That is repaired. One of its functions still takes too long.

Then the newcomer got the checker and could change each program three times. I expected 6 whole programs.

| Whole programs proved, of 16          | tenth newcomer | twelfth newcomer |
| ------------------------------------- | -------------- | ---------------- |
| as first stated                       | 1              | 1                |
| after at most 3 changes by the author | 4              | **8**            |

What is proved: toppling loses only what falls over the edge, and **the sand pile comes to rest**, however high it is. A patch made by `diff(old, new)` turns `old` into `new`. Inserting a key in the hash set
damages no other. No bubble is lost uncounted, and none is left to pop. The countdown game ends, and a van leaves no parcel behind that would fit. The properties are the ones stated at first, or stronger. The price was in the code: `for` became
recursion, sizes are given along, and the countdown game got another algorithm.

I ran all eight again with the final version: 32 seconds to five minutes each. I also put a mistake of my own into each of them and removed the examples. None of
these is proved, and 7 of the 8 are shown with a call, such as `topple[(1,), 0]`.

For the other 8 the newcomer proved the parts, and what puts them together took too long: `duel` is four lines that call a proved `turn`. They believe that all these properties are true.
"When it failed, I was guessing about its speed, not learning anything about my program." In their words:

- **For finding mistakes: "yes, clearly."** Of the calls that it finds: "Those are better test cases than mine", for a type of 2 to 14 lines.
- **For proofs: "only for something that really matters."** "What works is impressive", but most loops had to become recursion, and one only guesses why something takes long.

Some messages misled them, and say something else now: a call that was certainly wrong came with "the checker gave up here, which may not be the reason", and
that a function "is not proved for" some arguments meant that no fitting promise was found.

### Mistakes without proofs

The newcomers valued the calls that go wrong more than the proofs. But the checker looked for such a call only after a proof had failed for a reason.
Where the time was over, or where the type of the result wasn't proved, **it never looked**, though that needs no proof: the function runs on
small arguments, and the Machine says whether its types accept them and whether it goes wrong. So what people liked best hung on what works least.

Now every function that is not proved is tried. I ran the planted mistakes of three newcomers once more, with 5 seconds for the search for proofs:

| Mistakes shown with a call of a function | before, 120 seconds | now, 5 seconds |
| ---------------------------------------- | ------------------- | -------------- |
| tenth newcomer                           | not run             | 13 of 17       |
| eleventh newcomer                        | 7 of 16             | 13 of 16       |
| twelfth newcomer                         | 13 of 16            | **16 of 16**   |

A program takes about half a minute in this way, and up to three minutes. I had looked at these mistakes for the repair, so the numbers say little about others.

### A thirteenth newcomer

So a thirteenth wrote ten programs and put two mistakes in each, without seeing the checker: binary numbers, run-length encoding, an agenda, a stock of goods, a search tree,
line breaking, the towers of Hanoi, bowling, minesweeper and a lift. The programs end in `0`, so no example gives a mistake away.

| Twenty mistakes that were never looked at | expected | first run    | after repairs |
| ----------------------------------------- | -------- | ------------ | ------------- |
| shown with a call, in 5 seconds           | 15       | **14 of 20** | 16 of 20      |
| right programs of which a call is shown   | 0        | 0 of 10      | 0 of 10       |

The calls are often the smallest that there is: `first_gap[1, 2, ((0, 1), ())]`. What is still missed needs a rare case: twelve strikes in a row, or nine mines in a square.

Of the ten right programs, **three were proved whole at the first run, as they were written**: adding binary numbers gives their sum, selling goods loses neither pieces nor worth, and a game of bowling has at most
300 points (that one says only ranges). The other seven showed five gaps, which are repaired:

- A sorted list of pairs was not proved to be a type if it was written in the most usual way: `sorted[rest]; if (rest = ()) then { xs } else { first <= rest[0]; xs }`. That `rest[0]` is a number holds only where
  there is one, and a promise said only what always holds. My own examples had `int[rest[0]]` there, a detour that I had got used to. Three of the ten programs failed for it. Now a type that calls itself can promise
  something apart for a value with items.
- A function that isn't covered, such as one with references, was never run. Now it is, on the Machine, to look for a call that goes wrong.
- The checker looked into calls up to three steps from a known value, and the run-length encoding needed four. Now **it is proved whole too, as it was written**: decoding gives the list back.
- A count with a type of its own, `n: number(xs)`, could not be used in the type of the result. Now it can. The note for authors had recommended just this.
- Two messages named a reason from an earlier and weaker attempt. They name that of the best attempt now.

What is left mostly needs a fact that only induction gives, so the author has to state it. I tried that for two of the programs:

- **The agenda is then proved whole**: booking a meeting keeps the agenda in order and adds its length to the busy time, and the first gap is free. It took one line that says which meeting comes first after
  booking, and a small recursive function that says that what is over before the first meeting is in the way of none.
- The search tree is not. Its order has to be said with the largest and the smallest key, and with what `put` does to these. Each is proved of a tree, but all of it together for `put` is too many cases:
  it isn't proved with 1,500 seconds for the search either.

The other four I left as they are.

A function that takes another function, and isn't covered, is not tried: the Machine's function types accept any value, so a number in place of a function would look like a mistake of the author.

The Machine ran each call that is shown. None was shown in 77 right programs of the last three newcomers, counting the versions of a program, though [the next newcomer](#a-fourteenth-newcomer) had one. "No call that was tried goes wrong" says much less: some 200 small calls and changes of them went well.

### What I used to add by hand

I had called two things the next steps: an answer "right, if it ends", and help with lemmas. So I counted first. Of the 24 functions of the last two newcomers that fail for a reason of their own, 3 miss an end, 3 need more time, and
16 miss a fact that only induction gives. So "right, if it ends" would hardly help. I then compared programs before and after my help, to see which facts I had added by hand. Two kinds can be found without an author:

- **What comes first in a result, for each way through the body** ([`ways.ts`](../../scripts/worlds/ways.ts)). `book(m, ms)` gives `(m, ())`, `(m, ms)` or `(ms[0], book(m, ms[1]))`. That its first meeting is `m` or `ms[0]`, whichever is earlier,
  is what keeps the agenda in order. Now each way through the `if`s of a function that calls itself can be a promise of its own, as a caller may use any promise whose conditions it shows.
- **When one comparison is enough.** `free[m, ms]` looks at every meeting. That `m[1] <= ms[0][0]` is enough for it needs the order of ms, and induction. Now each comparison between two arguments in the body of a function that may fail
  is tried as enough for success, and kept if that is proved.

With these, **the agenda of the thirteenth newcomer is proved whole as it was written**, without my line and my lemma. Both are only guesses, so no Coq code changed for them and there is nothing new to trust.
For the sixteen programs of the twelfth newcomer, as they were stated at first, this changed nothing: one is whole, as before.

When one comparison is enough is also said in the output, as it is what an author would otherwise write as a lemma: "always has an answer if: length of ms = 0; or m[1] <= ms[0][0]".

### A fourteenth newcomer

A fourteenth newcomer, again without seeing the checker, wrote a cipher, sorted tickets, a calendar, a car park, a queue made of two lists, Mastermind, a repair of brackets,
a majority vote, two jugs, and jobs that take turns. Each states what it does, and has two planted mistakes. I wrote down what I expected first:

| Programs that were never looked at                 | expected | first run    | after repairs |
| -------------------------------------------------- | -------- | ------------ | ------------- |
| mistakes shown with a call, in 5 seconds           | 15 of 20 | **15 of 20** | 16 of 20      |
| right programs proved whole, in 300 seconds        | 4 of 10  | **4 of 10**  | 4 of 10       |
| right programs of which a call is said to be wrong | 0        | **1**        | 0             |

**The last row is the worst thing that the checker can do short of a false proof.** I had written that a call that is shown is certain. It wasn't: for `find(y, m, n)`, where `n` has the type
`where days_before(y, m) + n <= year_length(y)`, the types do reject the call that was shown, but the Machine needed more than 10,000 steps to see it, and "not rejected so far" was taken for "accepted".
One wrong version of that program was also accused with such a call, so it doesn't count as shown: that makes 15, not 16. Now a call is only called wrong if the Machine has run its types to an end and they did not reject it.

Proved whole as they were written: joining two sorted lists keeps the order and loses no ticket, the vote finds whoever has more than half, pouring loses no water, and the turns of all jobs
add up to their work. Of the other six:

- The calendar looks up the days of a month in a table of twelve. The checker looked at each item only for tuples of up to ten. In a table that is written out it now does so up to forty. This needed a change of one number in the Coq code,
  and all proofs hold as before. With it 9 of its 12 functions are proved, not 7. What is left is that the days before all twelve months add up to a year.
- The cipher, the calendar, the queue and Mastermind miss a fact about a whole list or a whole sum, that only induction gives.
- The car park has too many cases, and the brackets are characters, which weren't covered then.

The review of this version found a proof that was lost: a promise that one comparison is enough said less of the result than the general one, and took its place in a recursive call. The search took it for proved, and the check at the end
refused it, as it should. Now all is proved once more with such promises, or they are dropped.

I had considered a search for one more kind of lemma: that what holds for one bound holds for another. At most one of these six programs would need it, so I didn't build it.

### Two authors with the checker in hand

I had written that going further needs a language in which authors write lemmas. That was wrong: funl has that already, as a function whose type says a fact.
So the question is what an author gets who sees what the checker says, and may change the program. Two authors, AI agents like all newcomers
here, wrote four programs each, with real properties: removing a product takes exactly its cost off the total, merged calendars are busy when one of the two was, a compiler leaves exactly the value.
They froze them, and then had up to five rounds of 300 seconds for each, with the version before this one.

| Eight programs                              | expected | got   |
| ------------------------------------------- | -------- | ----- |
| proved whole as first written               | 3        | **0** |
| proved whole after the author's changes     | 6        | **4** |
| said to be proved or WRONG, though it isn't | 0        | **0** |

It took them 1 to 4 rounds, up to 48 tries with a part of a program, and 10 to 25 more lines. One found two small mistakes of their own with it. Both would use it for small
functions on lists with a clear property, and not yet for their own work. **What held them up were the messages and the time, more than the proofs**: most parts that were missing in the end had
been proved in some smaller file.

What I changed for that:

- **Answers are kept** between runs, in `.worlds/answers.txt`. A second run of the cipher took 13 seconds instead of 71, with the same output. Nothing relies on them: each line has a checksum
  against damage, and who forges answers can lose proofs by that, but not gain any.
- **What is stated comes first.** Where a type runs ordinary functions, the search proved everything that it could guess about a function together with what the author stated. Now it first proves only
  that, without guesses, and for the rest it has a quarter of the time. That the reverse of a join is the join of the reverses went from not proved in 250 seconds to proved in 54.
- **The output says which way through a function is missing**: "proved when xs = ()", "missing when xs isn't ()", and, where it can be said, which equation. Before, it often showed
  the case that it had stopped at, such as an empty list, which was fine.
- **Equal tuples.** From equal heads and equal rests the checker concluded that two lists are equal only if the equations happened to point the right way. Of two values that are as heavy it now has one that is always
  the simpler one ([`Equal.v`](worlds/Equal.v)). It also looks at what follows from equations before it divides a world. All proofs hold as before.

With that the same versions of their programs give this. These numbers aren't blind, as I had seen the programs:

| Program                          | the author got        | now                        |
| -------------------------------- | --------------------- | -------------------------- |
| results of an exam, split in two | whole, in 274 seconds | whole, in 171              |
| merged calendars                 | whole, in 296         | whole, in 230              |
| numbers as digits                | whole                 | whole, in 136              |
| a league table                   | whole                 | whole, in 246              |
| a cart                           | 8 of 9 functions      | **whole**, in 279          |
| a compiler to a stack machine    | 12 of 15              | **whole**, in 174          |
| transfers between accounts       | 15 of 24              | 22 of 24, after three runs |
| a search tree                    | 14 of 15              | 14 of 15                   |

Seconds are for the whole run, on a machine that was also busy with other runs, and with nothing remembered but for the transfers.

**One false "proved" was found on the way**, by asking what a function that takes functions may rely on, and it had been in the version before. For `g(f: type{(:int) => :int}, xs: ints): seven(xs) := f(0)`, where `seven(xs)` says that xs has seven items,
g was said to be proved. The stand-in for `f` had an empty body, so once calls were looked into, it had no answer, and everything follows from that. Only what was said about g itself was wrong, as every use of g with a real
function was checked with that function. Now the stand-in says nothing of its answers except its type, and all but the stand-in goes through the approval at the end, which it didn't before.

What didn't help: to keep functions closed that the statement doesn't mention, as facts about them are mostly enough. It was tried twice, with the same answer. On 14 programs it proved nothing new and lost one.

Some programs of these and of the next author are in [`examples`](examples), to run and to change: [a compiler](examples/compiler.verse) to a stack machine whose code is proved to leave exactly the value of every expression, [a cart](examples/cart.verse), [a line with a cursor](examples/cursor.verse), [a bill](examples/bill.verse), and
[results](examples/results.verse) that are split in two and woven together again. Such types have a price when the program runs: the Machine tests them at every call, and types that compute much make that slow. `calculate((3, (1, 2, 3), (2, 10, 4)))`
takes 270,000 steps, which is 18 seconds or more, while the proof for all expressions takes three minutes. A proof makes these tests needless, and [a run can leave them out](#a-run-without-needless-tests). How to write such programs is in [AUTHORS.md](AUTHORS.md).

### A third author, with what the first two taught

A third author, again an AI agent, then wrote four new programs with that version and with [AUTHORS.md](AUTHORS.md), which now says what had helped the first two. They had not seen the checker, and had up to four rounds for each program. Expected before they began, and got:

| Four programs, never looked at              | expected | got   |
| ------------------------------------------- | -------- | ----- |
| proved whole as first written               | 1        | **0** |
| proved whole after the author's changes     | 3        | **4** |
| said to be proved or WRONG, though it isn't | 0        | **0** |

Three took one round and the line with a cursor two, with 9 to 17 more lines each and two tries with a part of a program in all. What is proved: adding, removing and uniting sorted sets changes what is in them as it should; moving the cursor keeps the text,
and deleting what was just typed gives the line back; a simplified formula has the same value, and no constant is left inside; a bill is split into shares that differ by a cent at most and add up, and the debts add up to 0.
They ran 1,738 calls of the proved functions, and all were right. They also put a mistake into each program, and each was shown with a call.

The agent says that it would use it "for small, pure list and tree code with a property worth stating". What they missed led to two more changes, which their numbers don't have in them:

- **One recursive type in another.** That every list of naturals is a list of integers wasn't found, unless `nats` was written with `ints` in its own type. It takes induction, so it has to be found when `nats` is proved. Now each recursive type that was proved
  before is a guess for the result, and types that test less are proved first. Of types with equally many tests, the one written first is the one that others can be found to be a part of. That sixteen agents had to write programs before this was noticed says something about counting root causes: it had looked like a fact that only that program needed.
- **The equation that is named** was sometimes an easy one: that the rest of a list is one shorter, and not that the text stays the same. A function without an `if` is now looked at as closely as each way through one with an `if`, and whether a list is empty is no longer called missing.

With both, their four final programs are proved whole again, each in one run from nothing, in 217 to 276 seconds on a busy machine. As first written they are still not: 11 of 13, 8 of 13, 10 of 11 and 3 of 5.

**A false WRONG was found in the review after that**, and it too had been in the versions before. To see that a call goes wrong, it is run with only the program's functions. In `limit := double(5); f(n: int): int := n + limit` the value of `limit` was left out of that run, and so was all
that came after a `var`. Then `f(0)` got stuck for want of `limit`, and f was called WRONG. Of 1,572 versions of the agents' programs only one had that, as the others have only functions and plain numbers at the top level, which is why no test had shown it. Now such a call isn't run, a value is known to the
checker if it is made of numbers, tuples, arithmetic and calls `f(x)`, and what comes after a `var` is listed as not covered, where it wasn't mentioned at all.

The author pointed out a limit: "for every k" was a parameter that `union(k, a, b)` only passed along, and nothing says that the result doesn't depend on it. It is no limit any more. `union_keeps(k, a, b)` can state that fact beside a `union(a, b)` without k, as in
[the text for authors](AUTHORS.md#for-every-k). For insertion sort, merging, joining and splitting by a pivot this is proved in seconds.

### A fourth author, with more arithmetic

A fourth author, the seventeenth of these agents, wrote four new programs, and two of them are mostly about products. I had set a rule before: with fewer than three whole in the end, I would take back "usable for small pure programs" for those with arithmetic.

| Four programs, never looked at              | expected | got   |
| ------------------------------------------- | -------- | ----- |
| proved whole as first written               | 1        | **1** |
| proved whole after the author's changes     | 3        | **4** |
| said to be proved or WRONG, though it isn't | 0        | **0** |

Polynomials were proved as first written: that the value of a product is the product of the values, and of a composition the composition of the values. A skew heap took one round and eight tries with a part of it, a shop's bills one round, and fast powers two. What they stated first was kept in all
of them, and in some it got stronger. I checked that, and the outputs. Each function that they added says a fact that has to be proved by induction, such as that b to the m + n is a product of two powers. But one was needless:

```text
// Obvious, but it has to be said: if m is n, b^m is b^n.
same_power(b: int, m: nat, n: nat where (m = n)): …
```

The checker took two calls for the same only if their arguments could be rewritten to the same value. From `n = h + h`, or from `m <= n` and `n <= m`, it knew that the numbers are equal, and not that `power(b, n)` is `power(b, h + h)`. Now arithmetic is asked about that too, and the proofs in Coq hold with it. The author's
first round is then whole without that function. As first written the program still isn't, as the other facts do need induction.

The first version of this repair made one test take longer than two minutes, where it had taken 21 seconds: with 200 calls that are nested in each other there are 20,000 pairs of calls. It now takes as long as before, and the 192 examples give the same verdicts in about the same time.

Their report named two messages that had misled them, and looking for these I found two more mistakes:

- **"BUT NO ANSWER was found"** was said of the conditions of every function with a `where` that runs a function, also where many calls fit. These conditions take all arguments at once as a tuple, and were tried with single numbers. Now they are tried with arguments of the function itself.
- **Nothing was said** of `none(a: int where a * a = 50): int := a`. It is proved, and accepts no number at all. Now it says that no call was found that it accepts. In the 636 proved functions of the examples this is said of none.
- **A crash**, in all versions so far. A function that isn't proved has the functions that it calls proved once more, to say more of them. If one of those has a loop that calls it, as in every tree with a list of subtrees, the search stopped with an internal error. A program of five lines shows it.

### A run without needless tests

`npm run prove -- FILE --run` runs a program after it is proved, without what the proof makes needless ([`erase.ts`](../../scripts/worlds/erase.ts)):

- In a proved program `f(x)` never gets an argument that is rejected, so it calls a version of `f` that doesn't test its parameters.
- `f[x]` may fail because x is rejected, and the program can see that, so its version tests them.
- No version tests its result by the declared type, unless the type gives back another value than it is given, as `twice(n: int): int := n * 2` does.
- A call `f(x)` whose value nobody uses is left out. That is all that is left of a lemma.
- `f(x)` is `check<succeeds>{f[x]}`, and the check goes too, if x has a value by then. The Machine lets checks nest about 190 deep, so without them a recursion can go deeper.

| Program                                 | steps as written | without needless tests |
| --------------------------------------- | ---------------- | ---------------------- |
| `calculate((3, (1, 2, 3), (2, 10, 4)))` | 268,886          | 13,529                 |
| 3,452 small calls in 90 programs        | 1.45 million     | 0.62 million           |

So it is 20 times less where types compute much, and little where they only say `int`: for half of the 90 programs less than 1.6 times. I had expected under 1,500 steps for the first, and at least ten times less for most. What is left there is `exec[c, s]`, which tests the rest of the code again at each instruction.
That these tests succeed is not known from the proof, which only says that the call may fail.

The proof in Coq says nothing of this step. It is tested, by running programs in both ways, and that was wrong twice:

- 23,000 such runs of proved programs found no difference. But changing the code on purpose showed that some mistakes went unnoticed, and a test written for one of those found a real one, a name from a condition that was lost in the branch after it.
  Since then [random programs](../../scripts/worlds/randomErased.ts) are made for what may go wrong here.
- A reviewer then found a proved program with the answer 6 that gave 5: `f(p: int where (mk := other)): mk(1) := p`, where `mk` was taken for the function of that name outside. They also showed that I was wrong to write here that unknown arguments need no care. In
  `y: int; r := f(y); y = (2 | 0); r` the answers came in another order, as f started before y had a value. The random programs had neither. Now they have both, and find both mistakes if I put them back.

**The calls `f[x]`, with a second proof.** What `exec[c, s]` tests again can be found out after all, by [asking for it](../../scripts/worlds/asserted.ts). Each call `f[x]` gets a test in front that has to succeed,

```text
check<succeeds>{exec'accepts(c[1], …)}; exec[c[1], …]
```

and the program is proved once more. Where that works, the types never reject the arguments, so the call may use the version without tests. Where it doesn't, that function keeps its tests, and the others are tried again. Nothing new has to be trusted but
the step that leaves out the tests. It takes at least as long as the first proof, so it has an option of its own, `--thorough`. A small stack machine, with five instructions and five numbers, takes 6,439 steps as written, 4,505 with `--run`, and 793 with `--thorough`.

### A proved program as JavaScript

The Machine keeps every step for the demo to show, and does some 20 to 40 steps in a millisecond. Without its tests a proved program is nearly plain code, so it can be
[written as JavaScript](../../scripts/worlds/compile.ts). A step that fails does nothing, and the code for what comes after a step stands inside of it:

```text
x := xs[i]; x > 2; x + 1      const x = at(xs, i); if (x !== undefined) { if (x > 2n) { return x + 1n; } }
```

So the next answer is looked for by going on after the block. That needs no search machinery: a function with one answer at most returns it, and any other is a generator. A step that needs a value which comes later is put off until it is there. A function that calls itself at its end goes round in a loop.

| Program                                 | the Machine, as written | the Machine, without tests | JavaScript, without tests |
| --------------------------------------- | ----------------------- | -------------------------- | ------------------------- |
| `calculate((3, (1, 2, 3), (2, 10, 4)))` | 268,886 steps           | 13,529 steps, 672 ms       | 1.1 ms                    |
| `fib(15)`, written in the plain way     | 99,633 steps            | 66,098 steps, 3.3 s        | 1 ms                      |

`--run` uses this where it can. `--js FILE` writes a module with each proved function, so **a function that is proved in funl can be called from another program**. There it tests what it is given, as nothing is proved of its callers, and gives `undefined` if that is rejected:

```js
import { number } from "./number.js";
number([4, 2], 0, 0); // 42n
number([4, 20], 0, 0); // undefined, as 20 is no digit
```

Of 200 programs, all examples and those of the authors, 195 can be written so. The others take the Machine, with the reason: local functions that call each other, or that use a name which gets its value after the call. Recursion that is too deep for JavaScript goes to the Machine too.

I had allowed myself 450 lines and expected two mistakes at least. It took 780. Random programs showed one: names had the wrong meaning after a step that had waited. At first they showed none at all, and that meant nothing: of ten mistakes that I made on purpose they noticed two. They had
hardly any calls with several answers, and no function that calls itself at the end while another way is left. There are [programs for this](../../scripts/worlds/randomAnswers.ts) now. All comparisons of proved programs, in the corpus and with random types, run the JavaScript too.

A review then found a mistake that the random programs could not show, as they aren't proved. That a function has one answer at most is proved for values. Called with a name that has no value yet, it may have several:

```text
f(p: any)<decides>: any := ({ p = 1; 10 } | { p = 2; 20 });
exists y { r := f[y]; y = (2 | 1); (y, r) }
```

The Machine gives `(1, 10)` and then `(2, 20)`, as `f[y]` comes first and gives y its values. The JavaScript put that call off until y had a value, and gave the two in the other order. Now a call that would have to wait is not compiled. None of the 195 programs needed that.

### Facts about products, and types that use parameters

"Most facts about products aren't found" stood here for a long time. Measured with twelve of them, five were proved as written, and I had expected that. For the others three causes were missing, and each was small:

- **An equation multiplied by something.** From `x = a * b` follows `k * x = k * a * b`, if `k * x` is mentioned. The checker only used equations as they are.
- **One form for each sum.** `f(n - 1 + m)` and `f(n + m - 1)` weren't seen to be the same call, with or without products. Now what a call is given is written in one way, sorted.
- **A type that uses a parameter.** `tri_is(n: nat): type{u: int where 2 * tri(n) = n * (n + 1)}` was refused, as a type has to end for every n, and this one gets stuck for −1. One had to repeat `nat[n]` in it. Now that is [done for the author](../../scripts/worlds/guarded.ts):
  such a type first tests the parameters that it mentions. It changes nothing for a run, as n was accepted by then. (A reviewer found where it did: a type with several answers, as `twice(x: int)<iterates> := (x | x)`, gave them once more. Those are left alone now.)

The first two are in Coq, and the proofs hold. With all three, the twelve are proved as first written: powers of sums, sums of squares, a factor taken out of a sum, the product of a join. They are no evidence for other programs, as I looked at them while I repaired this.

"Few inequalities between products" stood here too, and hadn't been measured. So I wrote ten facts of that kind before I tried any, such as that a product grows with both factors, that `a * c <= b * c` gives `a <= b` for a positive c, that a quotient and a remainder are the only ones, and that the cell
`y * w + x` lies inside a grid. I expected five of them to be proved, and it was **eight**. Missing were `(x + 2 * y) * (x + 2 * y) >= 0` and `n * n >= n`. The checker knew that `(a + b) * (a + b)` is not negative, and only without factors. Now it also knows it with factors up to ten, and of `a + 1` and `a - 1`.

The third one matters more than I expected. Nearly every fact that an author stated here needed a type of its own with the tests written down again, and the [text for authors](AUTHORS.md) explained at length how to do that. Now the fact stands where the result is declared.

### Text

Characters came last. In Coq they are a third kind of value, and the whole proof had to be gone through again, as in many places "no
integer" had meant "a tuple". That took about 300 changed lines, which I had set as the limit before I started. Almost every program
without text would have paid for it, with one more case for each value of which nothing is known. So whether there are characters is a
parameter of the whole development: the proof holds for both, and a program that mentions no character, no string and neither `char` nor
`string` is checked as before. For such a program "every call" leaves out calls with characters. Nothing in it could make one, but
another program that uses its functions could.

A character equals itself and nothing else. There is no order and no arithmetic on them in Verse or here.

Then I wrote five programs with text before I had tried any: counting, matching brackets, reading numbers, run lengths, and a list of
named texts. I had expected three of them to be proved whole. As first written, it was **one**. What the others needed had little to
do with text, and now four are whole:

| Missing                                                                       | Now                                                                                       |
| ----------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------- |
| `nat := type{n: int where n >= 0}` at the top level had to accept every value | without a declared effect, a type may reject                                              |
| `digits[d] = c` has one answer, as all digits differ                          | where one answer is expected, a search in a tuple that is written out is a choice         |
| `type{es: tuple where for (e: es) { exists k, v { e = (k, v); … } }}`         | a loop that is only a test counts as giving the items, and what it tests is known of them |
| that decoding the run lengths of a text gives the text                        | not found, also not with the two lemmas that I tried                                      |

The last one is not about text either: with numbers it isn't found as well. The five are no evidence for others any more.

With characters among the values, the [random types](../../scripts/worlds/randomTests.ts) then showed a mistake of another kind. `--run`
gave an answer where there is none, for `for (v: xs) { v = 3; v }`: an equation with a name that a loop or a condition has given a
value is a test, and it was left out like the name of an unused value. Neither I nor two rounds of review had seen that. The random
programs for `--run` had no such equations. The examples did have one, `c = 2` in a program that checks brackets, and a run of all examples shows the mistake. I hadn't made that run before the commit. Now the random programs have them too: 16 of 680 differ with the mistake, and none of 3,531 without it.

### Vars

The core language has no state, and "references" stood first in the list of what isn't covered. But most vars never leave the function that
they are in, and then a program can be [written without them](../../scripts/worlds/vars.ts) before anything is proved. `set x = e` gives a new
name its value. An `if` also gives what each var is after it. A loop that sets a var becomes a function that hands it on:

```text
for (x: xs) { set total = total + x }

sum'loop(xs: ints, i: int, total: int) :=
  if (x := xs[i]) then { sum'loop(xs, i + 1, total + x) } else { total }
```

In funl the alternatives of a choice take turns with a var: `var n := 0; x := (1 | 2 | 3); set n = n + x; n` gives 1, 3 and 6. So a set
beside a choice stays as it is, and isn't covered, except in a condition or in `one`, where only the first answer counts. The same goes for a
loop whose condition depends on what it sets, and for a var that a function inside uses.

I had allowed myself 450 lines for this, and it took 820, which is the largest of these rewrites and has to be trusted. It is tested with
[random programs](../../scripts/worlds/randomVars.ts) that run in both ways. They found one mistake, in a loop that fails because of an equation,
and none in the 834 programs after that. The checker also compares what it proves with a run of the original.

Of eight programs with vars that I wrote before I tried any, three were proved whole, where I had expected five. One more is now: a recursive
function that gives a list and a number, `((t,) + v, n)`, wasn't seen to always give two parts, with or without a var. In another a helper
without vars goes towards zero from both sides, and nothing was found that gets smaller. The other three need to know something of a var in each round, such as that `m` is at least as large as all items so far, or that there was a
round at all. There is no place in funl to say that of a var. As a recursive function with a typed parameter it can be said.

### References

`alloc`, `read` and `write` are still not covered, and I looked for what that would take. A program with references can be written so that each function takes the heap and gives back the new one. So I did that by hand, before building anything, for
what references are used for: a counter that several calls share, a list added up into a reference, a new reference that changes no other, and a swap of two references. I expected the counter and the sum to be proved, and the others only with a fact about reading after writing.

It is [an example](examples/references.verse) now, and all of it is proved: 11 of 11 in three minutes. It needs one such fact, that writing to p leaves every other q as it is. The swap is proved also where both are the same reference.

Nothing in the checker stands in the way, then. I still don't rewrite `alloc` by machine, for a reason in the language: what should be proved has to be written in a type, and a type in funl can't speak of a reference before a call and after it. A rewritten program could only be shown to end and not to get stuck. To say that a counter goes up by one, the two heaps need names, and then the program is already written as the example is.

This did show a gap that had nothing to do with references. A result type that mentions `q: place(h)` was refused, as a type has to end for every q, and the test of q was only said again for the author where its type was a name, such as `nat`. Now that is done for a call too.

That small change made a false proof possible, and it was in this branch for an hour. The reviewer found it. In

```text
mk(idt: any) := ((x: int)<decides> => idt[x]);
says(q: mk(half)) := ((u: int)<decides> => { u = q; u });
```

`idt` is a parameter inside of `mk`, and there was also a function `idt` in the program, that gives back its argument. The rewriter took the one for the other, and so tested `mk(half)[q]` again for a q that `half` had already changed. That fails, a condition seemed never to hold, and the branch that goes wrong was left out. `erase.ts` had had this very mistake before, and was fixed there alone. So I asked for every other place where a name is looked up in this way, and there were **two more, both in `vars.ts`**, one of them again with a false proof.

Four times the same mistake, in three files, is no matter of care. Each part that rewrites a program asked which function a name is, and each had its own way to know which names are hidden. Now one pass comes before them all, [`apart.ts`](../../scripts/worlds/apart.ts): a local name that is also one of the program's own gets another name, such as `idt''1`. After that a name means one thing, and there is nothing to get wrong. The random programs had no such names, which is why they had been quiet. They have them now, and find each of the mistakes when it is put back.

Something else came out of it, and that took me two tries. In the Machine a var keeps what it was set to for an answer that didn't last:

```text
o := two; var t := 1; y := o[3]; set t = t + y; t      two(x) := (x | x + 1) gives 4, and then 8 and not 5
```

Without the var each answer starts from 1. So no step beside a var may have several answers, and my rewriter looked for that in the text. First it missed `o`, a name that means such a function. I refused functions like that, and the reviewer came back with three more ways: a function inside that doesn't say that it has several answers, an argument without a value, and a function that is _called_ before its parameter has one. The text can't tell. There are two questions in it, and each has a proper answer now:

- **How many answers has a call?** The checker can count them. The rewritten program claims it, as `check<decides>{o[3]}`, and with the rest that has to be proved.
- **Has each parameter a value?** That is no matter of one function, so [`started.ts`](../../scripts/worlds/started.ts) looks at all calls of the program, from the outermost inwards. A function that may be started too early keeps its vars, and isn't covered.

I left an exception in each of them, and the reviewer found a false proof with each. Calls of the program's own functions made no claim, as these are checked anyway. But a function that is WRONG on its own can be called by one that is proved. And `t[j]` was taken for an item of a tuple if the program passes no function around, while `t := int` makes it a call. Both exceptions were there to keep right programs, and none needed them.

### An equation that waits

Looking at one of those programs I found an older and plainer mistake, with no var in it. It was there from the day that this layer could read funl:

```text
low := type{u: int where u >= 3; u <= 4}; low[3]       proved, and stuck on the Machine
u: int; 3 = (u <= 4); u                                the same in one line
```

`u <= 4` gives u, so I had translated the second line as `3 = u` and `u <= 4`, and then u is 3. In the Machine the comparison gives nothing before u has a value, and u gets none. (`where a; b` groups as `(… where a); b`, so the type does the same. Write `where a, b` or `where (a; b)`.) What a comparison gives is now translated as `left + 0 * right`, which waits in the same way, but for where both sides surely have a value.

No reader and no random program had come upon it in all that time, as nobody writes an equation with an unknown inside of a comparison. I did, by leaving out two brackets. There are [random programs](../../scripts/worlds/randomLate.ts) for names that get their value late now, and the old version is wrong on 17 of 276 that it proved.

Then I let them have every kind of step, in any order. At first that looked better than it was: 1,181 proved, no mistake, and hardly one of them had an answer at all. So the Machine picks now. Of 30,000 programs 8,291 get stuck there, and none of these is proved. 3,419 have answers, 1,727 of them are proved, and these run with the same answers, as JavaScript too where there is any.

### A fifth author, with text

The eighteenth agent wrote four programs about text: run-length coding, a bank account with a log, a calculator, and search and replace. I had
written down what I expected: none whole as first written, two of four after the changes, and no false output. In the end **all four were whole**,
two of them within four rounds, and the rest was as expected. What held this author up was no lack of an idea for a proof, but lists that are joined with `+`.

- `reverse(a + b) = reverse(b) + reverse(a)` needs that joining is associative, and that two equations such as `x + y = a` and `y + z = b` can be
  combined. The proved checker now does both. A fact about reversing that took a detour over lists of pairs is now written and proved as one would do it by hand.
- In a type `a + b` was always read as a sum of numbers. If one side is surely a tuple, it is a join now.
- What comes after `where` is also tested in the types of the other parameters that need it.

On the way a program lost a proof when a function was added at its end. The translation asked whether any type of the _whole program_ uses a function, and treated
it in another way then, for those before it too. Nothing that comes later may change what is said of a function, and there is a test for that now.

The reviewer then found that `a + b = a + b + a` leads to longer and longer equations, and the search ran on for more than 15 minutes with a limit of 3
seconds. Now none is made that is heavier than the equations that were given.

### Ordinary loops

By then eighteen agents had written more than 50 programs, and I had taken each of them apart. Still I had never done the obvious: write down many small loops of the
kind that anyone writes every day, all at once, and count. So I wrote 24 (the largest item and where it is, two sums in one, splitting at a comma, the last index with `k`),
of which one was wrong by my own mistake. **8 of the other 23 were proved.** That was worse than anything that the authors had shown, as they avoid what doesn't work.

It was one question, asked in the wrong place: what is in a var? The rewriter guessed "a number" or "a list of numbers" from the steps that set it, case by case, and each of my repairs
had added a case. [`shapes.ts`](../../scripts/worlds/shapes.ts) replaces them. It gives each name in a function a shape, such as a list of pairs of a string and a number, and goes
round until nothing new is learnt. A shape is only a guess. It becomes the type of the parameter of the loop, and is proved with it, or the loop is not proved.

And my own repair after the last false proofs was too careful. It asked step by step whether a name has a value, and was lost at `for (i: int; x := xs[i])`,
where i gets its value from being used. Now it asks what a part waits for: a loop, or the condition of an `if`, tells nothing before it is done, so it can only wait for names from outside. That is less code than before.

| Ordinary loops                   | before | after  |
| -------------------------------- | ------ | ------ |
| The 23 that I looked at          | 8      | **23** |
| 24 more, before I looked at them | 9      | **18** |
| the same, after I did            |        | 22     |

The number to believe is 18 of 24. The two that are still missing: an index from a loop over `es[i]` with pairs in `es`, and a pair that has a list of one character in it.

What I take from this is about the method. Programs by others show whether a tool is good for something, and they come one at a time, with a reason of its own for each. A list of small ordinary
programs shows in minutes where the holes are, and that several are the same hole. I should have made one in the first week.

### When the checker is wrong

The proof in Coq is of the core language, and all of this was before it. So the parts that read and rewrite a program are where a false proof can still come from, and each new convenience adds to them. Eight were found in these parts within two days, after days of quiet tests, so I don't say that there is no ninth.

What helps is that the Machine knows nothing of all this. The tool now also runs each proved program as it is written, for 20,000 steps, and compares the answers with those of the run without tests:

```text
THE CHECKER IS WRONG: the program gets stuck on the Machine. Don't rely on any proof of this program.
```

It says so for each of these mistakes when I put it back. That covers the calls that the program makes, and not others.

### Right programs, made at random

Newcomers are few, and each takes hours. So a [generator](../../scripts/worlds/randomOrdinary.ts) writes programs in their style that are
right because of how they are made: records, lists of records, named values, tables, searches, counting loops and recursion, where each
index is in range and each recursion ends. **Whatever the checker refuses is a gap in the checker.** I looked at the refusals for some seeds and
repaired their causes. For four other seeds I only ever looked at the totals:

| 120 programs that were never looked at | proved         | not proved |
| -------------------------------------- | -------------- | ---------- |
| before the generator was used          | 999 of 1,080   | 81         |
| after the repairs for other seeds      | 1,067 of 1,080 | 13         |
| after the seventh newcomer             | 1,071 of 1,080 | 9          |
| after the ninth newcomer               | 1,076 of 1,080 | 4          |

Each program had a minute, so load changes the last row a little: a run beside other work gave 1,074.

This says that the repairs are general within that style. It doesn't say that newcomers write in that style, and
the generator knows only what I thought of.

All these estimates are small, and all those programs are short.

The guide and the catalogue contain many functions that are wrong on purpose.
`verify` checks something else: it doesn't ask whether a function ends, and it
keeps ranges opaque. `worlds-corpus.ts` counts more functions than this table, as
it includes the program itself and each version of a function.

Not covered, and reported as such:

- references ([with the heap as a value](#references) they can be proved), a `var` that several functions use, a loop whose condition depends on a var that it sets, and a var that is set beside a choice,
- a recursive function that gives a function, and functions inside a tuple
  that is passed to one,
- a function picked while the program runs,
- tuple types such as `(int, int)`, and `check<fails>`,
- names of functions that are used before their definition at the top level, a name whose value has a choice, a loop or a call
  that may fail in it, as `x := (1 | 2)` or `x := half[4]`, with the functions that use it, all that comes after a `var` that stays as it is, and local
  functions with functions as arguments,
- a loop that gives an outer name its value, and a search after something that may or
  may not be known,
- a function compared with a value that is only known when the program runs,
- functions with function parameters, and local ones, run backwards,
- what a function does before it gives a function, such as `{ 0[0]; … }` at the start of `up(low: int) := …`. It is only looked at where
  the function is used.

Not proved, though right:

- what ends because something runs out: the cells of a board that weren't visited yet, or the tasks of a plan without a cycle. What a
  function needs may be so for the data in the program and still not be in any type,
- what needs an invariant that nobody guessed. Facts are about kinds, sizes,
  lengths, order, items and the program's types, with linear arithmetic
  and a few products. "The result is sorted" has to be declared, and it may have
  to say more than one would like: for insertion sort, that the first item is the
  new one or the old first one,
- what is so of the second or a later item of a list that is made from many choices. For `for (c: colour; ok[c]) { c }`
  the checker goes through all lists that can come out. Up to four colours that comes first, up to eight only if nothing else
  helps, and with more it only knows what is so of every item,
- a function that ends for a reason that isn't a size, a length, a
  number, a sum of two of those, how far a number is from another one or from a number in the program, or a number of rounds with
  such a distance in each,
- what neighbours in a list have to do with each other, such as `xs[i] < xs[i + 1]` for all i, if the type says it with an index. Said by a type that
  calls itself for the rest of the list it is proved, for lists of pairs and also for flat ones that are made with `+`,
- what a loop over a tuple that is written out gives item by item: that `ys[2]` is `n + 3` for `ys := for (x: (1, 2, 3)) { x + n }`,
- inequalities between products of four numbers and more, such as `a * a * a * a <= b * b * b * b`. With two and three, all eleven that were tried are found.
  That d divides a + b or a * b is found if the quotients are given, as in `f(d: int, m: int, n: int): type{k: int where d * m + d * n = d * k}`,
- facts that need several lemmas at once about long expressions, such as what two transfers do to a third account. Each is proved alone, and together they take too long,
- what calls a function that is reported WRONG or not proved, also where
  it only makes calls that go right, as such a function has no promise,
- `swap(t: type, x: t, y: t)` on its own, as `t` may be any function,
- functions whose cases are too many, or that take more than 3,000 questions to
  the checker, or too much time. The search first gives up a question after 300 worlds, then after 3,000, and only then not at all, as
  another way may need far fewer. It never approves because it was cut off.

Most small programs take a second. The ninth newcomer's programs, of 30 to 50 lines with types of their own, took from half a minute to
seven minutes with the usual limit of 300 seconds for the search. The limit doesn't cover the check at the end, nor the search
for a call that goes wrong.

## Run it

```sh
npm run prove -- FILE [SECONDS]       # searched for 300 seconds, then up to 60 for the text on each function
npm run prove -- FILE                 # again: goes on from what it has found
npm run prove -- FILE --run           # and runs the program, without needless tests
npm run prove -- FILE --js OUT.js      # and writes a JavaScript module with the proved functions
npm run prove -- FILE --run --thorough # also without those of calls f[x] that f always accepts
npm run prove -- FILE 5               # mostly to look for calls that go wrong
node scripts/worlds-corpus.ts --all   # the guide and the catalogue
node scripts/worlds-corpus.ts --examples   # the ordinary and the unseen programs
node scripts/worlds-fuzz.ts 1 100     # 100 random programs from seed 1
node scripts/worlds-fuzz.ts 1 40 --types   # 40 with random recursive types
node scripts/worlds-fuzz.ts 1 40 --tests   # 40 with types that are only a test
node scripts/worlds-fuzz.ts 1 40 --values  # 40 with types that depend on a value
node scripts/worlds-fuzz.ts 1 40 --loops   # 40 with loops that are nearly all items but the first
node scripts/worlds-fuzz.ts 1 40 --ordinary   # 40 that are right, so all has to be proved
node scripts/worlds-fuzz.ts 1 25 --hurried    # what is proved must have no call that goes wrong, also without time for proofs
npx vp test run scripts               # examples and refusals
sh experiments/checked-core/worlds/build.sh DIR   # Coq 8.18, js_of_ocaml
```
