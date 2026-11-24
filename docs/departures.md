# Departures from Essential Verse

"Essential Verse" here means the authors' calculus and rewriter
([augustss/verse-semantics](https://github.com/augustss/verse-semantics)):
the language their parser reads, their desugaring produces and their
rewriter runs. funl follows it by default. This page lists the places where
funl does something else. What funl lacks altogether (constructs it does not
read or run) is in [feature-map.md](feature-map.md); this page is about what
it does differently.

The entries fall into two groups:

- [Approved departures](#approved-departures): each is a deliberate choice,
  made with its trade-off stated and approved.
- [Extensions](#extensions-beyond-the-authors-implementation): what funl adds
  where the authors' implementation has nothing, following VC or shipped
  Verse.

Each entry says what funl does, what Verse does, and why. The language itself
is described in [language.md](language.md), with its terms (VC, shipped
Verse, rule names such as MTup), and the tests that measure funl against the
rewriter are in `src/machine.verse.test.ts`.

## Approved departures

### Syntax and parsing

#### A definition's value takes the whole function

funl reads `f := (x: int) => x + 1` as `f := ((x: int) => x + 1)`. In the
reference `=>` is looser than `:=`, so the same text is
`(f := (x: int)) => x + 1`: a function whose parameter defines `f`, with `f`
left unbound (a later `f[2]` is stuck). funl's reading lets a definition
written with `=>` go without parentheses.

The reading does change some programs: `x := 3 => x` defines `x` in funl,
where the reference reads `(x := 3) => x` and leaves `x` unbound. Where the
reference would make a whole declaration the parameter and funl cannot
follow it, funl asks for brackets instead (see
[forms funl rejects](#forms-the-reference-reads-and-funl-rejects)).
Elsewhere funl reads a function as the reference does
(`Fun := Def {'=>' Fun}`): `1 | x => x` is `(1 | x) => x`.

#### A trailing comma, and the singleton tuple

`(x,)` is the tuple of one item, and `(1, 2,)` is `(1, 2)`. The reference
rejects both and writes the singleton `array{x}`. funl needs a spelling for
the one-item tuples it prints.

#### A typed unknown on the right of a statement

```text
x: any; x = :int; x = 3; x
```

gives `3`. A statement whose whole right side is `:t`, after a plain left
operand and a single `=`, reads `:t` as a new unknown of type `t`, as it is at
the start of a statement. The reference reads `y := :int`, `(:int) = 3`,
`(3, :int)` and `f[:int]`, but gives a parse error on `x = :int`.

The extent is narrow. A statement is one of the program, of a brace block
(keyword bodies included) or of a bracketed group holding a `;`, and a
bracketed left side counts as plain. The type extends as after any `:`, so
`x = :int | 3` is `x = :(int | 3)`. Every other `:t` after `=` or after an
operator (`x = 1 = :int`, `if (x = :int)`, `x | :xs`) is a parse error, as in
the reference.

#### Blocks and `set` as operands

`x := {1} | 2`, `1 + {2}` and `y = set x = 5` are accepted; the reference
rejects them. funl's braces only group, so a braced expression is an
expression like any other, and `set` gives `()`.

#### Effects on an anonymous function

`(p)<fx> => e` is a function with the effects `fx`. Verse's `=>` takes none:
its parser builds `Lam e1 e2`, and `f := ((x:int)<decides> => x+1)` stops the
tester with NotImplemented. Verse writes effects on `function(p)<fx>{e}` or on
a definition `f(p)<fx> := e`. funl has no `function(p){…}`, so `(p)<fx> => e`
is its only way to write an anonymous function with effects.

#### Every effect on a definition

A definition `f(p)<fx> := e` takes funl's whole effect set: `<iterates>` and
the [heap effects](#heap-effects) as well as `<succeeds>`, `<decides>` and
`<fails>`. The reference's `getLamSpecs` rejects the others (`SpecError`).

#### Block-comment marks inside literals

`"<#a#>"` is a string of five characters, and `'#'` before `'>'` is fine.
The authors' parser reads `<#` and `#>` as the marks of a block comment and
rejects them inside a character or string literal (pPrintable). funl has no
block comments (its comments are `//`), so the marks are plain characters.

#### Forms the reference reads and funl rejects

These are gaps: each is an error in funl rather than given a meaning, to keep
the parser small.

- `<open>`, `<closed>` and `<invariant>` on a definition. The reference runs
  them; funl's functions are all closed.
- A bracketed definition head: `(f)(x) := e`, `(f(x: int)) := e`,
  `(f(x: int)): int := e`, `(f(x: int): int) := e`. The reference sees
  through the brackets and reads `f(x…) := e`.
- `(): int => 7`. The reference reads its parameter as `() := :int`, and the
  call then fails.
- A built-in name as a definition's head, `int(x: int) := …` or
  `tuple(x: any) := 5`. The reference lets a program shadow it; funl
  reserves the names.
- A function as the value of `var x :=` or `set x =`, and as a `:=` value
  whose parameter has a `where` outside brackets
  (`x := 1 where (y: int) => y`). The reference would make the whole
  declaration the parameter; funl asks for brackets, `(p => e)`.
- <a id="the-forms-of-if"></a>Any `if` but `if (c) then { a } else { b }`:
  funl requires braces on both bodies and an `else`. The reference also
  reads `if (c) then 2 else 3`, `if (c) { 2 } else { 3 }`, `else if`, and an
  `if` with no `else`, which gives `()` when the condition fails.

### Scope

#### A name declared nowhere is an error

```text
1 | (x := 2); x
```

The last `x` is declared only in the choice's right branch. Essential Verse
takes a name declared nowhere in scope as an unknown constant, a _skolem_
(the authors' `initialBlk`), and gives `(x, x)`. funl rejects the program
before it runs, with the name's source range. This catches a misspelt name,
and the guide relies on it.

### Evaluation

#### The check ahead of a fork

Before a fork, funl tries the later work that cannot fork (unifications,
arithmetic, comparisons, type checks, `ord[c]`, taking expressions apart) on
a scratch copy of the
branch. If it fails there, it would fail in every alternative, so the branch
fails at once. Essential Verse's rewriter takes the leftmost redex first and
has no such check. VC's rules may apply in any order, so the check is an
admissible strategy; it is what lets a relation such as `append` run
backwards.

The difference shows in both directions. With
`nats(n: int): int := (n | nats[n + 1])`:

```text
one{ a := nats[0]; b := nats[0]; (1, 0) = (a, b) }
one{ b := (1 | 2); a := nats[0]; (a, b) = (3, 2) }
all{ a := (1 | 2); b := nats[0]; a = 5; b }
```

funl gives `(1, 0)`, `(3, 2)` and `()`. The rewriter runs out of steps on
all three. Where the alternatives may alias an unknown to a rigid outer one,
the check stops before the first step that binds it, so
`x: any; all{ v := (x | x); v = 1; v = 2 }; 5` is stuck, as in Verse.

#### Equations are written as matches only where it matters

Essential Verse matches every equation against a new unknown `u`:
`t1 = t2` is `(u ⇝ t1) = (u ⇝ t2)`. funl writes the match only where it
differs from computing the equation: where a side uses its input (a tuple,
`:t`, a `for`, another equation), and where the left side's match is not its
input. Every other equation is computed as written. A tuple is always matched
by MTup, a tuple of integers too. The two give the same results on every
program measured (`src/machine.verse.test.ts`), with a readable Core view and
fewer steps: the literal match puts the first fork of the "Constrained sum"
example at step 55 instead of 25.

#### Functions written alike are not equal

`f(y: any) := y; g(y: any) := y; f = g` is stuck in funl and holds in Verse,
whose EqVal equates two function terms written alike. funl equates a closure
only with itself, or with a search's copy of it; comparing two different
functions waits, as unsupported. A function never equals an integer or a
tuple: that fails, as in Essential Verse.

#### A call does not wait for statements in its callee

In Essential Verse a call waits until its callee's statements are done, so
`y: any; 99 = (3 * y, 2)[1]` is stuck there: the pending `3 * y` stays
inside the tuple being called. funl runs the call as soon as the callee is a
function or a tuple, so the program gives `2` for the index and fails. The
same holds of a function returned with a pending statement (`f[1][2]`). The
two differ only where the pending statement never runs: funl answers or
fails where Verse is stuck. An operator does wait for its operands'
statements, as in Verse.

#### Searches nest at most 200 deep

Each `f(x)`, `all`, `one`, `if` and `for` inside another counts as one level.
Deeper, the branch stops with an error that says so, like a call stack's
limit. So `loop() := loop(); loop()` ends with that error, while `loop[]`,
which nests no search, runs until its step budget. Essential Verse's
rewriter has no such limit, and runs `loop(x:any) := loop(x); loop(0)` until
its step budget. The machine walks nested searches recursively, and the
limit keeps it within the host's stack.

### Types and verify

#### `tuple` is a built-in type

`tuple[v]` returns `v` when it is a tuple and fails otherwise, so
`y: tuple; y = 3` fails. The authors' tester has no `tuple`: there
`tuple[3]` is stuck, and so is `y: tuple; y = 3`.

#### `type` is a built-in type

`type` is the type of types: `type[v]` returns `v` when `v` is a function (a
closure, a built-in, a `type{…}`), and fails on an integer, a tuple or a
reference. So `t: type` declares a type parameter. Essential Verse's prelude
has no `type`; a free name there is a skolem, so `t: type` is stuck, and a
type parameter is written `t: any`. funl follows shipped Verse, which has
`type`.

A type gives at most one result, so `type` also fails on a function
declared `<iterates>` (a closure whose function term says so, or a function
type's wrapper): with `two(x: any)<iterates> := x | x`, `type[two]` fails,
and so does `f[two, 1]` for `f(t: type, x: any) := t[x]`, at the parameter's
match. A function with no count written is `<succeeds>` and passes, as do
built-ins, a `type{…}` term and a closure built by hand with no function
term, none of which declares a count (`t := type{1 | 1}; all{t[1]}` gives
`(1, 1)`). This reads a declared effect at run time, which Essential Verse
never does; shipped Verse's types are not arbitrary functions, and
Essential Verse has no `type`.

So verify takes a call `t[x]` to an unknown function of the argument that
`type` holds of as one result or none, as `<decides>`, with no range: one
world where it gives no result, one where it gives a fresh skolem of which
nothing is known. The call waits as a choice does, since the type's body
may fork, and each call gets its own result and its own split on whether it
returns. A call to a type is assumed to give at most one result and not to
get stuck, as a function-typed argument is assumed to keep its type: for a
closure that is its declaration, for a `type{…}` term or a built-in only an
assumption. `f(t: type, x: any)<succeeds> := t[x]` is
violated (t may reject x). The result may hold unknowns, which the skolem
does not, so a world that takes it is inconclusive
(`open-argument-result`), as for a function type whose range allows a
tuple: `f(t: type, x: any)<decides> := t[x]` is inconclusive. Essential
Verse's rewriter gives a call of a skolem exactly one fresh skolem result
(`VSkolApply`); funl takes a type's call as none or one, since a type may
reject its argument. These stay inconclusive: a type call whose argument
holds an unknown (the type may bind it), a type that is not part of the
argument (a call's result, say), a skolem known only to be a function (as
`t = g` tells), and one not known to be a function.

#### `<iterates>` on functions and on `check`

`check<iterates> { e }` and a function declared `<iterates>` are funl's own.
The authors' parser accepts no `<iterates>` on `check`, and only `<fails>`,
`<succeeds>` and `<decides>` on a function. `check<iterates> { e }` is `e`'s
block, as the reference rewriter would make such a check
(`mkCheck Iterates blk = mkCrl blk`).

#### How verify reports

These show more than the authors' verify does, never a different verdict.
A comparison the world's facts already decide does not split the world: a
discharged copy is a message in the trace, not a branch. A stuck world is a
verdict of its own (stuck, "may get stuck"), where the rewriter rejects the
function as it rejects a broken effect. Functions the run never makes are not
verified, as in the authors' design, and funl lists them as inconclusive
("not verified on its own"), where the authors say nothing of them.

#### Inconclusive where verify cannot be sure

Verify claims proved only when it holds for every argument. Where running
cannot follow the program exactly, the verdict is inconclusive, with the
reason, where the rewriter unfolds a recursion without end, times out, or
assumes a result. This covers: recursion with no declared range, and one
through an ascription in a branch; a budget that ends a verification, and a
program run cut by its step budget; a call to an unknown function that is
neither typed nor a type (`f(t: any, x: any)<decides> := t[x]` where t is a
function, where the authors' `VSkolApply` gives one fresh result); references; a function called
before its captures are bound (`early-call`); a body that binds an unknown
the parameter's type made (`binds-across-check`); a call taken by
declaration that waits behind earlier choices (`declaration-waits`), or
falls outside its hypotheses; a world that ends, in any way, while a call
taken by declaration, a Skolemise step or a for over a tuple of unknown
length that verify stands in for is unresolved, or after a step that
changed something while one was reached and unresolved, in its branch or
one around it (`unresolved`, rule D: a run carries that work on, and the
authors' rewriter would conclude from such a world); a verification whose
world read something its function captures that was still unbound, once
the branch that made it could step no more (`open-capture`); a for over a
tuple of unknown length whose rounds may use references; an `<iterates>` callee, a call holding an
unknown, a caller of an inconclusive callee, and a finding that only a
world summarising a tuple of unknown length shows, with no example
(`summarised`). Each is described in [verify.md](verify.md#approved).

**Awaiting the user's confirmation.** The rule for verify's own
approximations was approved as marks at a choice, a failure or a reference
step fired beside an unresolved approximation (the taint rule). Rule D
([verify.md](verify.md#verifys-own-approximations-are-never-evidence))
replaces it with a stricter one: any step that changes something while an
approximation is reached and unresolved, in the branch or one around it,
marks the branch, and a for that delivers a success of its condition takes
its marks. It closes false proofs the taint rule left (a Skolemise fork, a
child search's fork while the for around it waits, a delivered success),
and costs proofs a run confirms (a binding that releases a waiting for).
Two changes beside it are verify's own reading too, and await the same
confirmation: a for checked per item kind that ended stuck answers the
effect gate from what it left ("no", "yes" or doubtful), and a
verification runs once the branch that made its function can step no
more (before a step that would end that branch), so that what the function
captures is bound as far as the branch binds it; a world that reads a
captured cell still unbound then says nothing (`open-capture`). The
rewriter verifies where it reaches the definition, and so did funl: on
`y: any; f(a: int) := 8 - (3 * y; a)`, where y is never bound, the rewriter
says stuck and funl now says nothing (`machine.verse.test.ts`, OV4).
Verse has neither verify's approximations nor its captures' refresh, so
none of these changes a behaviour Verse defines; they change verdicts the
approved rule gave, and OV4's against the rewriter.

#### A sharper solver

The fact solver sharpens a bound with a disequality and keeps bounds on
sums, differences and products, so with
`nat(n: any)<decides> := { int[n]; n >= 0; n }`,
`f(x: nat)<succeeds> := { x * 2 >= x; 1 }` is proved, where the authors'
solver makes the product a fresh unknown and rejects `f`. (On `x + 1 > x`
the rewriter rejects from an overflow in its solver; funl follows the
slides. That is not a departure.)

#### A `<fails>` ascription fails

In a caller's verification, a callee declared `<fails>` whose value is an
ascription gives no result:
`g(n: int)<fails> := (n > -5; :int = n); f(x: int)<decides> := { g[x]; x }`
proves `f`. The rewriter stops with an error there (`<fails>` intersected
with `<succeeds>`).

#### Findings are reported, not rejected

A function that breaks its declared effect gets a finding, and the program
still runs: with `half(x: int)<succeeds> := { x > 0; x }`, verify reports
`half` violated (`half[0]` gives no result), and `half[5]` gives `5`. In
Essential Verse the broken `verify` stays stuck, and the program gives no
answer. funl keeps the run so it can be stepped through in the debugger; a
program with no findings behaves the same in both.

#### A skolem the facts equate with a tuple is that tuple

Where a world's facts equate a skolem with a tuple, funl's verify uses the
tuple: in `f(p: any)<decides> := { p = (1, 2); p + (1,) }` the world where
`p = (1, 2)` appends and gives one result, so `f` is proved, as its runs
bear out (`f[(1, 2)]` gives `(1, 2, 1)`, any other argument no result).
Verse keeps the skolem opaque; its `+` on a skolem takes integers only, so
it rejects the function. The same split shows without `+`:
`p = (1, 2); p[0] + 1`.

#### Verify as a mode of the Machine

Verify is a splitting verifier run on the real Machine, beside the program's
own run, with the analysis kept apart as a view of the Core. The authors'
verify runs within the program, as rewriting. See
[verify.md](verify.md#approved).

#### Ascriptions in a caller's verification

Verify follows the authors' Skolemise: an ascription a verification reaches
(`:t = e`, a declared range `f(p): t := e`, a statement `z: t := e`) is
replaced by a fresh skolem its type accepts. funl departs from it in the
cases lettered (a), (b) and (d) to (h) in
[verify.md](verify.md#skolemise): each runs the ascription, splits it, or
runs it before forgetting its value, where the rewriter skolemises. (f), (g)
and (h) close soundness holes, where Verse's own rule proves callers whose
runs fail.

#### Skolemise inside a round of a for checked per item kind

Approved by the user. Inside a round of a for over a skolem tuple of
unknown length ("A for over a skolem tuple is checked once per item kind"),
a call taken by its declaration is skolemised differently. The rewriter's
Skolemise makes two copies of the whole `verify` for a `<decides>` call,
one where it returns and one where it fails, and runs the declared range
on the result skolem (`z = t[sk]`), dropping the copy it rejects. In a
round, funl makes the two copies cases of the round, not of the world:
the round stands for every item of its kind at once, and the call may
return on some items and fail on others, so the world cannot take one
answer for all of them. And a range that is a built-in type (`int`,
`char`, `tuple`, `string`, `any`) is not run: the result skolem is given
the kind it accepts, which is all running it concludes, since running it
would ask the world about a value the round made. Both reach the same
conclusion about each item as the rewriter's rule would about that item
alone; a range of a user's type, or one that reads the argument, is run
as before and asks about the result, which is not modelled
([verify.md](verify.md#a-for-over-a-tuple-of-unknown-length)).

#### A held check is not read

Where a verified function's check ends with no result while a parameter's
match never finishes, the check is verify's, not a run's, and changes how
such a run ends. funl reads no verdict from such a world: it is
inconclusive (`held-ending`, [verify.md](verify.md#what-is-a-call)). For
example, with `nat(n: any)<decides> := { n >= 0; n }`, the function
`g(x: nat)<succeeds> := { int[x]; 1 }` is inconclusive. What the rewriter
gives on such a program is not measured.

### Characters and strings

A character is a literal and a string is the tuple of its characters, as
in the authors' rewriter (srcToTerm). funl departs from it in how it
shows them, in what verify and its tooling take for granted, and in adding
a `string` type:

#### A tuple of characters is shown as a string

A non-empty tuple whose items are all known characters prints as a string:
`('a', 'b')` and `"ab"` both print `"ab"`, as does `all{f["aa"]}` for a
function returning `'a'` (`"a"`). `()` stays `()`. A verify witness that is a
tuple of characters is written the same way (`"aa"`). Printed text parses back
to the same value. The rewriter prints the array of characters.

#### A character result is a known value

Where verify takes the result of a function-typed argument for a known
value, a result known to be a character counts as ground, as an integer
does (trustsOpenResult in src/world.ts): it holds no unknown. So
`f(g: type{(:char) => :char})<succeeds> := char[g['a']]` is proved.

#### Messages call a tuple of characters a string

A message names a non-empty tuple of characters "a string":
`int fails: "ab" is a string`, `'a' does not match "ab": a character is
not a string`. The rewriter has no such word; its values are arrays.

#### A `string` type

The rewriter's prelude has `char` but no `string`, so there
`f(x: int)<decides>: string := "hi"` has an unbound name. Shipped Verse's
`string` is `[]char`, an array of characters. funl adds a built-in `string`
for the same set of values: `string[x]` holds of a tuple whose every item
is a character, `()` (`""`) included, and fails on any other value. It is
a visible partial identity like `int` and `char`: an unknown x is returned
at once and only the check waits. On a tuple it is `char` of each item: a
known item that is not a character fails it, `string fails: (1, 'a') has 1,
which is an integer.`, and while an item is unknown it waits for it, as
`char[y]` does. Inference gives it the shape `[]char`.

Inside a verification an item that is a skolem is asked whether it is a
character, as `char` asks. A skolem tuple of unknown length is asked whether
every item is a character (the every-item question, "Tuples of unknown
length" below), so a parameter `x: string`, a callee declared `: string`,
and an ascription `s: string = "ab"` are verified:
`f(x: string)<succeeds> := x` is proved.

`string` is a reserved built-in name, as `int` and `char` are. The
rewriter has no `string`, so a program that binds the name, `string := 1`,
is valid there and a parse error in funl.

#### An `ord` built-in

The rewriter has no way to read a character's code point, and its
relational operators reduce only on integers (`reduceRelOp` in `Red.hs`),
so a character can be compared only for equality. funl adds a built-in
`ord`: `ord[c]` (or `ord(c)`) is the code point of the character c, an
integer from 0 to 1114111. It is stuck on any value that is not a
character ("ord only accepts characters"), as `+` is on what is not an
integer; it waits on an unknown and wakes when it is bound; it does not run
backwards (`ord[c] = 97` does not bind c), and makes no choice. There is no
`chr`. `ord` is a reserved built-in name, as `int` and `string` are, so a
program that binds it is a parse error in funl. Inference gives it
`(char)<succeeds> => int`. Inside a verification it is an integer skolem
equal to the character's code point in the facts, which already hold
characters as code points, bounded to the code-point range
([verify.md](verify.md#the-solver)). Approved by the user.

#### Grid and boundary arguments include characters and strings

Verify's search for examples, and the test grid, run each function on
`'a'`, `"ab"` and `"abc"`, and on tuples that mix strings with other kinds
(`('a', 1)`, `("ab", "c")`), beside the integers and tuples, and on each
character the program writes. This is tooling, not semantics: it changes
which arguments are tried.

### Tuples of unknown length

A skolem known to be a tuple (`tuple[x]`, `x: string`) has a length the
world may not know. The authors' verify keeps such a skolem opaque: indexing
it is `VSkolApply` (one fresh result), and `+` on it is stuck. funl models
its length and items ([verify.md](verify.md#tuples-of-unknown-length)). These
go beyond what Verse's verify models; each is named here.

#### An index into a skolem tuple splits on its bounds

`x[i]` on a skolem first splits it on "is a tuple" (any skolem that may
be one, so `f(g: any)<succeeds> := g[3]` is violated with `f[()]`, where it
was inconclusive). On a tuple it asks `0 <= i < length(x)`: out of
bounds it fails, as on any tuple; in bounds it is the item at i (the one
already read there, or a fresh one). So `f(x: any)<succeeds> := { tuple[x];
x[0] }` is violated, with the example `f[()]`, where `VSkolApply` gives the
call one result and the authors accept it. Their reading is wrong on `()`:
the run fails. Approved by the user. A skolem that is not a tuple is called
as a function, which stays inconclusive ("Inconclusive where verify cannot
be sure"), or, neither a tuple nor a function, is stuck (below).

#### A call to a skolem that is neither a function nor a tuple is stuck

`t[x]` on a skolem that is not a type splits on "is a tuple" (above), then
on "is a function". Neither, it is an integer, a character or a reference,
and the call is blocked for good, as applying one is in a run: so
`f(t: any, x: any)<decides> := t[x]` and `f(g: any)<succeeds> := g[3]` may
get stuck, with the example `0`. The authors' `VSkolApply` gives such a
call one fresh result and accepts. A function stays inconclusive. The
world is not split further among the three kinds: the step is the same for
each. Pre-approved as going beyond Verse's limitations.

#### `+` on skolem tuples appends

`f(p: any, q: any)<decides> := (tuple[p]; tuple[q]; p + q)` is proved: two
skolem tuples append, as two tuples do in a run. The rewriter's `+` on a
skolem takes integers only, so it is stuck there (and funl was stuck too,
"may get stuck (no example found)"). The result keeps its two parts, and
reading or matching it splits on the first part's length; their sum is
never a fact.

#### Lengths, every-item questions and summarised worlds

A tuple of unknown length gets a length skolem in the solver when an
operation needs one, and the every-item question (`string` asks whether
every item is a character; its "no" is an item at an index of its own) has
no counterpart in the rewriter, whose `string` does not exist. Two steps
summarise the tuple (items read at two unknown indices, which the solver does
not count; an append's second part read at a computed index), so such a
world may describe no argument: a finding only such worlds show, with no
concrete run confirming it, is inconclusive rather than violated or stuck
(`summarised`).

#### A for over a skolem tuple is checked once per item kind

Inside verify, `for (c: x) { e }` over a skolem tuple of unknown length,
with a body that makes no choice, runs `e` once on an item of each kind the
items may be, then asks the world whether every item is of a kind whose
round succeeded ([verify.md](verify.md#a-for-over-a-tuple-of-unknown-length)).
The rewriter instead runs one optimistic round: its `x[i]` on the skolem is
`VSkolApply`, one fresh result, so it reads a for over any tuple as one item
of whatever the body needs. That accepts `for (c: x) { int[c] }` declared
`<succeeds>` on `x: tuple`, whose run fails on `((),)`; funl reports it
violated with that example, and proves `<decides>`. The body may choose (an `if`, a
`one`, `|`, an inlined call): each round keeps its alternatives, and the
for ends as its most severe item (fails, gives several results, is stuck,
or succeeds). Such a for waits as a choice does, and holds later choices
back until it ends; a world where it waits is inconclusive. Where verify
ends such a for where a run would go on (it waits, or is stuck only as a
"may"), the for is one of verify's own approximations, as a call waiting
to be taken by its declaration or a Skolemise step is, and a world that
ends in any way while one is unresolved is inconclusive
([verify.md](verify.md#verifys-own-approximations-are-never-evidence)). A kind on which
the body gives several results (or a result beside a stuck alternative) is
not modelled. A for in a function's
tail (MFor) is checked the same way, each round's input an unknown of its
own that must end as the body's value. A round that asks
about a value made inside the for (its item beyond its kind, say), binds a variable outside the for or takes a
call by declaration makes the world inconclusive; one stuck for good on its
item's kind makes the for stuck on such an item, unless an item of a kind
whose round fails fails it (in a function's tail it is inconclusive); and a
world stuck with the for waiting is inconclusive (`for-waits`). A round may take
a call by its declared range and count: a `<decides>` call splits the
round in two cases (it returns, it fails), and where a kind's round fails
in some cases and not others, the world is asked whether the calls fail
the body on no item ("the calls d[c] fail the body on no item of x"; no:
the for fails, on some item of such a kind).
Where every
round gives the same value known before the for, the for's tuple is that
value at each of `x`'s positions, exactly; where the rounds compute values
from their items, it is a summary as long as `x` (`summarised`). A tail `for
(c: x) { c }` (MAll), or `all{ c: x; c }`, gives `x` itself, and one of a
known name that value at each position. Three more, named: rounds per
value cell (a round that compares its item, or `ord` of it, with a constant
is split in two rounds, one per side, each on an item lying in its cell);
the per-cell question "some item of x is … in a..b" (one existential
question per cell some rounds of whose kind end otherwise, never a
disjunctive world); and the interval summary of a tuple's items (per kind,
the values they may still be, kept on the tuple, honoured by items read
later and by witnesses). A comparison against a value from outside the for
stays not modelled. And three for a for with a filter, named: segment
rounds (a round runs the filter and the body as a for of its own, and
gives its item's segment, the results kept for it); the result of a
filtering for as a bounded-length summary (a length of its own, at most
the tuple's, which no argument fixes); and a stuck filter beside a failing
item read as unknown (a round stuck, waiting or with several alternatives
beside one that may fail makes the for wait, since in a run a stuck filter holds back the items
after it). Pre-approved as going beyond Verse's limitations.

## Extensions beyond the authors' implementation

These add what the authors' implementation does not have. Each follows a
source outside it (VC Appendix F, or shipped Verse) and is funl's own design
where that source leaves a choice.

### References

`alloc(v)`, `read(r)` and `write(r, v)` follow VC Appendix F. The authors'
rewriter has no references. funl threads the heap through alternatives,
searches and `for` as the appendix does, and runs reference operations in
program order behind a barrier like the one for choices. Their calls always
give one result or wait, so `alloc(v)`, `read(r)` and `write(r, v)` are not
wrapped in a check.

### Vars

`var x := e` and `set x = e` are built on references. The authors' parser
reads `var x:int = 0` (not `var x := 0`), but their front end stops on it
(`unimp Alloc2`), so Essential Verse runs no var. funl writes `var x := 0`
and reads a var at each use. Neither has compound forms such as
`set x += 1`.

### Heap effects

`<reads>`, `<writes>`, `<allocates>`, `<transacts>` and `<computes>` come from
shipped Verse. They are parsed and accepted on any function, and change
nothing in a run. Verify does not check them, as the authors' front end,
whose core `Effect` has count effects only, does not.

### Inference shown beside the Core

The Core view's inferred shapes and result counts are funl's own design, not
from the references. Nothing is enforced and no verdict uses them; they show
a static reading beside the dynamic one.

## Where funl follows Essential Verse over the VC paper

These are not departures from Essential Verse, but they differ from the VC
paper (ICFP'23) and are easy to mistake for funl's own choices:

- A function unified with an integer or a tuple fails, as Essential Verse's
  EqFail does. VC's u-fail is stuck, which makes failure depend on the order
  of unifications (VC §4.1.1).
- `x = x` holds at once, as Essential Verse's EqVal.
- The program's answers are all its top-level alternatives, as the rewriter's
  Top-choice keeps them; VC takes the first.
- Work runs leftmost first, and the scheduler is not normalizing:
  `loop[()]; fail` runs out of budget, as in the rewriter.
