# Departures from Essential Verse

"Essential Verse" here means the authors' calculus and rewriter
([augustss/verse-semantics](https://github.com/augustss/verse-semantics)):
the language their parser reads, their desugaring produces and their
rewriter runs. funl follows it by default. This page lists the places where
funl does something else. What funl lacks altogether (constructs it does not
read or run) is in [feature-map.md](feature-map.md); this page is about what
it does differently.

The entries fall into four groups, by status:

- [Approved departures](#approved-departures): each is a deliberate choice,
  made with its trade-off stated and approved.
- [Extensions](#extensions-beyond-the-authors-implementation): what funl adds
  where the authors' implementation has nothing, following VC or shipped
  Verse.
- [Recorded as decided in verify](#recorded-as-decided-in-verify): verify's
  design, recorded as decided with no approver named.
- [Differences not yet decided](#differences-not-yet-decided): known
  differences that have no decision yet.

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
arithmetic, comparisons, taking expressions apart) on a scratch copy of the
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

#### A held check is not read

Where a verified function's check ends with no result while a parameter's
match never finishes, the check is verify's, not a run's, and changes how
such a run ends. funl reads no verdict from such a world: it is
inconclusive (`held-ending`, [verify.md](verify.md#what-is-a-call)). For
example, with `nat(n: any)<decides> := { n >= 0; n }`, the function
`g(x: nat)<succeeds> := { int[x]; 1 }` is inconclusive. What the rewriter
gives on such a program is not measured.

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

<a id="design-differences-in-verify"></a>

## Recorded as decided in verify

These are verify's design, recorded as decided in its design notes with no
approver named. Each is described, with its reason, in
[verify.md](verify.md#recorded-as-decided). A _world_ is one copy of a
verification, with the assumptions that led to it.

- A comparison the world's facts already decide does not split the world.
  Verdicts are the same; a discharged copy is a message, not a branch.
- Functions the run never makes are not verified, as in the authors' design,
  and are listed as inconclusive; the authors say nothing of them.
- A stuck world is a verdict of its own, not a rejection like any other.
- Verdicts come from running only: with no fallback and no summaries,
  recursion with no declared range is inconclusive (the rewriter does not
  end), and a budget ends a verification as inconclusive (the tester times
  out).
- A function the run calls before its captures are bound is inconclusive
  (`early-call`).
- A call taken by declaration waits as a choice does: it is taken only once
  the parameter's matches are done and no earlier work may still choose, and
  a stuck world where it waits is inconclusive (`declaration-waits`).

## Differences not yet decided

These differ from Essential Verse, and no decision has been made about them.

### A recursion through an ascription in a branch

`g(n: int)<succeeds> := if (n < 1) then { 0 } else { :int = g(n - 1) }` has
no declared range (its body is not one ascription), so its recursive call is
not taken by its declaration, and verify finds it inconclusive. The rewriter
unfolds the recursion and accepts `g`.

### A skolem applied as a function that is not a type

The authors' rewriter gives a call of a skolem a fresh skolem result
(`VSkolApply`). funl's verify does not model such a call where neither a
function type nor `type` stands for it: `f(t: any, x: any)<decides> := t[x]`
is inconclusive. A call to a type is the approved
[`type` entry](#type-is-a-built-in-type).

### Verify's design not yet decided

These parts of verify's design differ from the authors' and carry no
decision. Each is described in [verify.md](verify.md#not-yet-decided):

- A cut run proves nothing: when the run's step budget cuts it, every
  function is inconclusive.
- The fact solver sharpens bounds with disequalities and keeps bounds on
  sums, differences and products. (On `x + 1 > x` the rewriter rejects from
  an overflow in its solver; funl follows the slides. That is not a
  departure.)
- A call is taken by its declaration only under stated hypotheses, and
  Skolemise is held to the same ones; a statement such as `z: any := (x, 1)`,
  which forgets a tuple, is inconclusive, and a `<fails>` ascription fails.
- A world whose body waits to bind an unknown the parameter's type made is
  inconclusive (`binds-across-check`).
- A function that uses references is inconclusive.
- An `<iterates>` callee is inlined, not taken by its declaration; a call
  holding an unknown is inlined, or given up; a caller of a callee whose
  verdict is inconclusive, or whose results may hold unknowns, is
  inconclusive.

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
