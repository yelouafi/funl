# The funl language

This is the reference for funl's language: what each construct does, how the
machine runs it, and how it relates to Essential Verse. Where funl
deliberately does something else, a one-line pointer leads to
[departures.md](departures.md). The last section describes the browser
debugger. For a gentler introduction, read Part I of the guide, **The
language**, in `learn.html`.

## Terms

- **VC** is the Verse Calculus, the core calculus of the ICFP 2023 paper
  ([doi:10.1145/3607845](https://doi.org/10.1145/3607845)).
- **Essential Verse** is the authors' later calculus and its implementation,
  [augustss/verse-semantics](https://github.com/augustss/verse-semantics):
  a parser, a desugaring, and a rewriter that runs programs. "The reference"
  and "the authors' rewriter" mean that implementation.
- **Rule names** such as MTup, MFUN, MIf, EqVal, EqFail, Norm2, TOfTypeVR or
  `iter(ALL)` are the names of rules in the authors' rewriter; they are
  quoted so a reader can find the rule there.
- **Shipped Verse** is the Verse language as Epic Games released it, for
  Unreal Editor for Fortnite. funl follows it only where Essential Verse has
  nothing to say, and says so.
- **The slides** and **the notes** are Simon Peyton Jones's lecture slides and
  notes on Verse, from his OPLSS 2026 lectures
  (<https://simon.peytonjones.org/oplss-26/>).
- **Stuck** means no work can run: something waits for a value that never
  comes, or a `check` has the wrong number of results. Stuck is neither
  failure (no result) nor running out of the step budget; the three stay
  distinct.

## Running a program

```ts
import { parse, Machine } from "./src/index.ts";

const program = parse("x := (1 | 2); (x, x)");
const result = new Machine(program).run();
console.log(result.answers.map((answer) => answer.text));
// ["(1, 1)", "(2, 2)"]
```

`machine.step()` performs one transition; `machine.snapshot()` exposes
bindings, pending work, and suspension reasons. `machine.run(maxSteps)` runs
with a bounded, resumable budget and returns the trace. Failure, stuck
computation, and an exhausted budget stay distinct.

Programs can also be built as core ASTs, without the parser:

```ts
import { ast, Machine } from "./src/index.ts";

const x = ast.variable("x");
const program = ast.letIn("x", ast.choice(ast.integer(1), ast.integer(2)), ast.tuple(x, x));

const result = new Machine(program).run();
console.log(result.answers.map((answer) => answer.text));
// ["(1, 1)", "(2, 2)"]
```

The examples are in `src/examples.ts` and `src/ui/catalog.ts`, and the
semantic tests start at `src/machine.test.ts`.

## Values, choice and equations

A program is an expression that gives zero or more results, in order. The
values are integers, tuples such as `(1, 2)`, functions, and references
(see [References](#references)).

```text
x := 1 | 2 | 3;
x > 1;
x * 10
```

gives `20` and `30`. `x := e` declares `x` and equates it with `e`. `|` is
ordered choice: the program runs once per alternative, left first, and each
alternative is a separate branch. `;` sequences statements; the value of a
sequence is its last expression. A comparison such as `x > 1` returns its left
operand when it holds and fails otherwise, so it filters. `fail` has no
result, and a failed branch simply contributes none: `fail | 4` gives `4`.

`=` is unification, not assignment. `x := 1; x = 2` fails, and
`exists x, y { (x, y) = (1, 2); x + y }` gives `3`: `exists` declares unknowns,
and an equation between tuples equates their items. Indexing starts at 0:
`(3, 7)[1]` is `7`, and an unknown index tries each position, so
`exists i { (3, 7)[i] }` gives `3` and `7`.

Work on an unknown waits. `exists x { x + 1 }` waits for `x` forever, so the
program is stuck; if a later equation supplies `x`, the addition wakes up.

## Blocks and scope

As in Essential Verse, `x := e` declares `x` for its whole _block_, not just for
the code after it:

```text
y := x + 1;
x := 2;
y
```

returns `3`: `y := x + 1` waits for `x`, like any equation on an unknown. A
block is the program, a choice branch, a function's body, an `if`'s or
`for`'s condition and each of their bodies, or the body of `one`, `all` or
`exists`. Parentheses and braces only group, so `{ x := 1 }; x` sees `x`, while
`(x := 1; x) | (x := 2; x)` declares a separate `x` in each branch. A name may
be declared once per block, as in Verse; a nested block may declare it again,
shadowing the outer one. A block may end with a declaration, whose value is the
value it binds.

A name declared nowhere in scope is an error before the run. funl departs
from Verse here; see
[departures](departures.md#a-name-declared-nowhere-is-an-error).

The Core view places each `exists` around the first statement of its block that
mentions the name. By VC's scope extrusion, `e1; ∃x. e2` is `∃x. (e1; e2)` when
`x` is not in `e1`, so this is the same as an `exists` around the whole block.

## Operators and syntax

The parser preserves source ranges on every AST node. Compound operands, like
`f(1 + 2)`, are named with fresh variables, as VC's desugaring into A-normal
form does. See [parser.md](parser.md) for the syntax, errors and source
ranges.

Operators follow the precedence of the authors' parser. A choice binds tighter
than a comparison or an equation, so `x = 1 | 7` is `x = (1 | 7)` and
`x < 1 | 2` is `x < (1 | 2)`; write `(x = 1) | (x = 2)` for a choice of
equations. Comparisons chain to the right (`0 < x < 20`, `3 > 2 < 5`), except
that a chain the reference parses as a specifier, like `x < y > 0`, is an
error (see [parser.md](parser.md)). `=` associates to the left, and a comma
binds tighter than a semicolon.

`+` also appends two tuples, as the authors' rewriter does:
`(3, 5) + (2, 3)` is `(3, 5, 2, 3)`, and `() + (1,)` is `(1,)`, whatever the
items are, unknowns included. Like the other operators it waits until both
operands are known, so it does not run backwards (`x + (2,) = (1, 2)` stays
stuck, as there), and it is stuck on an integer and a tuple. `-`, `*` and the
comparisons take integers only.

An operator also waits for its operands' statements. In Essential Verse an
operator is a primitive applied to the tuple of its operands, their statements
stay inside that argument, and the primitive runs only once the argument is a
value. So `y: any; 2 = 8 - (3 * y; 3)` is stuck, waiting for `3 * y`, although
the operand's value, `3`, is known; `y: any; x := (3 * y; 3); 2 = 8 - x`
fails, since there the statement belongs to the declaration, outside the
operator. A call does not wait for its argument's statements: `f[(3 * y; 3)]`
runs at once, as the rewriter hands a function its argument with the
statements in it.

A call does not wait for statements in its callee: `y: any; 99 = (3 * y,
2)[1]` runs the call and fails, where Essential Verse is stuck. funl departs
from Verse here; see
[departures](departures.md#a-call-does-not-wait-for-statements-in-its-callee).

Any declaration before a `=>` is the parameter, as in the reference's
`Fun := Def {'=>' Fun}`: `1 | x => x` is `(1 | x) => x`, `x: int => x` and
`:int = 3 => 7` are functions, and `(x: int) where x > 0 => x` takes the
`where` into its parameter. The one exception is a definition:
`f := (x: int) => x + 1` is `f := ((x: int) => x + 1)`. funl departs from
Verse here; see
[departures](departures.md#a-definitions-value-takes-the-whole-function).

funl also accepts a few forms the authors' parser rejects, and rejects a few
it reads:

- `x = :t` as a statement: `x: any; x = :int; x = 3; x` gives `3`
  ([departures](departures.md#a-typed-unknown-on-the-right-of-a-statement)).
- A trailing comma: `(x,)` is the tuple of one item, and funl prints it so
  ([departures](departures.md#a-trailing-comma-and-the-singleton-tuple)).
- A bare block `{…}` and a `set` are operands: `x := {1} | 2`, `1 + {2}`
  ([departures](departures.md#blocks-and-set-as-operands)).
- Effects on a lambda, `(p)<fx> => e`, funl's only way to write an anonymous
  function with effects
  ([departures](departures.md#effects-on-an-anonymous-function)).
- `<open>`, `<closed>` and `<invariant>`, a bracketed definition head,
  `(): int => 7`, and a built-in name as a definition's head are errors
  ([departures](departures.md#forms-the-reference-reads-and-funl-rejects)).

## Local search with `all`

```text
answers := all {
  x := (1 | 2 | 3);
  x > 1;
  x * 10
};
answers
```

This produces one answer, `(20, 30)`. `all` collects successful inner alternatives
in order, retaining duplicates. `all { fail }` returns `()`; a stuck or unfinished
search does not produce a partial tuple. Nested searches retain tuple structure.
The search runs its alternatives head-first, as Essential Verse's `iter(ALL)`:
while its first unfinished alternative waits, the later ones do not run, so
even a divergent later alternative leaves the search waiting rather than out of
steps. The program's own answers come the same way: an answer after a stuck
alternative is never computed.

`all` may read enclosing variables. An outer unknown is **rigid** inside the
search: inner equations must wait for its binding rather than supply one. Local
variables remain flexible, including local variables linked to an outer unknown
(the link does not give permission to bind the outer cell).

```text
exists x, answers {
  answers = all { x = 1; 99 };
  x = 2;
  (x, answers)
}
```

This returns `(2, ())`: the search waits, the outer equation binds x to 2, and
the resumed inner check fails. Changing the outer equation to `x = 1` returns
`(1, (99,))`. The "Local search" and "Outer variables" examples explore these
cases: known inputs, wakeup, rigid checks, outer branch isolation, and a `map`
function over a supplied tuple. See
[machine.md](machine.md#outer-variables).

In the debugger, the search tree shows each `all` as a subtree under the
branch that runs it, and keeps it after collection. One inspector shows the
selected branch at any depth, named by its path such as `Root › all › 1`;
inner branches have their own bindings and tasks. Step follows the inner
scheduler and selects the branch that runs next; Run budgets count inner
transitions too. A search copies outer values in only when its task runs
again; until then an `outer` row also shows the value outside, and a search
blocked on outer input is labelled waiting rather than stuck while the
enclosing branch can still run.

## First result with `one`

```text
one {
  x := (1 | 2 | 3);
  x > 1;
  x
}
```

This returns `2`. The first alternative fails, the second succeeds, and `one`
commits to that answer. Remaining alternatives are pruned: a pruned branch did
not fail a constraint; its work is not needed.

`one { fail }` fails rather than returning `()`. Constraints outside `one` cannot
reopen discarded choices: `x := one { 1 | 2 }; x = 2; x` fails. Put the constraint
inside the search if it should decide which answer wins.

Outer variables are rigid here too. In
`exists x { a := one { (x = 1; 10) | 99 }; x = 2; a }`, the first alternative
waits, then fails once the outer equation supplies 2; the fallback returns 99.
Without the outer equation the search stays stuck. A ready later answer cannot
overtake an unresolved earlier one. Nor can a later choice of the enclosing
code: a waiting `one` is not choice-free (Essential Verse's `iter(IF)`), so in
`exists x { a := one { (x = 1; 10) | 99 }; x = (1 | 2); (x, a) }` the choice
that would supply `x` waits for the `one`, and the program is stuck, as in the
authors' rewriter. Conversely, `one { 42 | (exists x { x + 1 }) }`
returns 42 without running the second alternative. A divergent later alternative
is skipped as well; a divergent earlier alternative still consumes the step budget.

This follows the Verse calculus, sections 2.5–2.6, within funl's sequential
scheduling. The "First result" examples explore these cases.

In the debugger, pruned alternatives show as **Pruned** in the search tree
and stay inspectable, including their pending tasks; a pruned row says
whether it never ran or was cut short. The tree tags the winner **chosen** and
the `one` row reads `picks 2`; while an earlier alternative is unresolved,
later ones read _behind an earlier alternative_. The trace records a separate
**commit** event naming the pruned code (`one commits to 2; prunes 3.`), and
history navigation shows the state before or after pruning. Tree rows show
branch numbers (`1.0`), matching the inspector header and trace.

## Conditionals with `if`

```text
xs := (3, 8, 9);
if (i := (0 | 1 | 2); y := xs[i]; y > 5) then { (i, y) } else { 0 }
```

This returns `(1, 8)`. There are no booleans: a condition succeeds or fails.
`if (x = 0)` checks `x` against 0; it cannot bind an outer `x`, so an unknown `x`
makes the `if` wait rather than take `else`, and, as for `one`, a later choice
waits with it.

The condition runs as its own search, scheduled like `one`: alternatives in
order, committing to the first success and pruning the rest. Variables it
declares, like `i` and `y`, scope over the `then` body (not `else`) and are copied
out of that success. A condition with no success selects `else`. Only that
decision commits; the selected body runs in the enclosing branch. So
`if (x > 1) then { x | x * 10 } else { 0 }` keeps both results, and a failing
`then` body fails the branch instead of falling back to `else`.

VC defines `if` by translation into `one` and functions:
`(one { (condition; _ => thenBody) | (_ => elseBody) })()` (VC §2.5). funl gives
the same results but keeps `if` as its own construct, so the debugger shows the
condition's search (labelled `if`, its branches **Holds** or **Fails** rather
than showing the condition's value, and `→ then` or `→ else` once the `if` has
decided) and a **commit** event such as
`Condition holds with i = 1, y = 8, so if runs then: (i, y).`, never the
functions and call of the translation.

Both bodies need braces, and `else` is required. The authors' parser also
takes `if (c) then 2 else 3`, `if (c) { 2 } else { 3 }`, `else if`, and an `if` with no
`else`, which gives `()` when the condition fails; funl rejects these forms
(see [departures](departures.md#the-forms-of-if)).
The condition is a block (see [Blocks and scope](#blocks-and-scope)), so its
variables may be declared anywhere in it, even after a use, and each once.

## Calls: `f[x]` and `f(x)`

```text
positive(n: any) := { n > 0; n };
positive[5] | positive[-1] | positive(-1)
```

Verse has two ways to call a function, and funl follows it. `f[x]` is the
plain call, which the core runs: like any expression it may fail or give
several results, so `positive[5]` gives `5` and `positive[-1]` fails. `f(x)` is
Essential Verse's `check<succeeds> { f[x] }`: the call's results are collected,
as `all` collects them, and there must be exactly one. That one is the call's
value; with none, or two or more, the check is **stuck**, as in Essential
Verse, whose rewriter has no rule for it. Stuck is not failure: no search
moves past it, so `positive(-1)` leaves the program above stuck after the
answer `5`, and the branch says why: `No runnable work remains:
positive(-1) gave no result, but its results must be exactly one: the
check is stuck.` `one`, `if`, `for`, `all` and `check` wait on it as on any
stuck alternative, and answers before it are kept. The rest of its branch
still runs, so a failure there fails the branch: `check<succeeds>{ fail };
fail` has no answer, as in the rewriter.

`check<fx> { e }` can also be written directly, with four effects:

| Effect     | Results of `e` | Value                                     |
| ---------- | -------------- | ----------------------------------------- |
| `succeeds` | exactly one    | that result                               |
| `decides`  | at most one    | that result, or failure when none         |
| `fails`    | none           | failure                                   |
| `iterates` | any number     | `e`'s results, as `e` gives them: `{ e }` |

`check<iterates> { e }` collects nothing: it is `e`'s block, as the
reference rewriter makes such a check (`mkCheck Iterates blk = mkCrl blk`), so
`one` still stops at its first result and `e` binds what is outside it.
`check<iterates>` is funl's own; see
[departures](departures.md#iterates-on-functions-and-on-check).

Any other count leaves the check stuck, as in the authors' rewriter.
Several arguments go in a tuple either way: `f(a, b)`, `f[a, b]`, and `f[]` or
`f()` for no argument. Compound arguments are named before the check, as the
authors' desugaring pulls them out (`f := e1; a := e2; check<succeeds>{f[a]}`),
so `f(1 | 2)` forks outside the call and gives a result per alternative.

Because a check is a search, it behaves like one. Outer unknowns are rigid
inside it (see [Local search with `all`](#local-search-with-all)), so `f(y)`
cannot bind an unknown `y` that it was given: with
`f(x: any) := { x = 7; x }`, `exists y { f[y]; y }` gives `7`, while
`exists y { f(y); y }` is stuck until something else supplies `y`. Running a
function backwards, a generator, a function that may fail, and a type used as
a filter therefore use `f[x]`, as the examples below do. The check keeps the
writes of its one result, like `one`.

Inside a function, verify checks `f(x)` too, as Verse's verifier does: a case
where the call does not give exactly one result is a finding (see
[Declared effects, checked by verify](#declared-effects-checked-by-verify)).
funl reports the finding and still runs the program; see
[departures](departures.md#findings-are-reported-not-rejected). `alloc`, `read`
and `write` always give exactly one result or wait, so their calls are not
wrapped in a check.

Each `f(x)` runs a nested search, so a step inside deep recursion through
`f(x)` passes through one search per level: a loop of `f(x)` calls gets slower
as it deepens, where `f[x]` does not. Searches may nest at most 200 deep (each
`f(x)`, `all`, `one`, `if` and `for` inside another counts), like a call
stack's limit; deeper, the branch stops with an error that says so. The
`fact` of [Inference](#inference-shown-not-enforced) nests one search per
call through `fact(n - 1)`: `fact(190)` runs, and `fact(210)` stops with that
error. `loop() := loop(); loop()` stops there too, while
`loop[]` runs until its step budget. The limit is funl's own; see
[departures](departures.md#searches-nest-at-most-200-deep).

## Patterns and recursion

```text
range(lo: any, hi: any) := (lo <= hi; next := lo + 1; lo | range[next, hi]);
all { range[1, 3] }
```

This returns `(1, 2, 3)`. A parameter can be a tuple, such as
`(lo: any, hi: any)`, nested tuples, or `()`. As in Essential Verse (MTup), the
function takes one argument, which must equal a tuple of new unknowns, one per
item, before each item is matched against its unknown. An argument of another
shape fails the call `f[x]`, like any failed equation (and leaves `f(x)`
stuck), and an unknown argument becomes a tuple of unknowns.
`(x: any) =>` binds one parameter, and `(x: any,) =>` takes a one-item tuple, as
in tuple syntax. A name may be bound once in a pattern. A bare name, as in
`(x) =>` or `x =>`, does not bind: it is an occurrence of a variable in scope
(see [Type annotations](#type-annotations)).

Functions can call themselves through the variable they are bound to, and with
choice that makes generators. `range` offers `lo` or the rest of the range, and
its guard ends the recursion. An endless generator such as
`from(n: any) := (next := n + 1; n | from[next])` is fine under `one`, which commits
at the first success. Under `all`, `all { x := from[1]; x <= 3; x }` never
finishes: every later value fails the guard, but nothing tells the machine so,
and the run stops at its step budget.

Recursion repeats the same code with fresh variables. The debugger therefore
labels work with the call it belongs to, such as `fact[2]`, on pending tasks
(which then read like a call stack), trace rows, and the `if` or other searches a
call starts. Bindings carry the same label, so the `n` of `fact[3]` and the `n`
of `fact[2]` are told apart; a parameter belongs to the call it is created for.
A fork whose last alternative's own work forks again, as in `a | (b | c)` or a
generator's recursive call, is drawn at the same depth, so a generator's tree
stays flat; a later fork of other pending work, such as a second `for` body's
choice, nests as usual, and repeated choices in branch names are counted:
`1.1.1.1.0` is shown as `1⁴.0`. A search that finished before a fork is the same in
every alternative, so it is drawn once, under that fork; a search each
alternative runs for itself stays under each.

## Loops with `for`

```text
xs := (3, 8, 9);
for (exists i, x { x = xs[i]; x > 4 }) { (i, x) }
```

This returns `((1, 8), (2, 9))`. `for (condition) { body }` runs the body once
for each success of the condition and collects the results, in order, into one
tuple. A failing alternative of the condition is simply skipped:
`for (x := (2 | 3 | 5); x > 2) { x + 1 }` gives `(4, 6)`. With no success the
result is `()`. As in `if`, variables the condition declares scope over the
body, and each body sees those of its own success. Iterating over a tuple needs
no bounds: an unknown index forks over the positions.

VC defines `for` by translation into `all` and functions:
`v := all { condition; _ => body }; map(f => f(), v)` (VC §2.6), and with
effects (Appendix F) by one into `split`, which takes the condition's successes
one at a time. funl follows the second, in the order Essential Verse's
rewriter gives it (`iter(FOR)`). The condition is searched until its
first success; that success's variables pass to the enclosing branch, where its
body runs into the first item; only then does the `for` look for the next
success, and so on until none remain. Because the translation evaluates each
body rather than flattening it, as `map` does and `flatMap` would not, a body
with several results multiplies the tuples instead of lengthening one:
`for (x := (10 | 20)) { x | x + 1 }` gives `(10, 20)`, `(10, 21)`, `(11, 20)`
and `(11, 21)`. The first body forks the branch before the condition finds
`x = 20`, so each fork continues the condition on its own, and the search tree
shows the condition's search under each. A failing body fails the whole `for`;
only the condition filters. Since bodies run as successes appear,
`for (x := from[1]) { x < 0; x }` fails at the first body, although the
condition has no end. The tuple, though, exists only once every body is a
value, as the rewriter conses each body onto it: in
`x: any; ys := for (i := 1 | 2) { x + i }; ys[0] = 5; ys` the sum waits for
`x`, so `ys` never appears, and the program is stuck rather than solving for
`x`. A body whose value is an unknown is done, so
`x: any; ys := for (i := 1 | 2) { if (i = 1) then { x } else { 7 } }; x = ys[1]; ys`
gives `(7, 7)`.

As with `if`, funl keeps `for` as its own construct: the debugger shows the
condition's search (labelled `for`, its branches **Holds** or **Fails**, and
`→ body ×2` once it has decided) and a **commit** event for each success, such
as `Condition holds with i = 1, x = 8, so for runs (i, x) as for #1, then looks
for the next success.` The rest of the condition is then a pending task,
`Next success of …`, after the body's work; once no success remains, a last
commit gives the items, and a task for the tuple waits, `for waits: round 1's
body is unfinished…`, until each round's work is done. Each round's copied
variables, item and body work are labelled like a call, `for #1`, `for #2`,
and inside a call `fact[2] › for #1`.

The body needs braces, as in the authors' parser (which also has
`for (c) do e`, though their front end cannot run it). `for (x : xs) { e }`
runs over a tuple's items, as in Verse: `x: xs` is `x := :xs`, and applying a
tuple to an unknown gives its items as a choice, so
`for (x : (5, 6, 7)) { x + 1 }` gives `(6, 7, 8)`.

## Order of work

### Running backwards

A function's parameters are ordinary logical variables, so a call can receive
unknowns and be constrained by a known result. With lists as nested pairs ending
in `()`, `(1, (2, ()))` for [1, 2], append is

```text
append(xs: any, ys: any) :=
  (xs = (); ys) | (exists h, t { xs = (h, t); r := append[t, ys]; (h, r) });
```

Forwards, `append[(1, (2, ())), (3, ())]` is `(1, (2, (3, ())))`. Backwards,
`exists a, b { w = append[a, b]; (a, b) }` with `w = (1, (2, ()))` asks which
two lists join to make `w`, and finds all three splits in order.

This needs a scheduling choice. Each call forks over the two shapes of `xs`,
and the check that rejects a split longer than `w`, the result `(h, r)` meeting
the known destination, comes after the recursive call. Depth-first leftmost
order would unfold that call, and fork again, before ever reaching the check,
so the search never ends.

So before a fork, the machine tries the later work that cannot fork, call a
function or start a search (unifications, arithmetic, comparisons, type
checks, `ord[c]`, and taking expressions apart) on a scratch copy of the branch. The fork would copy that
work into every alternative, and alternatives only add bindings, so if it fails
on the copy it fails in each of them (with one exception, below): the branch
fails at once, with a
`Fork skipped: a later check fails in every alternative.` step.

One binding an alternative may add is not like the others: it may make an
unknown an alias of a rigid outer one (inside a search, an unknown from
outside), and work that binds the unknown on the copy then waits in that
alternative instead of failing; so may work the check does not run (a later
call, choice or search, work that waits, such as a var's read waiting its
turn). So where the alternatives or that work reach a rigid unknown, the check
stops at the first later step that binds an unknown they reach, and concludes
nothing past it: `x: any; all{ v := (x | x); v = 1; v = 2 }; 5` is stuck, as
in Essential Verse. Otherwise the copy is discarded and the fork runs, so
programs that never hit such a failure keep the same trace. Applying that work
for real instead would let its bindings wake earlier work, such as a waiting
search, with values the alternatives never give it.

VC's rewrite rules may apply in any order, so this is an admissible strategy,
but Essential Verse's rewriter takes the leftmost redex first and has no such
check. funl departs from Verse here, with results in both directions; see
[departures](departures.md#the-check-ahead-of-a-fork).

The check relies on failure not depending on the order of unifications. So a
function unified with an integer or a tuple fails, as in Essential Verse,
whose EqFail fails any two values with different heads. VC's rule u-fail
(§3.2) gets stuck instead, refusing to compare a lambda with anything, and
§4.1.1 shows the cost: failure then depends on order. In
`exists x, y { x = ((n: any) => n); y = x; y = (y,) }`, substituting `y = x`
first reaches `x = (x,)`, which fails VC's occurs check, while substituting
`x` first reaches `((n: any) => n) = (((n: any) => n),)`, which is stuck. VC
proves its results only for programs that never attempt such a unification, so
those programs give the same answers in funl; funl also gives an
order-independent answer to the others: failure, as Essential Verse does.
Comparing two different functions waits, as in VC; a function equals itself,
as in Essential Verse (EqVal). Two different closures written alike are not
equal in funl; see
[departures](departures.md#functions-written-alike-are-not-equal).

### Which choice forks first

Choices fork in the order of Essential Verse's rewriter: the leftmost work runs
first, and a choice forks once everything before it is waiting and
choice-free. A call or an index whose function or tuple is still unknown is
choice-free, so a later choice goes first:

```text
exists f, a, b {
  a = f[0];
  b = (10 | 20);
  f = ((ignored: any) => (1 | 2));
  (a, b)
}
```

gives `(1, 10)`, `(2, 10)`, `(1, 20)`, `(2, 20)`: `b` forks while `f[0]` waits,
and each branch then binds `f` and calls it. A started `for`, an `all` and a
`check` are choice-free too; a waiting `if` or `one` is not, so a later choice
waits for it (see [`one`](#first-result-with-one)). In a program that mentions
references, work that may use them also holds later reference operations back
(see [References](#references)); a program that mentions none has no such
order.

### What the scheduler cannot find

The check above handles one pattern, not the general problem. VC's rewrite
rules may fire in any order (§3.7); the paper calls a strategy _normalizing_ if
it reaches a result whenever some order would, and conjectures that a _fair_
strategy, taking turns between pending work so none starves, is normalizing.
Its own example: `(loop⟨⟩; fail)` and `(fail; loop⟨⟩)` should both fail.

funl's scheduler is not normalizing, and neither is Essential Verse's
rewriter. The example "A loop hides a failure" is

```text
loop(u: any) := loop[u];
loop[()];
fail
```

The leftmost task, `loop[()]`, always makes progress, so `fail` never runs and
the program stops at its step budget instead of failing; there is no fork for
the check above to act on. With the lines swapped it fails at once. This is a
deliberate trade-off. Leftmost-first runs work roughly in source order and
follows one alternative to its end before the next, so each step is
predictable from the code. A fair scheduler would interleave unrelated tasks,
making traces correct but hard to follow. The cost is that the order of work,
which VC leaves to the strategy, can decide whether a program fails or runs
out of budget.

## Types as checks

```text
xs := (8, 4, 7);
exists i { int[i]; i > 0; xs[i] }
```

This returns `4` and `7`. The VC paper suggests (§8) that Verse's types can be
represented at run time by partial identity functions: identity for the values
of the type, failure otherwise. funl's built-in checking types are `int`,
`tuple` and `type`. `int[3]` returns `3`, while `int[(1, 2)]` and
`int[(n: any) => n]` fail, so a type check is an ordinary call and a failed
check an ordinary failure: `x := (1 | (2, 3) | 4); int[x]` keeps `1` and `4`,
exactly as a comparison would filter. `tuple` checks only the shape, so
`tuple[(a, 2)]` holds with `a` unknown. Written `int((1, 2))`, the call must
succeed, so the check is stuck.

An unknown argument waits, like `isInt[y]` in the Verse lecture notes. In the
program above, `int[i]` neither fails nor enumerates the integers; it suspends
with `i > 0` until `xs[i]` forks over the positions, and in each branch both
checks wake with `i` known. The notes write this as `i:int; i > 0; as[i]`. A
check that never learns its argument leaves the program stuck. Only the check
waits: as in Essential Verse's prelude, where `int` is `λp. isInt[p]; p`, a
type is a _visible_ partial identity that returns an unknown argument at once.
So `exists x { y := int[x]; y = 3; x }` returns `3`: `y` is `x` immediately, and
the check wakes when `y = 3` gives both a value. A function you write is visible
only if it returns its argument apart from its checks: `(n: any) => { n >= 0; n }` is,
but `(n: any) => n >= 0` is not, because `>=` waits for `n` before returning it. A type
check never forks, so it does not hold back a later choice, and a fork's check ahead
(see [Running backwards](#running-backwards)) can run it.

Types are values. `int` can be bound, passed and applied like any function, and
any function that returns its argument or fails works the same way:

```text
keep(t: type, xs: any) := for (exists i, x { x = xs[i]; t[x] }) { x };
nat(n: any) := { int[n]; n >= 0 };
mixed := (3, (1, 2), -1, 5);
keep(int, mixed) | keep(nat, mixed)
```

gives `(3, -1, 5)` and `(3, 5)`. As with closures, a type never equals data, so
`x := int; x = 3` fails, as in Essential Verse (VC would be stuck; see
[Running backwards](#running-backwards)), and comparing two different
functions is unsupported (`int = int` holds). The names `int`, `tuple`, `any`
and `type` are reserved.

A character is a single code point, written `'a'`, and a string `"ab"` is the
tuple of its characters. Characters compare only for equality, as in
Essential Verse; the built-in `ord` gives a character's code point, an
integer, which integers compare: `ord['a']` is `97`, and `isDigit(c: char)
:= { ord(c) >= ord('0'); ord(c) <= ord('9'); c }` keeps the digits. `ord`
is stuck on anything that is not a character, waits for an unknown
argument, and does not run backwards: `ord[c] = 97` does not bind `c`. It is
funl's own, and reserved, like `int` (see
[departures](departures.md#an-ord-built-in)).

Verse also checks types statically and rejects a program that fails the
check; funl's verify checks the types a function declares and reports findings
without rejecting the program (see
[departures](departures.md#findings-are-reported-not-rejected)). `tuple` is a
funl built-in (see [departures](departures.md#tuple-is-a-built-in-type)).
`any` is the type of every value, as Essential Verse's prelude
`any(x:any) := x`: `any[v]` returns `v` at once, known or not, and never fails
or waits.

`type` is the type of types: `type[v]` returns `v` when `v` is a function, a
closure, a built-in (`int`, `alloc`, `type` itself) or a `type{…}`, and fails
on an integer, a tuple (including `()`, though a tuple can be indexed) and a
reference. A type gives at most one result, so `type` also fails on a
function declared `<iterates>`: with `two(x: any)<iterates> := x | x`,
`type[two]` fails. Like `int`, it returns an unknown at once and its check
waits. So `t: type` declares a type parameter, and `t[x]` applies it.
Essential Verse's prelude has no `type`; funl departs from it and follows
shipped Verse (see [departures](departures.md#type-is-a-built-in-type)).
Verify takes a call `t[x]` to such a `t` as a `<decides>` call, assuming a
call to a type gives at most one result: `f(t: type, x: any)<succeeds> := t[x]` is
violated, since `t` may reject `x`. Nothing is known of the result, so
`f(t: type, x: any)<decides> := t[x]` is inconclusive. `type` followed by
`{` is always `type{…}`: no other reading of `type {` parses.

## Type annotations

```text
xs := (3, 7, 4);
i: int;
i > 0;
xs[i]
```

This returns `7` and `4`. Verse writes types in annotations. funl follows
Essential Verse (see [parser.md](parser.md)), where an annotation is a
match: `x: t` means `x := :t`, and matching a value `u` against `:t` applies
`t` to it, so `x` is the type's result, `x = t[u]`. A declaration
`x: t; rest` matches a new unknown, written `x'` in the Core view:
`exists x, x' { x = t[x']; rest }`. For `int` the result is the argument, so
`i` and `i'` become one unknown and the program above is the one in the
previous section. A declaration can appear wherever `x := e` can, including
`if` and `for` conditions.

A function's parameter is a term matched against the argument, as in Essential
Verse, where `function(p){b}` is `λu. u ⇝ p; b`. Any expression can be the
term. funl compiles the match into the function's core form: a single name
for the argument, and statements at the start of the body.

| Parameter item | Matches the argument's part `u` by                          |
| -------------- | ----------------------------------------------------------- |
| `x`            | `u = x`: an occurrence of the `x` in scope, binding nothing |
| `(t1, t2)`     | `u = (u1, u2)`, then `t1` matched on `u1`, `t2` on `u2`     |
| `x: t`         | `x = t[x']`, where `x'` is `u` (`x: any` included)          |
| `:t`           | `t[u]`, binding nothing (`:any` included)                   |
| `x := e`       | `x = (u ⇝ e)`: for an `e` computed, `x = (u = e; u)`        |
| `3`            | `u = 3`                                                     |
| `p where c`    | matching `p`, then running `c`                              |
| any other term | the match below, as for `x := e`                            |

So `succ(x: int) := x + 1` means, in essence,
`succ := (x': any) => exists x { x = int[x']; x + 1 }`: a call outside the
function's domain fails, and `succ[(1, 2)]` gives no result (`succ((1, 2))`
is stuck). The type is applied with the plain `t[u]`, as Essential Verse
matches `:t` in a domain. A tuple is Essential Verse's MTup:
`(x: int, y: any) => y` means, in essence,
`('1: any) => exists x, y, x', y' { '1 = (x', y'); x = int[x']; y = any[y']; y }`.
The matches run left to right, and a tuple's split comes before its items'.
Unnamed parts are written `'1`, `'2`, … in the Core view. Neither form can be
written in source, so these names never clash with yours.

The Core view shows two more statements in every function, both from MFUN
(see [Function types](#function-types)): the parameter's value is bound to a
name, and the body is matched against a result `'u1`. For the tuple above it
prints

```text
('1: any) => {
  exists x, y, x', y', '2, 'u1 {
    '1 = (x', y');
    x = int[x'];
    y = any[y'];
    '2 = (x, y);
    'u1 = y;
    'u1
  }
}
```

with each `exists` on a line of its own.

Only `x: t` and `x := e` bind. A bare name is an occurrence, as in the
authors' rewriter: with `x := 3; f(x) := x + 1`, `f[3]` gives `4` and
`f[5]` fails, since the domain is `{3}`. A name in a parameter that is not in
scope is rejected before the program runs, at the name, with a hint to write
`x: any`. `x => e` without parentheses is the same occurrence. `x: any` is the
way to bind any value, lowered as any `x: t` is: `x = any[x']`, which binds `x`
to the part. `_` is the wildcard (MWild): it matches any part and binds nothing, so
`(_, y: int) => y` takes a pair and returns its second item. Elsewhere `_` is
a new unknown, like `:any`. The Core view writes each core binder as
`x: any`, as the authors' desugaring does, so `(x: int) => e` shows as
`(x': any) => exists x { … }` and the Core view stays a program that parses.

Other terms are matched as in Essential Verse. `(1 | 2) => 77` accepts `1` and
`2`, so `all{ y: int; f[y]; y }` gives `(1, 2)`. In
`(x > 7; x: int) => x + 1`, `x > 7` runs as it is and the argument is matched
against `x: int`, so the call on `9` gives `10` and the one on `5` fails.
`p where c` matches `p` and then runs `c` (MWhere: `w := (u ⇝ p); c; w`), and
the names `c` declares scope over the body: `f(x: int where y := 2 * x) := y`
gives `6` for `f[3]`. As in the reference parser, `where` is looser than a
choice and an annotation, and the value of `:=` includes it, so
`x := 1 | 2 where c` is `x := ((1 | 2) where c)` and `x: int where c` is
`(x: int) where c`. Its right side is a list of statements separated by
commas, so in `(x: int where x > 0, y: int)` the `y: int` belongs to the
condition, not to a second parameter; put `where` last, or write the condition
as a block, `(x: int where {x > 0}, y: int)`. As an expression,
`e1 where e2` gives `e1`'s value once `e2` holds.

The type is any expression, so user-defined types and type parameters work:

```text
nat(n: int) := n >= 0;
swap(t: type, x: t, y: t) := (y, x);
```

`(k: nat) => k * 2` rejects `-1`, and `swap[int, 1, (2,)]` fails because the
annotation uses the `t` the caller passed, as in shipped Verse's
`swap(t:type, x:t, y:t)`. Since `x` is the type's result, a declaration
`x: nat; x = 3` needs the visible form `nat(n: int) := { n >= 0; n }`; with
`n >= 0` alone, `x` stays unknown and the program is stuck, as it would be in
Essential Verse. The same holds for a parameter whose argument is still unknown
when the call matches it, as in `f[u]` with `u` given later through the result;
a known argument is checked either way. A type that changes its argument shows
it: with `succ(n: int) := n + 1`, `((x: succ) => x)(3)` gives `4`. A parameter
can also relate parts: `(x: int, y := x + 1) => (x, y)` accepts `(1, 2)` and
rejects `(1, 5)`. The trace locates each match on its annotation, so `x: int`
itself lights up when it runs.

### Function types

```text
twice(f: type{(:int) => :int}, x: int) := f[f[x]];
twice[((n: any) => n + 1), 3] | twice[((n: any) => (n, n)), 3]
```

This returns `5`. A function's type cannot be checked when the function
arrives: whether `(n: any) => (n, n)` maps integers to integers shows only when it is
called. Essential Verse therefore checks it as a contract, in the style of
Findler and Felleisen, and funl follows its rule MFUN. `type{t}` is
`function(x := t){x}`, a type whose check matches the argument against the
term `t`. Matching a value `f` against a function term `(at) => bt` wraps it:

```text
λu. p := (u ⇝ at); q := f[p]; q ⇝ bt
```

The wrapper matches its argument against the domain `at`, binds `p` to the
match's value, calls `f` on it with the plain `f[p]`, and matches the result
`q` against the range `bt`. In a range `:t` is not a call: it is Essential
Verse's assertion `q |> t` (OfType, with the function type's effect: `q |><decides> t`
under `<decides>`), the claim that `q` has type `t`. Run outside a
verification, the authors' rewriter reduces the assertion to the call `t[q]`,
and so does funl, so the result is checked at each call; only verify treats an
assertion apart (see
[Declared effects, checked by verify](#declared-effects-checked-by-verify)). So
`type{(:int) => :int}`, as `function(x := (:int) => :int){x}`, compiles to
`('u1: any) => { 'u4 = ('u3 = (('1: any) => { '2 = int['1]; 'u5 = 'u1['2]; 'u5 |> int })); 'u3 }`:
x is `'u3`, the wrapper, and `'u4` is MFun's `p`, which every function binds to
its parameter's value even when nothing uses it. In the wrapper `p` is `'2`,
the value of the domain's match, and `f` is called on it. `f: type{…}` binds `f` to the
wrapper, the type's result. The checks run at each call and show in
the trace; above, the second call fails when the wrapped function's first
result, `(3, 3)`, is not an integer. A parameter `g := (x: int) => x + 1` is the
same match, so `g` must be a function whose result equals `x + 1`.

`type{t}` takes any term: `type{0 | 1}` accepts `0` and `1`, `type{:int}` is
`int`, and `type{(:int, :int)}` accepts pairs of integers. A tuple or a choice
matches part by part, so a function inside one is wrapped too:
`type{((:int) => :int,)}` wraps the function in a one-item tuple. `type{t}` is
itself a function term, so `type{type{0}}` wraps a function whose argument and
result must be `0`. Matching follows the term's structure as Essential Verse's
rules do: a definition `x := t` binds `x` to the match against `t` (MDEF),
an annotation `x: t` is `x := :t`, so `x` is `t` applied to the value, a tuple
matches item by item, rejecting a wrong item before computing later ones
(MTUP), an equation matches both sides and unifies the results, a
sequence, block or `var` matches through its last expression (MSemi), and a
choice matches either branch (MChoice), whatever the branches are: `1 | 2`
is `(u ⇝ 1) | (u ⇝ 2)`, not `u = (1 | 2)`. An `if` computes its condition
and matches the branch it takes (MIf), so with
`f(g := if (1 = 1) then { (:int) => :int } else { 0 }) := g[3]`,
`f[(x: int) => x + 1]` gives `4`: `g` is the wrapped function. A `for`
matches a tuple with one item per success of its condition, each item
matched against the body in the context of its success (MFor), so
`(gs := for (1 | 2) { (:int) => :int }) => gs[1][3]` takes a pair of
functions and a tuple of another length fails. As in the reference, each
success of the condition takes a fresh unknown for the next item and matches
it against the body before the condition's next success; only once the
condition has no success left must the value be the tuple of those unknowns,
so an unknown argument becomes a tuple of the right length, and a tuple of the
wrong length fails only then. A name as the body,
`for (t0) { i }`, is `u = all{ t0; i }` (MAll). `fail` matches nothing. A name,
an integer, a call or an operator, a `check` (MCheck: `u = check<fx>{t}`,
`check<iterates>` included) and `all` are computed and must equal the value.
`one{e}` is Essential Verse's `if (x := e) then x else fail`, so it is matched
by MIf: `e` is computed, and the value must equal its first result. `:t` is
also an expression, an unknown of type `t` (`∃u. u ⇝ :t`, which applies `t` to
`u`).

A function's body is matched against its result in the range, as `bt` is, so
there `:t` is the assertion: `(:int) => :int` is
`('1: any) => { '2 = int['1]; exists 'u1 { 'u1 |> int } }`, a function that
returns an unknown integer, its check waiting until the integer is known. The
same holds of `:t` wherever the body's match reaches it: the items of a tuple,
the branches of a choice or an `if`, the last expression of a block, a
definition `y := :t` or an annotation `y: t`. Every body is written as that
match, as the reference's matchFun does: a body whose rule is an equation is
`'u1 = e; 'u1`, and a tuple body is MTup on the result.

A program is a term too, and an equation in it is matched as one (Essential
Verse's MUnif): `x = t` matches `t` against `x`, so a tuple binds `x` to a
tuple of new parts before its items meet them. `x: any; x = ((x,),); x[0] = 9`
fails, as in the rewriter: `x` is `('u2,)` before `'u2` meets `(x,)`, and
`x[0] = 9` then compares `9` with a tuple. Computing `((x,),)` first would leave
the equation stuck on `x`, and the program with it. Only such equations
change (a side with a tuple, a `:t`, a `for`, another
equation); the rest compute as written, which is what matching a term
against a new unknown gives. That shortcut departs from Verse, which matches
every equation; see
[departures](departures.md#equations-are-written-as-matches-only-where-it-matters).
An equation reached on the right is split, as the rewriter's Norm2 does:
`x = (a = b)` is `x = (x ⇝ a); x = (x ⇝ b)`, so the two parts meet `x` each,
not each other, and so through what hands the value on: a block's last
statement, the branches of a choice or an `if`, an `exists`, and a definition
(`x = (k := e)` is `x = k; x = (x ⇝ e)`), in a statement as in a function
body's last expression or a parameter. And as Essential Verse's EqVal, equal
values unify: `x = x` holds at once, and so does a function compared with
itself.

`(:t) = e` and `(x: t) = e` are not equations, as in Essential Verse (DSTY,
DSWILD2): they are the ascription `e |> t` and the typed definition `x := e |>
t`. Matched in a domain (a statement, a parameter) it runs `y := e;
check<succeeds>{ t[y] }; y |> t`, so `:int = (1, 2)` fails (the assertion,
`int[(1, 2)]`, fails beside the stuck check); matched in a range (a function's
body) it ends with the check, so `f(y: any) := (:int = y); f[()]` is stuck.
Its match ignores the value it is matched against: `f((a: any) = 3) := a;
f[7]` gives `3`.

Outside its verifier, Essential Verse ignores a contract's effect
(`<succeeds>` for `=>`, when none is written), and so does funl. The
`verify{}` that MFUN also produces is run by the verifying run (see
[Declared effects, checked by verify](#declared-effects-checked-by-verify)): a
function of the type is checked where a known one meets it. funl has no `->`
notation.

As in the reference parser, `:=` and `:` declare at the level of a
statement: in tuple items, call arguments, parameters, a `:=`'s value and a
function's body. Inside an operator they need parentheses: `1 + (x := 2)`.
`x: t = e` is `(x: t) = e`, an ascription, and so is `x: t := e`, as in
Essential Verse (DSTY); a function's range is written after its parameter
(see [Calls and declared ranges](#calls-and-declared-ranges)).

Inside a parameter's parentheses, as anywhere, `,` binds tighter than `;`
(`List := Commas {; Commas}`), so `(x: int, y > 7; y: int)` is the one term
`(x: int, y > 7); y: int`, which takes one argument.

## Inference, shown not enforced

The Core view infers, for each node, the **shape** of its values and how many
**results** it can give. Nothing is enforced: a program runs the same whether
inference likes it or not. The analysis shows a static reading beside the
dynamic one. It is funl's own design, not from the references (see
[departures](departures.md#inference-shown-beside-the-core)). It sits beside
verify, which runs on the machine
([below](#declared-effects-checked-by-verify)), as a view of the Core, and
feeds no verdict.

```text
fact(n: any) := if (n = 0) then { 1 } else { n * fact(n - 1) };
fact(5)
```

Clicking `n = 0` shows `int · decides`, the recursive `check` shows
`int · succeeds`, and the whole program shows `int · succeeds · fact: function`.

- **Shapes are sets of values**, as Verse's types are: `int`, tuples such as
  `(int, int)`, `[]int` for tuples of any length, `function`, `ref(int)`,
  unions such as `int | (int, int)`, `any` and `none`. A choice joins shapes;
  an equation narrows a variable to the values both sides allow (a meet), so
  `x := 1 | (2, 3); x + 1` leaves `x: int`. An equation whose sides cannot
  meet shows `fails`.
- **Counts are ranges** `min..max`, named with Verse's effects where one fits:
  `fails` (0), `decides` (0..1) and `succeeds` (1). A choice adds counts and a
  sequence multiplies them; an equation that binds a fresh variable succeeds,
  and any other equation decides. `all` succeeds; `one` succeeds or decides.
  A `check` whose body's count may be wrong is noted `may get stuck`, and listed
  with the diagnostics.
- **Functions show their signature**, joined over the calls analyzed, with
  the effect after the parameters as Verse writes it:
  `positive(n: any) := { n > 0; n }` is `(int)<decides> => int`, and `fact` is
  `(int)<succeeds> => int`. A function no call reaches takes `any`.
- **Calls are analyzed per call site**: a known function's body is analyzed
  again with that call's argument shape, so `id(x: any) := x; id[3]` is `int`.
  A recursive call iterates to a fixpoint from "no result yet", widening a
  growing count to ∞, so `fact` succeeds and `nat(n: any) := n | nat[n + 1]`
  gives `1..∞`. A function that no call reaches is analyzed with `any`.
- **Values keep their identity.** The analysis unifies terms as the machine
  does: a fresh variable takes a value, two unknowns are linked, tuples unify
  item by item, and `x = (x,)` gives no result (the machine holds it for
  good, as Essential Verse, which has no occurs check, does). So
  `id(x: any) := x; exists i { j := id[i]; (3, 7)[j] }` still forks over both
  positions. A variable bound on one path of a choice and not the other is
  _unsure_, and only decides. So is a binding to a value known only by its
  shape, such as a reference's content or a join of different paths, since
  it may hide an unknown.
- **References are allocation sites.** A var's content is the join of every
  value written to it anywhere, so `var c := 0; set c = (1, 2); c` shows
  `int | (int, int)`. That ignores order, which ordered choice, `all`, `for`
  and recursion all change, so it holds for any of them.

It follows evaluation order, not suspension: a variable used before the
equation that binds it shows what is known at that point. Divergence and stuck
work are not results, so `loop(x: any) := loop[x]` shows `no result`. Inside a
nested search, the enclosing search's unknowns are rigid, as in the machine, so
an equation on one only decides. Tests check that every catalog example's
answers fall within its inferred count.

The analysis keeps facts about integers too, joined where paths meet, and
shows them on the line under the Core view, as `n ≥ 1` for a node after
`n > 0`.

## Declared effects, checked by verify

```text
positive(n: int)<decides> := { n > 0; n };
safe(n: int)<succeeds> := { n > 0; n };
positive[-1] | safe[3]
```

A function may declare its effect after its parameter, as Essential Verse's
`function(at)<fx>{bt}` does: `<succeeds>` (exactly one result), `<decides>`
(at most one), `<fails>` (none) or `<iterates>` (any number), the reference
rewriter's four. `<iterates>` on a function is funl's own (see
[departures](departures.md#iterates-on-functions-and-on-check)).
**A function with no count effect is `<succeeds>`**, as in Verse: the
reference rewriter makes `x => e` a function with effSucceeds and verifies it,
so `three(n: int) := { n = 3; n }` is rejected (it may fail) and
`id(n: int) := n` accepted. The same holds of a function type,
`type{(:int) => :int}`. A type or a filter is therefore written `<decides>`, a
generator or a relation that gives any number of results `<iterates>`. The
declaration does not change a run, as in the authors' rewriter, which ignores
`<fx>` outside verify, with one exception of funl's: `type[f]` fails when `f`
is declared `<iterates>`. This program gives `3`.

Verify checks it, and its findings are diagnostics; the program runs
regardless (see [departures](departures.md#findings-are-reported-not-rejected)).
Verify is a mode of the machine, as in the authors' design
([verify.md](verify.md)): as their `verify(u){ u ⇝ at; check<fx>{…} }`, where
the machine makes a function with a count effect (every function term,
written or not) it also runs it on an unknown argument `u`, a skolem: an
unknown constant, ground, which nothing binds. The parameter's matches are
outside the check, so `(n: int)` failing on a non-integer is not a violation.
Here `safe` gets `declared <succeeds>, but this function may fail` at `n > 0`,
when `n ≤ 0`, e.g. `safe[0]`. Without `<succeeds>` written the finding reads
`a function with no effect is <succeeds>, but this one may fail`.

- **Worlds.** A test the unknown would decide (`n > 0`) splits the
  verification in two, one copy per answer; a copy is a world, and what it
  assumes is its path condition. The machine asks before it splits, so a
  test the assumptions imply runs on. A world whose assumptions cannot hold
  together is discharged. It is the world that splits, not the search the
  test sits in, so `if`, `one`, `all` and `for` see a definite answer.
- **Verdicts.** Proved: every world keeps the effect. Violated: some world
  gives a count the effect does not allow (`may fail`, `may give several
  results`). Stuck (`may get stuck`): some world cannot finish, as a run on
  those arguments cannot. That covers work waiting for good
  (`f(x: any)<succeeds> := x + 1` on `()`), a broken check
  (`b(x: int)<succeeds> := { check<succeeds>{ x > 0 }; x }`), and a result
  outside a declared range, be it in the body or in the parameter's type,
  which is run where the call is (a type that declares its effect and range
  answers for itself, like a callee taken by its declaration). `<iterates>`
  allows every count, so only a stuck world is found against it.
  Inconclusive: a budget ran out (a verification's, or the
  run's own: a run cut by its step budget proves nothing, of any function),
  the body does something the mode does not model (references, a call to an
  unknown function with no function type and not a type), it takes for a known
  value the result of a function argument that may hold unknowns, or the run
  calls the function while
  something it captures is still unknown. The row says why. Running is the
  only verifier: a function it cannot decide stays inconclusive, as a verify
  block that does not reduce is rejected in the authors' design.
- **Findings.** A finding names the step that failed, the arguments it
  happens on and a call that shows it. The call is always one the ordinary
  machine was run on and seen to do it: drawn from the path condition and
  then run, or found by running the function over a grid of arguments. A
  function type, or a function not defined at top level, cannot be run so
  and has no example. With none it reads `may fail (no example found)`: the
  facts keep only bounds of a product, so a path may be one no argument
  takes.
- **Failure contexts.** A failure an `if` or `for` condition, `one`, `all` or
  `check` consumes never reaches the function's check, so
  `if (n > 0) then { n } else { 0 }` succeeds while `n > 0` alone may fail.
- **Ground arguments, and calls with others.** What is proved holds for
  ground arguments, as the skolem is. Only functions get verdicts: a call
  outside any function is not checked. So
  `f(i: int)<decides> := (3, 7)[i]; exists i { f[i] }` gives two
  results, `f` is proved, and nothing is listed.
- **Function types.** `f: type{(:int) => :int}` wraps f in a contract.
  Verifying a function that takes f, f is unknown, and verify assumes it
  keeps its type, as the authors' verify does for a skolem function: a call
  to it has the type's effect, and its result is an unknown the type's range
  accepts. So `twice` above, with `f[f[x]]`, is proved. With
  `type{(:int)<decides> => :int}`, `twice` is violated, since `f[x]` may
  fail; declared `<decides>` itself, it is inconclusive, and its row says
  why. The type is checked
  instead where a known function meets it, and the finding reads
  `a function type with no effect is <succeeds>, but a function of this type
  may fail` for a type with no effect written.
- **`f(x)` is checked too**: it is `check<succeeds>{f[x]}`. Inside a verified
  function a world where it breaks makes the function stuck; outside one it
  is only run.
- **Every function is verified, as in Verse**, where the program's run makes
  it, as the authors' rewriter adds a `verify` where a function term is
  matched: a function made only inside another function's body, or only on a
  path that fails first, is not verified there either. funl lists it as
  inconclusive ("not verified on its own"); the rewriter says nothing of it
  (see [departures](departures.md#how-verify-reports)). Code outside any
  function may still fail anywhere.
- **`check<iterates>{e}`** allows any count, and is `e`'s block: nothing is
  collected, as the reference rewriter makes such a check. An `<iterates>`
  function's own verification still collects its body's results, so every
  alternative is run and a stuck or broken one is found.

In the debugger each function has a row under the program with its
verdict, its findings, the callees it relies on and a **Step** button, which
runs that verification in the machine beside the program: the `verify`
search's branches are the worlds, and an edge is an assumption. The examples
under "Verify by running" start there.

### Facts about integers

```text
g(x: int)<succeeds> := if (x > 5) then { x > 3; x } else { 0 };
g[7]
```

A world's facts relate unknown integers by equalities and bounds on
differences (`x - y ≤ k`), kept by a small solver (`src/solver.ts`). An
unknown integer is a symbol plus an offset, so `x + 1 > x` needs no fact. A
comparison asks the facts whether it surely holds, surely fails or neither;
only the last splits the world. Here the world that assumed `x > 5` already
has `x > 3`, and `g` is proved with three worlds: `5 < x`, `x ≤ 5`, and `x`
not an integer, which the parameter rejects.

- **Assumptions are about constants**, so they hold everywhere in their
  world: there is no place where a fact stops. `all { x > 5; x }; x > 3` is
  flagged because the world of `x ≤ 3` has no result, not because a fact
  escaped.
- **What a world assumes besides:** what each unknown may still be (integer,
  tuple, function, reference), the items of one assumed to be a tuple, and
  whether a `<decides>` call taken by its declaration returned.
- **Sharpening and arithmetic.** A disequality sharpens a bound it sits on,
  so `n ≥ 0` and `n ≠ 0` give `n ≥ 1`. A sum, difference or product of
  unknowns is a new unknown with the bounds its operands' bounds give, so
  `x * 2 >= x` is proved for a natural `x`. The authors' solver does neither
  (see [departures](departures.md#a-sharper-solver)).
- **Case splits.** `one{ (x > 5; 1) | (x <= 5; 2) }` is proved: each world
  has one result. The analysis, which joins the two alternatives, would flag
  it; this is why verify runs on the machine rather than on the analysis.

The verdict table `src/verify.table.test.ts` lists small functions, each
confirmed against the machine on concrete arguments, with the verdicts of the
analysis, of the machine mode and of the authors' rewriter side by side.
[verify.md](verify.md) compares them.

### Calls and declared ranges

```text
down(n: nat)<succeeds>: nat := if (n = 0) then { 0 } else { down(n - 1) };
g(n: int)<succeeds>: ((r: any) => { r > n; r }) := n + 1;
f(x: nat)<succeeds> := { y := down(x); y >= 0; g(y) > y; y }
```

A function declares its range where it is defined, with Verse's definition
form: `f(p) := e` is `f := (p => e)`, and `f(p)<fx>: t := e` adds the range
`t` after the effects (curried, `f(p)(q): t := e`, the range is the innermost
function's). A `=>` has no range: in `(x: int): int => x` the second `: int`
is the infix colon on the parameter, as in Verse, so the parameter is a new
integer and `((x: int): int => x)[3]` is stuck. Essential Verse desugars the
definition to the body `e |> t`, the assertion that `e`'s result has type `t`,
and matching that body in the range makes it a check (the rewriter's TOfTypeVR,
as it runs verified code): `f(n)<fx>: t := e` runs
`q := e; check<succeeds> { t[q] }`. The call gives what `t` returns for `q`,
and `t` must give exactly one result: a result outside the range leaves the
check stuck, whatever `fx` says, not a failure of the call. With
`nat(k: int)<decides> := { k >= 0; k }`, `f(n: int)<decides>: nat := n - 5`
gives `2` for `f[7]`, and `f[3]` is stuck on
`nat('u2) gave no result, but its results must be exactly one` (`'u2` is the
result), as the rewriter is. A range is a promise, not a filter: verify
finds a function that may return outside it stuck (`may get stuck`),
`<decides>` or not, and a filter goes
in the body, `{ n >= 5; n - 5 }`. The range is in the parameters' scope, so it
may mention them, as `g`'s does.

Inside a verification a call is handled in one of three ways:

- **Taken by its declaration**, when the callee has a range and a count
  other than `<iterates>`, as the authors' verify does. The parameter's
  matches run, the body does not: the call has the declared count, and its
  result is a new unknown on which the range is run. A world where the range
  rejects it is discharged. So `f` is proved: `y >= 0` holds by `down`'s
  range, and `g(y) > y` by `g`'s. The caller is proved relative to the
  callee, which is verified on its own; where the callee does not keep its
  declaration the caller's row says so, as `relative to g, which may get
  stuck` for a callee whose range rejects its result.
- **Inlined**, when the callee declares no range, or is `<iterates>`: one
  unknown result cannot stand for any number of them. Its body runs on the
  unknowns. Where the body's value comes from an ascription (`z := x + 1;
  :int = z`, or `:int = …` in each branch of an if), that value is taken
  as the range's would be, as the authors' Skolemise does: the statements
  before it run, and the ascribed value is a new unknown the type accepts.
- **By induction**, when the call re-enters a function being run. The
  recursive call has the count the function declares, and its result is an
  unknown its declared range accepts, as the authors' Skolemise does. With
  no range, or with `<iterates>`, nothing stands for the call, and the
  verdict is inconclusive: so
  `f(n: nat)<succeeds>: int := if (n < 1) then { 0 } else { f(n - 1) }`
  is proved, and the same `f` without `: int` is inconclusive. This is
  partial correctness: a call that never returns is not a violation.

A declaration is used only for a closure the program's own run made, called
on an argument that holds no unknown logic variable; otherwise the call is
inlined, or the verdict is inconclusive. A function made inside another is
verified where a run makes it, not inside the other's verification. When
such a function, made inside a verification by a callee's code (a
factory's result, a curried definition's inner function, a contract's
wrapper), reaches an ascription, the ascription runs as written and its
value is then forgotten: only that the type accepts it is kept.

funl departs from the authors' Skolemise in several cases, lettered (a), (b)
and (d) to (h); see
[departures](departures.md#ascriptions-in-a-callers-verification).

### Heap effects

```text
var total := 0;
count(n: int)<succeeds><computes> := { var t := 0; set t = t + n; t };
add(n: int)<succeeds><writes> := { set total = total + n; total };
a := count(2);
b := add(3);
a + b
```

A function may also declare which state outside the call it touches, with
shipped Verse's heap effects: `<reads>`, `<writes>`, `<allocates>`, or
`<transacts>` for all three and `<computes>` for none. Each is written in its
own brackets, next to a count: `(r)<decides><reads> => …`. They come from
shipped Verse, not from the notes or the authors' rewriter, which has no side
effects (see [departures](departures.md#heap-effects)). Like counts, they do
not change a run (this program gives `5`). Verify does not check them: they
are parsed and accepted, as in the authors' front end, whose core `Effect` has
count effects only. So `add` reads `total`, which `<writes>` does not allow,
and nothing is listed. Both functions here are inconclusive anyway, since the
machine mode does not model references. The analysis (`src/infer.ts`)
computes heap effects, over allocation sites, and is tested on its own;
nothing shows them and no verdict uses them.

## Vars

```text
var x := 0;
set x = x + 1;
set x = x * 10;
x
```

This returns `10`. Verse writes mutable variables with `var` and `set`, and
funl builds them on [references](#references). `var x := e; body` evaluates
`e`, allocates a reference holding it, and binds `x` to that reference in
`body`. `set x = e` evaluates `e` and writes it, returning `()`. A plain `x`
reads the current value: the parser marks each use of a var, and the step
that resolves the names of `x + 1` reads the heap as it runs, so the trace
says `Read x: ref1 holds 0. Resolve names in x + 1.` Such a step is a
reference operation: it runs in program order, after every earlier `set`.

A read is a snapshot. In `var x := 1; y := x; set x = 5; (y, x)`, `y` is a
logical variable bound to `1` and never changes, so the result is `(1, 5)`.
A function captures the var, not its value, so `next() := { set count =
count + 1; count }` returns `1`, then `2`. Everything about references carries
over: failed conditions undo their sets, `one` keeps its winner's,
alternatives take turns with it, and a `for` condition sees what earlier
bodies set.

The scoping is lexical. A var is declared once per block like any name, but
it scopes over the statements after it, not its whole block. `var x := x + 1`
evaluates its value with any outer `x`, and a binder of the name in a nested
block or function, such as `x := …` or a parameter `x: any`, shadows the var.
`set x` must name a var in scope, or the program is rejected.

Vars are funl's own, as references are; Essential Verse runs no var (see
[departures](departures.md#vars)). funl writes `var x := 0` and has no
compound forms such as `set x += 1`. A var's uses are always reads, so a var
cannot be passed by reference; use `alloc` for that. In manual ASTs,
`ast.declareVar`, `ast.set` and `ast.current` build the same nodes the parser
does.

## References

```text
r := alloc(0);
if (write(r, 1); fail) then { 1 } else { 2 };
read(r)
```

This returns `0`. It is the example of VC Appendix F, which adds updatable
references to the calculus: `alloc(v)` creates a reference holding `v`,
`read(r)` returns its current value, and `write(r, v)` replaces it, returning
`()`. A reference prints as `ref1`, equals only itself, and is not an integer, a
tuple or a function. Logical variables still never change; a reference is a
value whose contents can. The authors' rewriter has no references, so these
are an extension (see [departures](departures.md#references)).

Effects are transactional: when a computation fails, its writes are not visible
outside the construct that handles the failure. Above, the condition writes `1`
and fails, so `if` runs `else` and the write is gone. The heap belongs to each
branch's store, like its bindings, and a fork copies it, so a failing branch's
writes disappear with the branch. `one` and a holding `if` condition commit
their winning alternative's heap into the enclosing branch, as VC's rule
st-split does: `one { (write(r, 1); fail) | write(r, 2) }` leaves `r` holding
`2`, and the trace says `one commits to (), keeping its writes`. The
References table in the inspector shows each branch's heap.

Reference operations run in program order. In VC a store operation runs only
when no other one is to its left; funl uses a barrier like the one for
choices. An operation waits while earlier work may still use a reference: a
call to an unknown function, a waiting search whose code uses references, or
an operation on an unknown reference. This order exists only in a program
that mentions references (a `var`, `set`, `alloc`, `read` or `write`, function
bodies included); one that mentions none has no heap to order, and nothing
waits for it. In the example "Writes keep program order", `f(r)` waits for
`f`, so `write(r, 1)` waits too, and the program reads `1`, not `5`. Type
checks, comparisons and unifications never hold references back, and the
check ahead of a fork never runs a reference operation. `for` bodies run one
after another in the enclosing branch, so a body can accumulate into a
reference.

Alternatives take turns with the heap, as VC threads the store:

```text
r := alloc(0);
x := (1 | 2 | 3);
n := read(r); m := n + 1; write(r, m);
m
```

gives `1`, `2` and `3`. In VC only the left alternative of a choice gets a copy
of the store (st-choice-dup); when it succeeds, its store becomes the one the
next alternative runs on (st-choice), and when it fails, its copy is dropped.
funl forks, and runs the alternatives in order: a search runs an alternative
only once the ones before it have succeeded or failed (head-first, as
Essential Verse's `iter(ALL)`), so each runs on the heap of the latest one
that succeeded. Variables in that heap are replaced by their values, as VC's
substitution would have done, so `write(r, (x,))` hands on `(1,)` even though
the next branch has `x = 2`. In Haskell terms this sits between
`StateT s []`, where every alternative starts from the state at the fork, and
`LogicT (State s)`, where failed alternatives' writes would survive too.

`all` works the same way inside, and when it ends, the heap of its last success,
which every earlier success handed on to, becomes the enclosing branch's, as
st-split does. The example "Writes inside all" keeps a running total inside
`all`; the alternative that writes and then fails leaves no trace. At VC's top
level the threading cannot be seen, since a program is `one{e}`; funl, which
shows every answer, threads its top-level alternatives the same way.

`for` threads the heap through its condition and bodies as the paper's `split`
desugaring does:

```text
r := alloc(0);
for (x := (1 | 2 | 3); n := read(r)) {
  m := n + x; write(r, m); n
}
```

gives `(0, 1, 3)`. The first success commits its heap into the enclosing
branch, as `if` does, and its body writes `1`. Only then does the condition's
next alternative take its turn, on the heap the body left, so it reads `1`. The
condition's `Next success of …` task waits, like any reference operation, while
the body may still use references. A condition may write too, and a failing
alternative's writes are dropped. The example "Bodies between successes" shows
the counter. funl's `var` and `set` are built on these references (see
[Vars](#vars)).

## Debugger

The debugger runs one example at a time, chosen from the picker. The source
view is read-only; it is parsed when an example is selected or reset. Reset
starts the selected example again; switching examples starts a fresh session.
Execution happens in a Web Worker, so the UI stays separate from machine
state; Reset terminates and recreates the worker.

**Highlights.** As in a conventional debugger, the source view highlights in
blue what runs next, and the pending task the next Step executes is marked ▶.
The worker knows this exactly by running the next transition on a copy of the
machine state. When nothing remains to run, the last step is shown in gray.
Hovering or focusing a pending task or trace entry previews its source in
purple, inside nested searches too. Whole-branch completion and stuck events
have no source highlight.

**Core.** The Core checkbox above the source shows the program as the machine
runs it, with the parser's sugar removed: `x := e; body` as
`exists x { x = e; body }`, `x: int` as `x = int[x']` for a new unknown `x'`,
a parameter's matches at the start of its body, `f(x)` as
`check<succeeds> { f[x] }`, and each use of a var as `read[x]`. The highlights
follow execution there too. Below the Core view a line shows what
[inference](#inference-shown-not-enforced) says of the highlighted node; click
a node to inspect another.

**Tasks.** Each task reads `work → destination`: code still to run, or a
primitive operation, and where its value goes. The arrow means the value must
match the destination (unification), never that it overwrites it. A bound
source variable appears as `x (is 1)`. Tasks created by the last Step are
tagged **new**, which shows how running one task expands into others, inside
nested searches too. A waiting task lists the variables it named at its last
scheduler check; once one has a value, the task shows **Input arrived** until
the scheduler retries it.

**Step and Small step.** **Step** executes the ▶ transition and the
scheduling and wiring after it, then stops just _before_ the next key event: a
source variable gets a value, a primitive computes or a function is entered,
work waits or resumes, a choice forks, a branch starts, the body an `if`
selected starts, or a branch ends. A change to an internal variable alone is
not a key event. Step runs the wiring because evaluation expands tasks into
new tasks: the forking or binding task usually does not exist until the
wiring creates it. Each alternative thus opens with its first task pending, as
the program does at step 0, and so does the selected body after an `if`
decides. **Small step** stops before the next shown transition instead. **Run**
continues with a bounded budget (25, 100 or 1,000 transitions), which is
resumable. Variables bound by the last Step are highlighted. Transition
numbers and Run budgets always count raw machine steps.

**Internal variables and steps.** The lowering makes names of its own: `$1`
for an intermediate value, and `'u1`, `'1` for the parts a match introduces.
No source name can contain `$` or `'`. The Bindings table hides them unless
**Show internal variables** is on; in task text, the trace and the Core view
they are shown faint. Unused-result bookkeeping is hidden by default in
pending tasks and the trace, and Small step runs it automatically until the
next visible transition. **Show internal steps** reveals it and makes Small
step execute exactly one machine transition. **Key events only** filters the
trace with Step's rule. The three settings are independent.

**History.** **Back** shows the state at the previous key event, and clicking
a trace row shows the state after that step: the search tree, bindings,
tasks, and results as they were then. History is read-only. The worker
replays a fresh machine to that step, which is exact because execution is
deterministic, and the live machine is not rewound. In history, Step and
Small step move forward through recorded transitions, later trace rows are
dimmed, and reaching the live step or pressing **Back to live** returns to
execution. Run always continues the live machine.

**Search tree.** The tree labels each edge with the alternative a branch took
and each leaf with its value or failure reason; read top to bottom, its leaves
are in result order. Forks appear as the machine performs them, so `a | b | c`
is a binary fork whose second child forks again. Hovering a fork or
alternative previews its source. The sections above describe how searches,
`one`, `if`, `for` and recursion show there.
