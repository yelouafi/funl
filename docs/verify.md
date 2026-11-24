# Verify

Verify checks each function's count effect (`<succeeds>`, `<decides>`,
`<fails>`, `<iterates>`) by running the program on the Machine, in a mode
where each function is also run on an unknown argument. It follows the
verifier of the authors' rewriter ([augustss/verse-semantics][repo] @
`d0eabab`, `reduction/Red.hs`); "Departures from the authors" lists where it
does not.

The authors' rules, for reference (`Red.hs`; see also
[feature-map.md](feature-map.md#verification-in-the-authors-implementation)):
`matchFun` (1594-1643) gives each function term a `verify(u){ u ⇝ domain;
check<fx>{ body ⇝ range } }`; a primitive on a skolem forks the whole verify
(`reduceVerifyOpGV`, 1862-1917, and `FloatRigid`, floated by `reduceVerify`),
as does an equation on one (`reduceVarEq`, 1227-1238); a copy whose
assumptions are unsat is discharged (`VUnsat`); a skolem applied as a
function gives a fresh skolem (`VSkolApply`); and an assertion reached in a
verify is skolemised (`reduceOfType`, 1771-1791, "Skolemise" below).

Code: `src/verify.ts` (the run, and how worlds are read),
`src/verify.worlds.ts` (a verification read from the machine's state),
`src/world.ts` (asking and assuming, path conditions), `src/world.state.ts`
(what a world holds), `src/world.tuples.ts` and `src/world.cells.ts`
(tuples of unknown length and value cells, as a world keeps them),
`src/world.witnesses.ts` (witnesses), `src/solver.ts` (facts about integers),
`src/tuples.ts` and `src/each.ts` (tuples of unknown length, and a `for`
over one, with `src/each.classes.ts`, how its rounds end, and
`src/each.results.ts`, its tuple),
`src/declaration.ts` (calls taken by declaration), `src/skolemise.ts`
(ascriptions), `src/machine.ts` (the `verify` search, world splits),
`src/verify.examples.ts` (examples of findings), `src/verdicts.ts` (what the
product shows).

Names such as T4, nat-loose or range-sum are rows of the verdict table in
`src/verify.table.test.ts`, described under "Three-way comparison". Two
oracles hold verify to concrete runs ("Oracles"): _replay_ runs each world's
example arguments, and _the grid oracle_ runs each proved function over a
fixed grid of arguments.

## What verify does

A function with no count written is `<succeeds>`, as in Verse, so every
function term has a count effect. In verify mode (`verifyingMachine`, `new
Machine(program, { verify: limits })`), each closure the program's run makes
of a function term also starts a search of kind `verify`, as the authors'
`matchFun` puts a `verify` before each function term it matches:

```
verify(u) { u matches p; check<fx>{ body } }
```

`u` is a _skolem_, an unknown constant. The parameter's matches run outside
the check: an argument they reject is not a call. The rest of the body runs
inside `check<fx>`, which counts its results. When the body asks something
of `u` that nothing settles ("is it greater than 5?"), the verification
splits into two copies, one assuming yes and one no. Each copy is a _world_,
and its assumptions are its _path condition_. A world whose assumptions
contradict each other describes no argument and is _discharged_. Every
argument follows exactly one world, so if every world keeps the effect,
every call does.

```
h(x: int)<succeeds> := one{ (x > 5; 1) | (x <= 5; 2) }
```

`x > 5` splits the world. Where it holds, the first alternative gives 1.
Where it does not, the first alternative fails, and the second asks `x <=
5`, which that world's facts entail: it gives 2. Each world has one result:
`h` is proved. An analysis that joins the two paths cannot count across
them; the split can.

A call inside a verification is inlined (the callee's body runs) or taken by
the callee's declaration ("Calls"). A recursive call is taken by the
function's own declared count and range, the induction hypothesis; a
recursive function with no declared range is inconclusive. The program's own
run is an ordinary run, and no verification's result reaches it.

**Verdicts.** `verify(program)` gives one `FunctionReport` per function term,
and `verdicts(program)` (`src/verdicts.ts`) the rows the debugger and guide
show:

- **proved**: every world keeps the effect ("What "proved" claims").
- **violated**: a world breaks the count: "may fail" (no result under
  `<succeeds>`), "may succeed" (a result under `<fails>`), "may give several
  results" (more than one under `<succeeds>` or `<decides>`). Where every
  call breaks it and an example confirms it, "fails" or "succeeds".
- **stuck**: no world breaks the count, but one cannot finish: an operation
  on the wrong kind of value, a wait on a variable nothing binds, or a check
  inside the body with the wrong count.
- **inconclusive**: no finding, but the worlds do not add up to a proof,
  with the reasons (`InconclusiveReason`): a budget, a step verify does not
  model (a reference, recursion with no range), a callee nothing stands
  behind, or one of the readings below. Never a guess.

A world that takes a call by a callee's declaration records the callee in
its `relies` set; the row lists those callees, each with its own verdict.
`Verdicts.complete` is false where a budget left a function inconclusive.

## What "proved" claims

**Soundness statement.** For every ground argument on which the parameter's
matches succeed, once per alternative of those matches, the checked body
gives a count the effect allows and does not get stuck (a check inside it
with the wrong count is stuck, as in Essential Verse); and on no ground
argument is a run stuck in the parameter's matches themselves, nor ended by
a count the effect does not allow while they wait ("What is a call");
provided

1. each function-typed part of the argument keeps its type, and a call to
   each part that `type` holds of gives at most one result and is not stuck
   (by its declaration for a closure; assumed for a `type{…}` term or a
   built-in, which declare nothing),
2. captures are as the program finally binds them, and the run calls the
   function only once they are so bound: a function called while something
   it captures, directly or through a captured function, is still unknown
   is inconclusive, never proved,
3. every callee in `relies` keeps its declaration,
4. the run is not cut by divergence or the nesting limit.

Proviso 4 makes this partial correctness. `f(n: int)<succeeds>: int := f(n)`
is proved, as the authors' Rec0a: no run of it ends.

**Relative to the program.** A verdict holds of the program it was
verified in: a run's effect order reads the whole program (whether it
mentions references at all), and so does verify's. A function proved
alone may be inconclusive in a program that adds an unused `alloc`
definition ("Known open gaps").

**Proviso 2.** A verification reads the function's captures as rigid
proxies, refreshed as the program binds them, so its worlds speak of their
final values. A verification runs once the branch that made the function
can step no more, so what it captures is bound as far as that branch binds
it; a world that reads a capture still unbound says nothing ("Captures the
program binds later"). A call made before they are bound may bind them itself,
differently on each alternative: in

```
exists c { g(u: int)<succeeds> := (1, c); r := g[0]; ((r = (1, 2)) | (r = (1, 3))); c }
```

every world of `g` has one result, while the run binds `c` once per
alternative. So the machine records each declared function the run calls
while its closure reaches an unknown (`noteEarlyCall` in `src/machine.ts`),
and nothing is proved of it: `g` is inconclusive, reason `early-call`. Every
run of a function is a call of one of its closures, and a call whose closure
reaches no unknown reads only final values, so calls suffice.

**Proviso 3: relative verdicts.** A caller is proved relative to its
callees' declarations, as in the authors' modular verify. A callee that is
violated or stuck is reported itself, and the caller stays proved, saying so:
with `g(x: int)<succeeds>: int := x > 0` and `f(y: int)<succeeds> := g(y) +
1`, `g` is violated and `f` proved "relative to g, which may fail". The
relation is transitive (`restsOn`): "relative to t (through u)". A callee of
which nothing is reported makes the caller inconclusive: one whose verdict
is inconclusive (`unverified-callee`), or whose results may hold unknowns
(`open-callee-results`, `FunctionReport.knownResults`), since a call taken by
declaration takes its result for a known value. Reports are recomputed until
stable (`relative` in `src/verify.ts`).

A finding is relative too. "Fails" or "succeeds" (every call) is said only
where every function the worlds rest on is proved: a world that a broken
declaration discharged may be a real run. A function that calls itself rests
on its own declaration, so one with a finding only says "may"
(`mayClaimEvery`).

**A cut run proves nothing.** The claim is read from a run of the whole
program that ended. When the run's step budget cuts it (`VerifyReport.cut`),
a branch still running may make another closure, call a function early, or
bind what a stuck world waits on. So every function is inconclusive, reason
`run-cut`, and no finding is read (`report` in `src/verify.ts`). A correct
function in a program whose own run exceeds the budget is inconclusive.

"Does not get stuck" is carried by the same induction as the count ("Why
taking a recursive call by its own declaration is not circular"). It rests
on one property that is argued, not proved: the step taken for a call waits
wherever the call's own work could ("The audit of skolem steps"). The grid
oracle tests it.

## Skolems and worlds

**A skolem is a value**, `{ kind: "skolem", id, offset }`: an unknown
constant, with a literal offset when it is an integer (`x + 1`). It is
ground: it binds a logic variable like any value, crosses search boundaries
without a proxy, and nothing binds it. What is known of it is in the world.

**A world** is one copy of a verification: a path condition and the machine
state under it (`World` in `src/world.state.ts`). The path condition is the facts
about integer skolems ("The solver"); per skolem, the kinds it may still be
(int, tuple, function, reference), its items once assumed a tuple of known
length, and the lengths it is assumed not to have; for a function, whether
it is a type (`type` holds of it) or declared `<iterates>`; and, for the
result of a call taken by declaration, whether the call returned; and, for a
tuple of unknown length, its length skolem, the items read at an index and
the kinds every other item may be ("Tuples of unknown length"). Assumptions are about
constants, so they hold in every branch and nested search of the world. The
world's stores share one holder (`Store.world`), through which `dereference`
resolves a skolem to its items, or to the integer the facts fix it to.

**Asking before splitting.** An operation whose outcome depends on a skolem
asks the world (`ask`): entailed, it proceeds; refuted, it fails; unknown, it
returns the transition `assume` and changes nothing. The request travels up
through the enclosing searches to the world's branch in the `verify` search,
which is replaced by two copies, store, work and nested searches included
(`actOnRequest` in `src/machine.ts`). A copy the solver finds unsat is
discharged; in the others the operation runs again and gets an answer.
Splitting inside the search that asked would be wrong: `if (x > 0)` would see
one alternative succeed and always take `then`. An entailed comparison never
splits; its step reads "holds under the assumptions".

Each step on a skolem, beside the same step on a concrete value. "Split"
means asking the world, as above; "not modelled" abandons the world, and the
verdict is inconclusive.

| Step                                             | Concrete                                                                           | On a skolem                                                                                                                                                                                                                                                                                                                                                                     |
| ------------------------------------------------ | ---------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| comparison, `-`, `*`                             | blocked on an operand that is not an integer; else progress or failure             | a split on "is an int"; not one: blocked. Then a comparison splits on itself; `sk ± k` is the skolem with a new offset; other arithmetic a fresh int skolem bounded by its operands                                                                                                                                                                                             |
| `+`                                              | adds two integers, appends two tuples; anything else is blocked                    | a skolem operand is split on "is an int": two integers add, as for `-`; where an operand may be a tuple, on "is a tuple": two tuples append (a skolem the facts equate with a tuple is that tuple; one of unknown length gives an append, "Tuples of unknown length"); otherwise blocked                                                                                        |
| `int[v]`, `tuple[v]`                             | progress or failure                                                                | the same, after a split on the kind                                                                                                                                                                                                                                                                                                                                             |
| `string[v]`                                      | `tuple[v]`, then `char` of each item                                               | a split on "is a tuple"; of known items, each item's kind; of unknown length, each known item's, then the every-item question                                                                                                                                                                                                                                                   |
| `type[v]`                                        | progress, or failure on a value that is not a function or is declared `<iterates>` | a split on "is a function", then on "is a type"; only this step makes a skolem a type                                                                                                                                                                                                                                                                                           |
| `ord[v]`                                         | a character: its code point; an unknown: waits; anything else: blocked for good    | a split on "is a character"; not one: blocked, as concrete; one: an integer skolem equal to it in the facts, between 0 and 1114111, the same for the same character (`codePointOf`)                                                                                                                                                                                             |
| `t[i]`, t a tuple                                | i an integer: progress, or failure out of bounds; else a choice over positions     | a split on "is an int" (else the same choice), then on `i = 0`, `i = 1`, …; none holds: failure                                                                                                                                                                                                                                                                                 |
| `t[i]`, t a skolem tuple of unknown length       | (as above)                                                                         | a split on "is an int" (else a choice with no alternatives), then on `0 <= i < length(t)` (outside: failure), then on `i = j` for each index j read before: that item, or a fresh one; an unknown i: not modelled                                                                                                                                                               |
| `for (c: t)`, t a skolem tuple of unknown length | a round of the body per item, in this branch; a failing round fails the for        | one round per kind the items may be, on an item of exactly that kind, its alternatives kept where the body chooses ("A for over a tuple of unknown length"), then every-item questions by how each kind's round ended; with a filter, each round gives its item's segment of the result ("A for with a filter")                                                                 |
| `v = k`, `v = w`                                 | integers compared; an integer against another kind fails                           | a split on the kinds, then on `=`; two different skolems that are not integers: not modelled                                                                                                                                                                                                                                                                                    |
| `v = v`                                          | holds, whatever v is (EqVal)                                                       | the same: a skolem matches itself, whatever it is                                                                                                                                                                                                                                                                                                                               |
| `v = (a, b)`                                     | by items, or failure                                                               | a split on "is a tuple of 2": fresh skolems as items, or failure; an append splits on its first part's length, 0 to 2                                                                                                                                                                                                                                                           |
| `v = f`, f a known function                      | failure unless v is a function; two functions: stuck                               | a split on "is a function"; then stuck, as concrete                                                                                                                                                                                                                                                                                                                             |
| `v = r`, r a reference                           | failure unless v is a reference                                                    | not modelled                                                                                                                                                                                                                                                                                                                                                                    |
| `v[x]`                                           | a call, an index, or blocked                                                       | through a contract around the verified function's own parameter, taken by the function type's declaration; v a type in the argument, taken as `<decides>` with no range ("Calls"); else a split on "is a tuple": an index; then on "is a function": a function is not modelled, anything else is blocked for good (stuck), as an integer, a character or a reference applied is |
| a `<decides>` call taken by declaration          | (the body runs)                                                                    | a split on "it returns": yes gives a result skolem, no fails                                                                                                                                                                                                                                                                                                                    |
| barriers (`mayChoose`, `mayUseReferences`)       | a waiting call is choice-free, and may use references                              | the same for a skolem callee                                                                                                                                                                                                                                                                                                                                                    |
| the check ahead of a fork (`failureAhead`)       | a failure found ahead fails the branch                                             | a question for the world is no conclusion; it runs on a scratch world                                                                                                                                                                                                                                                                                                           |
| any reference operation                          | runs                                                                               | not modelled                                                                                                                                                                                                                                                                                                                                                                    |

A comparison on an unbound variable waits, as in a run; binding it to a
skolem wakes it.

**Discharges.** A world is discharged when an assumption contradicts its
facts, when a bound drawn again for a computed integer does, or when a
declared range rejects the unknown result of a call, or is stuck on it for
good. The last two hold as far as the callee keeps its declaration, and the
world records which one ruled it out (`Branch.dischargedBy`: "ruled out by
g's declared range").

**A verification never changes the program.** A branch whose only remaining
work is verifications succeeds as it would without them, and a verification
the nesting limit would not let start is skipped. A test runs the example
catalog with and without the mode and compares status, answers and branches.

## Tuples of unknown length

A skolem known to be a tuple may have no length the world knows: `x:
string`, `tuple[x]`, a callee's `: string` result. The authors' verify keeps
it opaque (indexing is `VSkolApply`, `+` is stuck); funl models it, and each
step is listed in departures.md ("Tuples of unknown length"). Code:
`src/tuples.ts` (the steps), `TupleModel` in `src/world.tuples.ts` (the state).

**Lazy length.** Such a skolem has, besides its kinds and `notLengths`, a
length skolem n, made only when an operation needs it: an index, the "no"
of an every-item question, a read of an append's first part. Until then the question
"tuple of k" and `notLengths` say all there is, so a skolem that only meets
`x = (a, b)` splits as before. Made, n gets `n >= 0` and `n ≠ k` for each
excluded k, and "tuple of k" is then the fact `n = k`. A fact the world adds
for itself (`n >= 0`, `k < n`) that the solver cannot hold (its variable
cap) abandons the world (`World.lost`), as an assumption does.

**Known items.** `x[i]` (after "is a tuple", and `i` an integer, a constant
or a skolem plus a constant) splits on `0 <= i`, then `i < n`: outside, it
fails. Inside, on `i = j` for the index j of each item already read: equal,
it is that item; different from all, a fresh item at index i, of the kinds
every item may be. So two reads at one index give one item, and items at
indices that differ are kept apart by the facts. An unknown index chooses
among positions, which such a tuple does not list: not modelled.

**The every-item question.** `string[x]` asks each known item whether it is
a character, as `char` does, then whether every item is (`every item of x
is a character`). Yes narrows the kinds of every item read later; no is an
item at an index of its own, a fresh `index(x)` with `0 <= index(x) < n`
and different from each known index, of the other kinds. So `f(x: any)
<succeeds> := string[x]` is violated with `(0,)`. If no kind is left, every
item is a known one: `n` is their number.

**Fixed lengths.** The zone keeps no count of distinct indices: three
different indices below 2 are not found unsat. Where the facts fix n, the
tuple's next use splits each known index that is not fixed on its position
(`positionQuestion`), discharging the world where one fits nowhere; once
each is fixed, the tuple is made one of known items (`materialiseFixed`),
which then reads as a tuple. A "tuple of k" with fewer than its known items
is false at once.

**Appends.** `p + q` on tuples where one has an unknown length is a skolem
with parts `[p, q]` (an append's parts are flattened). Its length, a sum,
is never a fact. `(p + q)[i]` splits on `i < length(p)` and reads p at i, or
q at `i - length(p)`, a computed integer with the zone's bounds on the
difference (`indexPast`). A match against `(a, b)` splits on p being a tuple
of 0, 1, 2: then p and q are matched against the items they hold, and a
longer p fails. `string[p + q]` is `string` of each part. A known tuple
operand of `+` becomes a skolem with items, each an integer or character
that reads as itself, with no solver variable; one that holds an unknown or a
function is not modelled.

**Summarised worlds.** Most of this is exact: a length, constant indices,
one unknown index (a disequality with a constant sharpens a bound), the
every-item question. Two steps are not, and mark the world
(`World.summarised`): reading items at two indices that are not constants,
which the facts keep apart by a disequality of two unknowns, and the solver
counts no such indices (three different ones below an unfixed length of at
most 2 are not found unsat); and reading an append's second part at a
computed index, related to the first part's length only by bounds, as is
any index computed by the program (`x[i * 2]`: `(i * 2) = 1` is a split no
integer takes). A for's summarised tuple is the third ("A for over a tuple
of unknown length"). Such a world may describe no argument. Where it has
witnesses they are still real: replay runs them, and none satisfying the
facts is found for a world no argument takes. A path that asked about an
item of a for's summarised tuple has none, since the argument does not
determine those items.
A finding that only such worlds show, and no concrete run confirms, is
inconclusive (`summarised`), not violated or stuck. A world whose witness
would be longer than 1,000 items (`x[1000000000000]`) has none, and replay
skips it; its finding is a "may … (no example found)", or inconclusive if
the world is summarised.

**Witnesses.** A length is drawn from the facts, the shortest first, then up
to three longer (so a world that allows `()` is also replayed on longer
tuples); known items sit at the positions their indices take, and each other
position holds a value of a kind every item may be. A tuple of characters,
or an empty one whose items must be characters, is written as a string.
Where a for has found that no item lies in some cells (below), each other
position holds a value its items may still be: the ends of the intervals
left, or the usual values where they lie there; a known item is drawn
among them too.

## A for over a tuple of unknown length

`for (c: x) { e }` runs `e` once per item of `x`, in the for's own branch,
and fails as soon as one round fails. On a skolem `x` of unknown length
there is no item to start a round with. So verify runs `e` once per kind
`x`'s items may be, each round in a branch of its own of an `each` search, its item
`c` a fresh skolem of exactly that kind; then it asks the world one
every-item question. Code: `src/each.ts` (the shapes, and the combine),
`src/each.classes.ts` (how rounds end), `src/each.results.ts` (the for's
tuple); the search is created and its requests routed in `src/machine.ts`.

```
f(x: tuple)<decides> := { for (c: x) { int[c] }; x }
```

The integer round succeeds and the four others fail, so the for asks
"every item of x is an integer". Yes: the for holds, and every item read
later is an integer. No: some item, at an index of its own, is of another
kind, and the for fails (example `((),)`). `f` is proved. With every round
failing (`for (c: x) { fail }`) the question has no kinds: "x is empty".

**What a round may do.** A round reads the world: a question about a
skolem outside the search (`y > 0` on an outer `y`) goes up and splits the
world, which copies the search with it. It may not:

- ask anything of its item beyond its kind and value cell (below), or of
  what it computed from it (`c > n` on an outer `n`, `c * c > 9`, `c = ()`
  on a tuple item, the value of an ascription): a question about a skolem
  the search made abandons the world
  ("its body asks about a value made inside the for"; this also catches a
  value a round makes that has nothing to do with its item, as `all{ g(1)
  }` or `z: int = 1`, which only costs a verdict);
- bind a variable from outside the for (`y = c`): the round runs in a search,
  where outer variables are rigid, while a run's rounds run in the for's
  branch and bind it; a round that waited to bind one (`Branch.rigidWaits`)
  is not modelled;
- discharge the world or end with an error: not modelled;
- forget an ascription's value or call an unknown type (the world's
  `ascribed` or `typeResults` grew while the search ran, which also catches
  the program's other work doing so meanwhile: not modelled,
  conservatively). A call taken by its declaration is followed (below).

A round that waits on what the program may still bind (`y > 0` before `y =
1`) makes the for wait, and it tries again when the program binds it. A
world left stuck with such a for waiting is inconclusive (`for-waits`): a
run over `()` never starts the body.

**Why it is sound.** Take a world that reaches the for, and a ground `x` it
allows. Each item of `x` is of exactly one kind K, and K is one of the
kinds the rounds ran for (the kinds every item may be). The round of K ran
the body on an item of kind K and asked nothing more of it than its cell
(below), else the world was abandoned. The body binds nothing outside the for and uses no heap (verify
models no reference), so the rounds of the real for do not depend on each
other: each round on an item of kind K does what the round of K did, the
world's own questions answered as in this world, and its choices are the
round's alternatives (below). So the real for fails exactly when some item's kind is one
whose round failed, and otherwise gives the tuple of the rounds' results.
The every-item question asks exactly that, of the known items first, kind
by kind, then of the rest; its "no" is an item at an index of its own, of a
kind whose round failed, as for `string`.

**Value cells.** An integer or a character item is a point on the line (a
character as its code point). A round may compare its item with a
constant, where the term compared is tied to the item at a fixed distance
by the facts: the item itself, `ord(c)`, `c + 1` (`roundCondition` in
`src/each.ts`). Such a question does not abandon the world, nor split it:
the round is split in two cells, one per side (`src/cells.ts`). Its
branches are dropped, its item is forgotten by the solver, and a round
starts on each part that holds an integer, on a fresh item lying in it
from the start (`refineRound` in `src/machine.ts`): the cell's comparisons
are facts, so the body, which is deterministic, finds the question settled
when it reaches it again. A cell is an interval with some points left out
(`c ≠ 'a'`); the cells of a kind partition the line, so `ord(c) >=
ord('0'); ord(c) <= ord('9')` gives three character cells, below 48, 48 to
57, above 57. An empty cell runs no round. More than 16 cells of one kind
are not modelled. Rounds index cells, not kinds: what is said of kinds
below holds of cells, each with its own class. A condition against a value
from outside the for (`c > n`) is not one: its cells would depend on `n`,
and so would the every-item questions, which would then compare unknowns of
two different sources; nor is one not at a fixed distance (`c * c > 9`),
whose cells the zone cannot hold. Both abandon the world.

**Every item in its cells.** The for's every-item question is then about
cells (`everyInCells` in `src/tuples.ts`), never a disjunctive world. Each
item the world knows is placed first: its kind, then whether it lies in
each cell left out, by the cell's comparisons. Then, for a tuple of unknown
length, whether every item is of a kind kept, and, for a kind some of whose
cells are left out, one question per such cell: "some item of x is a
character with code point in ..47" (`someInCell`). Yes is an item at an
index of its own in the cell, with the cell's comparisons as facts (a
concrete witness); the for ends as that cell does. No records on x that
none of its items lies there (`Skolem.allowed`, intervals per kind), and
the next cell is asked. So the continuing world's tuple keeps, per kind,
the values its items may be: an item read later lies within their hull,
its own copy of the intervals kept for witnesses, and a world whose facts
leave it only values in a hole between them is discharged (`ord(s[0]) <
48` after a for that kept only digits).

**How the rounds add up.** A round's body may choose (`|`, `if`, `one`,
an inlined call): its alternatives are the branches of its round, which
run as an `all`'s do, and the failed ones are gone, as in a run. Each
kind's round has a class (`classOf` in `src/each.classes.ts`):

- F: no alternative left, the body fails on such an item;
- S: exactly one, with its result;
- K: exactly one, stuck for good (`c + 1` on a character, a check broken),
  whatever else it waits on: it gives no result whatever comes, and what
  comes can only fail it (`y > 0; c + 'a'`, y unbound, is stuck with `(0,)`;
  the round runs again when the program binds y, and fails where y ≤ 0);
- M: several left, whatever they are: several results, or a result beside a
  stuck alternative (`((char[c]; c + 1) | 0)`), where a `one{…}` or an `if`
  around the for takes the result;
- W: an alternative waits only on what the program may still bind.

A run's for ends as its most severe item, along S < K < M < F: a round
that fails fails the for's branch whatever else waits or is stuck; one with
several results multiplies the for's, which verify does not count, so M is
not modelled; one stuck for good leaves the branch stuck. So the for asks
the world, from the top down, whether every item is of a kind no more
severe than M, then K, then S, skipping a question that no kind just above
it would answer no to: "no" ends the for as that kind's class does (F
fails it, M abandons the world, K blocks it for good: a check broken in
each stuck round, alike, is that broken check; otherwise it is stuck for
good), and "yes" to the last gives the for's tuple, as above. Where a round
waits (W), the for waits, unless an item's round fails, which fails it all
the same. A failure does not beat a round left waiting or stuck whose
leftover work may still choose (a `one{…}` waiting): in a run that work
comes before a later item's round, whose own choices wait behind it, so
the failure may never come; such a world, where some item's round fails,
says nothing (`for-waits`). So K, M and W each carry a bit, whether the
round holds (an alternative left stuck has work that may still choose), and
the for ends as this table says (`severity` in `src/each.classes.ts`):

| the other items' rounds | no item's round fails | some item's round fails     |
| ----------------------- | --------------------- | --------------------------- |
| one waits (W)           | the for waits         | fails; unknown if one holds |
| none waits              | the max of S, K and M | fails; unknown if one holds |

Once it ends stuck (K), later choices wait for it only if its K kinds hold,
and where they disagree the ending is unknown (`for-waits`).

An M kind abandons only the worlds where some item is of it:
`r := for (c: x) { (c | 0) }` keeps the world `x is empty`, with its
witness.

**Calls taken by declaration in a round.** A round may call a function
with a declared range and count, which is taken by its declaration as
anywhere ("Calls"): the parameter's and domain's matches run for real on
the round's item (`d(c: char)` on an integer round fails there), then the
declared count says what the call may do: `<succeeds>` one result,
`<fails>` none, `<decides>` either. A `<decides>` call does not split the
world on whether it returns: the call may return on some items of the
round's kind and fail on others. It splits the round instead: the branch that
took the call is copied in two cases (`splitRound` in `src/machine.ts`;
each copy's answer is kept in its stores, `Store.round`), one going on with
the result, the other failing there. Only that branch is split; the
round's other alternatives make their own calls, or none. The round's
cases are then every way its calls may go, each holding the alternatives
whose own answers do not contradict it (`casesOf` in `src/each.classes.ts`); a
round of more than 6 such calls is not modelled, each doubling its cases.
In the debugger such a split reads `cases @n · the call returns / fails`.
Each case is classed as above, and the
kind's round ends as its most severe case but F (`KindEnding` in
`src/each.classes.ts`); it waits where a case waits and holds where a case holds.
Where some case is F and another is not, the kind straddles: whether its
round fails on an item depends on which case the item lands in, that is,
on how the calls go on it. So after "every item is of a kind that does not
always fail", the world is asked "the calls d[c] fail the body on no item
of x" (the question `noFailingCase`, known by the for's tuple and its
search's first skolem): yes, every item lands in a case that does not
fail, and the straddling kinds end as those cases do; no, some item lands
in a failing case, and the for fails (the world where no item is of a
straddling kind is discharged, so the empty tuple is never said to fail).
This partition is exact, relative to the callees' declarations: on `"0a"`
with `{ one{ d[c] | 0 } }` the call `d['a']` fails, and the item lands in a
case that does not fail. A range of a
built-in type (`int`, `char`, `tuple`, `string`, `any`) is not run on the
result: the result skolem is given its kind (`narrowedResult`), all that
running it would conclude; a range of a user's type is run, and asks about
the result, which abandons the world. Both are approved departures
([departures.md](departures.md#skolemise-inside-a-round-of-a-for-checked-per-item-kind)).
A kind whose cases mix S with K or M ends as K or M: a "may" relative to
the callee's declaration, since some item may land in the K or M case. A
for stuck so may go on in a run, where no item does: it is stuck only as
a "may", one of verify's own approximations
([below](#verifys-own-approximations-are-never-evidence); `EachState.ended`).
So is one whose stuck round waits beside such work of its own (`goesOn`
in `src/each.classes.ts`), which a run may fail or get past. Not where the
world says, without asking, that no item is of a kind a run may get past;
nor where it says that some item is of a kind stuck in every case and the
kinds a run may get past only give a result beside the stuck case
(`x[0] = 'a'` before `for (n: x) { d(n) }`): every item then gives a
result or is stuck, and no run gets past.

**A body that may choose waits as a choice does.** A run's rounds fork the
for's own branch, so an each search whose body may choose starts its
rounds only where a choice would be allowed (no earlier work may still
choose), and while it has not ended it holds later choices back, as work
that may still choose does (`eachMayChoose` in `src/each.classes.ts`). Once it is
stuck for good (K) it holds them back only while a stuck round's leftover
work may still choose, as that work would in a run: `c + 'a'` stuck lets a
later `(1 | 2)` fire, a waiting `one{ c + 1 }` does not. Where the stuck
kinds differ there, the order is the items', and the world says nothing
(`for-waits`). Where it
waits so, its world says nothing (`for-waits`): with `exists y { if (y >
0) then {1} else {2}; r := for (c: x) { (c | c) }; y = r[0]; r }` the for
waits behind the `if`, which waits for `y`, and the world is inconclusive,
not stuck, as a run over `()` is not. Such a world waits where its stuck rounds
do (`waitingWork`), as a run's for waits in those rounds' bodies, so the
finding names their steps and their words, and a run confirms it, where
they agree: every stuck round waits on the same work, at the same places,
in the same words (`alike`). Where they differ in any of it, which one a
run reaches first is the items' order, so the finding names the for ("for
is stuck: some item of x is …"), and an example is a run stuck at any of
the places the rounds wait at (`Waiting.sites`), a helper a round calls
included, inside a run of that for (`Waiting.inside`: a helper may also be
called from outside the for, at the same place in the source). Work a for's
rounds wait on stands for that for whether they agree or not: a run is an
example only where it waits at such a place inside that for, in a search
the for runs or in a round of its body (`StuckAt.inside`, from the rounds
a for's result waits for; work beside the for is not inside it), whatever
else it waits on. With `x[0] = 1`, the filter `if (c = 1) then { () + 1 } else { 1
}` and the body `() + 1; check<succeeds>{fail}`, a run on `(1,)` is stuck
in the filter and never reaches the body's check. So `{ r :=
for (c: x) { c + 1 }; r }` on `x: tuple` may get stuck, with `((),)`, and is
proved after `for (c: x) { int[c] }`. Such a for's wait is the run's, so the
world is stuck as a run is: only a for that waits on its rounds is
verify's own waiting (`for-waits`). In the matched form below a body stuck
for good stays not modelled: a matched for matches its argument once its
condition is done, even while a body is stuck.

**The for's tuple.** Where every succeeding round gives its own item, the
tuple is `x` itself, exact. Where every succeeding round gives the same
known value, made before the for (a constant, an outer skolem with or
without an offset, `y + 1`, or a tuple of those, `(y, 1)`), the tuple is as
long as `x`, sharing its length skolem, and every item is that value
(`Skolem.same`, `sameValueTuple`), also exact: an item read in bounds is it,
the tuple made one of known items has it at each position, and whether
every item is of a kind asks "tuple of 0", then that value's kind. So `r :=
for (c: x) { 1 }; r[0] > y` gives a finding with an example, and `r[0] = 2`
never holds. Otherwise, where a round gives an integer or character
computed from its item (`c + 1`, `c * 2`), different values on different
kinds, a tuple holding the item (`(c, 1)`) or any other skolem, the for
gives a fresh tuple skolem as
long as `x` (`for(x)`: the two share one length skolem, so a fact about
either length is about both, and both are made tuples of known items once
the facts fix it), its items of the kinds the rounds' results may be. That
is a summary (`World.summarised`): a finding only such worlds show needs a
concrete example. Its length is `x`'s, so a path that asks only about its
length keeps its witnesses; a path that asks about one of its items, or
whether every item is of a kind, speaks of values the argument does not
determine (`r := for (c: x) { c + 1 }; r[0] = 2` splits on `for(x).0 =
2`, which no run takes), so it has no witness (`World.forResults`), and replay
skips it. So has a path that asks about what was derived from an item: a
sum or product of items, an item's own length, a skolem the facts tie to an
item at a fixed distance, an append holding one, or the tuple of a for
over an item, whose length is that item's, summarised or one value per
item (`World.forResults` keeps each summarised tuple's source: its length
is exact only where the source is not derived). A round that gives an unknown, a tuple holding one, a function
value or a reference is not modelled.

**Matched against a value.** A for in a function's tail is matched against
its result (MFor, `forMatch` in `src/parser.ts`): each round has an input of
its own, an unknown its body matches. In an each search that input is an
unknown of the round, declared beside its item, which the round may bind.
Each succeeding round must leave it the same value as the body gives (it
does for `int[c]`, whose match binds it to `c`); anything else, an input
left unbound included, is not modelled. The for's tuple is then also the
argument's, matched in the for's own branch as a run matches it once the
condition is done. A body whose match waits (`:int` on an unknown) makes
the for wait (`for-waits`).

**A tail `for (c: x) { n }` of a name** is MAll, `all{ c = x[c']; n }`, as
is `all{ c: x; n }` written by hand. On a skolem `x`, after a split on "is
a tuple", it gives its result at once, with no search (`allOver` in
`src/each.ts`): with `n` the item, `x` itself (the items in order), an
append included; with `n` a name whose value is known before the all and
holds no unknown, a tuple as long as `x` every item of which is that
value. A name still unknown runs as before (an unknown index, not
modelled), and so does `x` that is no tuple (a call to it, stuck where it
is neither a tuple nor a function).

**A for with a filter.** funl writes a filter as further statements of
the condition, `for (c: x; c > 0) { c }`. As in a run (the rewriter's iter
FOR does the same): a filter that fails drops the item, its names scope
over the body, the body runs once per success of the filter, a filter may
not bind a variable from outside the for, and a filter stuck on an item
holds back the items after it (`for (c: ((), 1); c > 0) { fail }` is
stuck, `(1, ())` fails). A round then evaluates `for (filter) { body }`,
the Machine's own for, with `c` bound to its item: it gives the item's
SEGMENT of the result, a tuple of the results kept for it, 0 or 1 of them
(more is not modelled). The classes are unchanged: a dropped item is an S
round with an empty segment, so a for that only drops asks nothing.
Comparisons in the filter split cells as the body's do, and a call taken
by declaration in it gives call cases (`isD[c]`: returns, a segment of
one; fails, an empty one; neither is F). One rule is added: in a filtering
for, a round stuck, waiting or with several alternatives beside a round
that may fail is unknown (`for-waits`), as a round that holds is, since the
filter may be what is stuck, in its only alternative or in one beside
others, and a stuck filter holds back the items after it: with the filter
`1 | (c = 1; () + 1)` the round of `1` gives a result and is stuck, so on
`(1, 0)` the round of `0` never runs and the for is stuck, while on `(0, 1)`
it fails (conservative where it is the body that is stuck, after its filter
finished). The scheduling
rules are those of the body alone. The for's tuple, by the segments of its
S rounds:

| Segments                 | The for's tuple                                                                 |
| ------------------------ | ------------------------------------------------------------------------------- |
| every one has one result | as without a filter: x itself, one value per item, or a summary as long as x    |
| every one is empty       | `()`, exactly                                                                   |
| some empty, some not     | a tuple with a length of its own, between 0 and x's (`boundedTuple`), a summary |
| one with several results | not modelled                                                                    |

In the third case the items are the one value kept where each kept round
gives the same one made before the for, else of the kinds the kept results
may be, and among the kept cells where the kept rounds give their item
(`' '` dropped leaves a tuple with no space in it). Its length is no fact
of the argument (`World.boundedLengths`), so a path that asks about it, or
about its items, has no witness. In a function's tail the for is matched
against the result, each round's input then its kept result, or left
unbound where its item is dropped; `all{ c: x; filter; e }` runs `all{
filter; e }` per round, the same segment.

**Not covered.** A nested `for (d: c)` over an item asks about the item,
and is abandoned.

## Verify's own approximations are never evidence

Some of verify's steps stand in for what a run does: they end, or hold
back, work a run carries on. Such work is one of verify's own
approximations, all listed in one place (`approximationPending` in
`src/verify.worlds.ts`, and its live reading `liveApproximation` in
`src/verify.doubt.ts`):

- **a call taken by its declaration**, its declared range, or a call to an
  unknown type, until it is decided (its `opaque`, `assume`, `type-call`
  or late call work): a run runs the callee's body, beside its
  parameter's matches, and it may fail, return or hold where verify
  waits, on the matches or as the body may fork;
- **Skolemise of an ascription**: the step of one inside a function verify
  runs (`opaque`), and an ascription or `:t` of the function's own code
  that waits to be skolemised (`checkedAscription`): a run runs them as
  written;
- **a for over a tuple of unknown length**, checked per item kind, until it
  is decided, unless it ended stuck for good where no run gets past it: one
  that waits (`for-waits`: on its rounds, beside a failing round, as a
  choice does, or on what a run over `()` never waits on), or that is stuck
  only as a "may" ("How the rounds add up"); and one stuck for good whose
  runs disagree on whether it holds later reference operations (below,
  "The effect gate past a for that ended");
- **any other search but a verification** (an `all`, a `check`, a for's
  condition, an `if`, a `one`) a branch of which still runs, or waits, on
  such work: a run's search goes on there.

Whether a branch fails, gets stuck or gives a result depends on the order
of its steps, not only on its choices and reference operations. The
authors' rewriter has the same dependence: inside a search, `w := outer;
w = 1; w = 2` is stuck (w is an alias of the rigid `outer`) and `w = 1;
w = 2; w := outer` fails. An approximation stands for work a run carries
on at its place, which may bind, fork, fail or hold before verify's next
step. So the rule is one, **rule D**:

> Inside a verification, a step that changes something while one of
> verify's own approximations is _reached_ and unresolved, in the
> stepping branch or in any branch around it up to its world, marks the
> branch (`Branch.tainted`, sticky, passed on by forks). A world with such
> a branch in it says nothing (`unresolved`).

- **Changes something**: binds, forks, fails, breaks a check, starts a
  search, delivers a search's result or a for's next success, commits,
  discharges, or gives the branch's result. A step that only waits marks
  nothing. The mark is set before a fork copies the branch, so each
  alternative keeps it.
- **Reached**: the approximation's work has been attempted at least once
  (`Task.attempted`, kept by copies, and by work that replaces it at its
  place as the same computation: a call taken by declaration that becomes
  its range's `assume`, a call made late, a for's continuation). Until
  then every step came from earlier work, and the run, which takes the
  first work it can in list order, has not reached the real work either.
- **Around it**: the branch passes its own doubt down into every search it
  steps (`StepContext.doubt` in `src/machine.ts`), so a step inside an
  `all`, a `one`, an `if`, a for's condition, a range's `assume` or the
  Skolemise chain counts the approximations of every branch above it.
  A verification nested in a world starts a world of its own, and its
  worlds start with no doubt.
- **Not its own work**: a step of the approximation's own machinery is not
  in doubt of it: its own decision, the steps of a search it runs (a
  range's alternatives; a for checked per item kind's rounds and
  condition; an ascription's Skolemise chain), and a call's matches beside
  its `opaque` step, which run for real (known by the call's identity).
  A second approximation inside them still counts.
- **Unresolved**: read from the work's live state (`liveApproximation`),
  never from the marks. The marks travel by themselves: a search that ends
  (gives its result, fails, discharges) with a marked branch, or one still
  on such work, marks the branch that ran it; a for checked per item kind
  counts only the rounds of cells the world does not say, without asking,
  that no item lies in (`EachState.taint`); and **a for that delivers a
  success of its condition** gives its branch the marks of what led to it,
  the success and the alternatives that failed before it, before its body
  runs: the body may fail at once, and the for never asks again. A search
  also counts as unresolved while a branch of it that has not ended is
  marked: it may be where a run's is not (stuck, where a run's alternative
  failed and the `one` gave 7), and a step of the branch around it, a
  failure say, may end the world before the search passes its mark on.

A world left stuck or with results also says nothing if some approximation
in it is unresolved at its end. Such a world reads `unresolved`, except one
left stuck on a call taken by declaration or on a for that waits, which
keeps its words (`declaration-waits`, `for-waits`). The rule is read from
the work's own state, never from the scheduler's gates. The scheduler is
the Machine's own: no choice or effect waits longer for an approximation;
one that goes on past it is in doubt instead.

Rule D subsumes the marks it grew from: a choice that fires, a search that
may use references that starts, a branch that fails (or a fork whose
look-ahead fails it), or a round that forks, while an approximation is
unresolved. Those marks also read a search's branches that had ended with a
mark; rule D reads them through the marked branch that has not ended
(above). Two are kept: the choice mark (`choosesInRun`), which also counts
an approximation not reached yet, and without which a test reads
differently (review I1's program, below), and which a fork's look-ahead
failure goes through first; and the effect-order mark of a call taken by
declaration that decides while earlier work may use references, which
rule D does not see: the call's decision is its own work, and the work
before it need not be an approximation. With

```
g(n: any)<fails>: int := if (1) then { fail } else { var z := 0; z };
f(x: int)<fails> := { h: any; h[0]; g[x] }
```

g is proved, and `f[0]` is stuck: `h[0]` holds the start of g's
effectful `if`. The other marks were removed.

A for over a tuple of unknown length whose rounds may use references, in a
program that has them, is not modelled: a run's rounds run in the for's
own branch, where one that may still use references (an unknown call, a
`var`) holds a later one's reference operations back, as a choice holds
later choices, and rounds checked apart do not keep that order.

So, with

```
f(x: tuple)<decides> := {
  x[1] = 0;
  q := all{ (for (c: x) { if (c = 1) then { 1 | one{ () + 1 } } else { fail | fail } }) | 1 };
  for (v: q) { one{ () + 1 } };
  (fail | fail)
}
```

the inner for waits (a failing item beside one that holds), the `all`
with it, and the last `(fail | fail)` fires and fails while the `all` is
unresolved: the world says nothing. A run on `(0, 0)` is stuck (the for
fails, `q` is `(1,)`, and the later for's `one{…}` holds the choice
back), and one on `(1, 0)` fails. And with

```
f(x: tuple)<succeeds> := {
  y: any;
  r := for (c: x) { y > 0; c };
  s := r + (1,);
  q := one{ { for (s = (1,)) { one{ () + 1 } }; (fail | fail) } | 7 };
  y = 1; q
}
```

the `one`'s first alternative sees s unbound, and its fork fires and fails
while the first for waits: a step in doubt of the for around it, and the
world says nothing (before rule D, verify proved it). On `()` a run has
r, then s, at once, the inner `one{…}` holds the fork, and the run is
stuck; on `(1,)` it gives 7. Likewise a binding in an `if`'s condition, a
`one` that commits or a for that delivers its fallback round, where a run
first aliases a local to a rigid outer unknown (review 2's variants), a
fork in the Skolemise chain of `h: t := 1` beside an `all{ one{ z > 0 };
g[0] }` waiting on z, and a for whose condition's success, marked so,
it delivers to a body that fails at once. These are the programs of
`doubtRepros` in `src/testing/approximations.corpus.ts`, each held to its
verdict and the Machine's runs in `src/verify.doubt.test.ts`.

### The effect gate past a for that ended

A for checked per item kind that ended stuck for good answers the effect
gate from what it left, not from its syntax (`eachMayUseReferences` in
`src/each.classes.ts`). In a run, the for's own work waits by effect order
while its generator is open, and so does a stuck round's leftover work
that may still use references; leftover arithmetic stuck on `() + 1`
holds nothing, and once every item is delivered the generator is done.
Verify's rounds do not say which item a run reaches, nor, in a filtering
for, whether an item's filter or its body is what is stuck. So the answer
is:

- "no" where no stuck round's leftover may use references, and no stuck
  round's filter is still open (a filtering for's round runs the filter
  and the body as a for of its own, decided once the filter is done; a
  round speaks for every item of its cell): with `m(n: any) := alloc(n)`
  in the program, `f(x: tuple)<fails> := { for (c: x) { () + 1 }; for (c:
  x) { one{ () + 1 } }; (fail | fail) }` is stuck, with example `(0,)`, as
  a run is (it was proved, gap 7 of an earlier list), and `for (c: x; 1) {
  () + 2 }` before an effectful `if` is proved;
- "yes" where every stuck round's leftover may use references;
- "doubtful" otherwise: the gate lets work through, and the for counts as
  unresolved, so a world that goes on past it says nothing. With `for (c:
  x; if (c = 0) then { () + 1 } else { 1 }) { () + 2 }` first, a run on
  `(0,)` has its filter stuck with the generator open, and one on `(1,)`
  only its body: a later `for (c: x) { one{ () + 3 } }; (fail | fail)`
  fails on `(0,)` and is stuck on `(1,)`, and a later effectful `if` the
  other way round. Both are inconclusive.

### Captures the program binds later

A verification reads its function's captures as rigid proxies, refreshed
as the program binds them (proviso 2). Work that needs a capture's value
waits, where a call the program makes once it is bound goes on; a step
taken past that wait may be one the call takes in another order, or never:

```
f(x: int)<succeeds> := {
  outer: any;
  if ({ w: any; for (t = 1) { w = outer }; w = 1; w = 2 }) then { 8 } else { 7 }
};
t := 1
```

Run with t open, `t = 1` waits, `w = 1; w = 2` fails the condition and f
gives 7; called once t is bound, the for aliases w to `outer`, `w = 1`
waits, and the call is stuck. Nor is a wait the only way to read one: a
lookup `(outer,)[t]` with t open chooses among the positions where a known
t picks one, and closures whose captures the program later makes the same
cell are unequal before and equal after.

So a verification runs once the branch that made the function can step no
more: its verify work is tried after every other piece of work of the
branch, and a step that would end the branch (a failure, a broken check)
first lets the branch's verifications run. By then what the branch binds
is bound, f above is stuck with example 0, and mutually recursive
functions, or a function calling one defined after it, see each other. A
world that still reads a captured cell unbound, through any dereference a
step makes (a unification, a lookup, a comparison of closures), says
nothing (`open-capture`): the cell is marked when the world's proxy of it
is made (`Store.opens`), and a read marks the world
(`WorldHolder.readsOpen`). Whether the program binds the cell later is not
asked: a function and its capture may leave the branch together, in a
search's answer, and be bound where the branch's store no longer sees.
An unbound cell a capture only reaches, as one a closure it holds
captures and never reads, costs nothing. Copies of a verification that a
fork made before it ran run apart, and are still known as one (one
request per verify work, `verifyRequest` in `src/evaluator.ts`).

### What it costs

As the Machine runs these programs:

- a binding that releases an approximation is a step in doubt of it:
  `f(x: tuple)<succeeds> := { z: any; r := for (c: x) { z > 0; c }; z = 1;
  if (1) then { r } else { var h := 0; h } }` says nothing, though a run
  over `()` gives `()` and one over `(0,)` gives `(0,)`; as do two fors
  waiting on the same unknown before it is bound, and `for (c: x) { y > 0
  }; y = 1` in a function that binds its own y;
- so does a step beside one, whatever the step: a for whose fork lies in a
  cell no item lies in, beside a for that waits;
- a for stuck only as a "may" is no evidence of a stuck run either:
  `r := for (c: x) { all{ g(c) } }` with `g(n: int)<decides>` says
  nothing, though a run on `(0,)` is stuck;
- a world that fails by work that waits on nothing of the approximation
  says nothing too: `{ g[x]; (10, 20)[x] }` on a non-integer `x`, with g
  waiting on its matches for good, fails in a run;
- a witness rule D gives up: `f(x: tuple)<succeeds> := { y: any; outer:
  any; r := for (c: x) { y > 0; c }; q := all{ w: any; for (r = 0) {
  one{ () + 1 } }; ({ w = outer } | fail); w = 1; w = r }; y = 1; q }` was
  stuck with example `()`, and is inconclusive;
- a choice beside an approximation not reached yet still marks the world
  (the kept choice mark): an inlined `(a: any; a > 0; (r: int := x) where
  a = (1 | 0))`, whose choice fires beside the ascription's waiting step
  (review I1's program, which a run gives one result);
- a capture the program never binds, read by a world, makes the function
  inconclusive where a world stuck on it once gave a stuck finding:
  `y: any; f(a: int) := 8 - (3 * y; a)`, stuck in the authors' rewriter,
  and `exists c { g(u: int)<succeeds>: int := { c > 0; u }; … }`.

Over the differential oracle's seeds 0 to 149, rule D and the changes
beside it took the proved verdicts from 33 to 28 and the findings with an
example from 80 to 77, and made 11 more functions inconclusive; some of
those proofs were false.

### Known open gaps

Each checked against the Machine (replay and the grid):

- **Relative to the program, a program that mentions references.**
  `f(x:tuple)<decides> := { x[1]=0; for(c:x){if(c=0)then{fail}else{h:any;
  h[0]}} }` is proved alone, and `f[(1,0)]` fails in that program. In any
  program that mentions `alloc`, even unused, `h[0]` may use references
  and holds the generator, and the run is stuck; verified in such a
  program, f is inconclusive (its rounds may use references). A verdict
  holds of the program it was verified in ("What proved claims"), which
  the differential oracle's `alloc-context` mode checks by verifying the
  larger program again.
- **Witness, a world's blocker confirmed by another's.**
  `d(n:int)<decides>:int := n; f(x:int)<decides> := {
  if(d[x])then{1}else{ord(0)}; ()+1 }` confirms `0` for a finding naming
  `ord(0)`, which `f[0]` never reaches.
- **Witness lost while a generator runs.** `f(x:tuple)<decides> := {
  for(c:x; 1 | (()+1)){ord(0)}; 1 }` finds no example, though `(0,)` is
  stuck at both sites (the snapshot has no `for-result` task yet).
- **Precision, a step past an unresolved search.** `f(x:int)<succeeds> :=
  { z:any; all{one{z>0}; g[0]}; if(1)then{1}else{var a:=0; a}; z=1 }`
  (with `g(n:any)<fails>:int := fail`) says nothing: the `all` waits,
  with the call `g[0]` taken by declaration inside, and the steps after
  it, `z = 1` among them, are in doubt of it; `f[0]` gives 1.
- **Precision, an excluded inner cell's fork.** A fork in a cell the world
  excludes, inside a for nested in a round, reaches the outer round through
  `forkedBranch` before the cell is filtered.

Found by the differential oracle (`src/testing/differential.oracle.ts`),
each with its repro in `src/testing/approximations.corpus.ts` and the
entries of `KNOWN` in `src/verify.differential.test.ts` that cover it:

- **Replay, a witness drawn outside its world.** `witnesses` in
  `src/world.witnesses.ts` draws a tuple of unknown length the world knows
  nothing else of from fixed candidates, without `Skolem.allowed` or the
  length of a for's result: for `f(x: tuple)<decides> := { r0 := for (c: x;
  { c = 0; () + 1 }) { 1 }; (1 | 2) }`, the world "no item of x is an
  integer equal to 0" is replayed on `(0, (1, 2))`, where it says 2 and the
  run is stuck. A replay mismatch of the oracle, not of verify's verdict
  (findings' witnesses are confirmed by a run). KNOWN: `WITNESS_OUTSIDE`.
- **Witness, a count broken in a later alternative of the matches.**
  `t(n:any)<iterates> := 0 | 1; f(x:t)<succeeds> :=
  if(x=0)then{fail}else{1|2}` finds "may give several results (no example
  found)", though `f[0]` gives two results from the second alternative.
  The example search reads a body's count per alternative from the checked
  form, whose `check<succeeds>` is stuck on the first alternative's count
  and holds the second; likewise "may succeed" for `f(x:t)<fails> :=
  if(x=0)then{1}else{ord(0)}`, whose call is stuck after publishing `1`.
  KNOWN: `COUNT_EXAMPLE`.

What is left is checked by no repro, or costs answers:

- one approximation, the declared range (`assume`), has no program where
  leaving it out changes a verdict: it is kept as the run's order says,
  untested;
- a search's ending counts every branch of it, also an `if` or a `one`
  whose alternatives after the one taken still wait on an approximation,
  which a run never reaches: such a world says nothing;
- `Waiting.inside` names the outermost for of rounds that differ; a for
  nested in one of its rounds is not asked of the run;
- passing doubt down into searches (`StepContext.doubt`) changes no
  verdict of the tests, the corpus or seeds 0 to 149: every way found for
  an approximation around a search to resolve is a step of that branch,
  itself in doubt, or a capture the program binds in stages, which the
  verification, run once the branch can step no more, no longer sees (the
  program of implementation review 1, §7, is now a stuck finding a run
  confirms). It is kept as the rule states it;
- the costs above.

## The solver

`src/solver.ts` keeps facts `x + k ≤ y + k'`, `<`, `=` and `≠` over integer
skolems. All but `≠` are difference constraints `a - b ≤ k`, kept as a closed
difference-bound matrix (a zone), so `assume` and `entails` are exact for
them. A disequality is unsat where the zone forces equality, and sharpens a
bound it sits on (`n ≥ 0, n ≠ 0` gives `n ≥ 1`); nothing else is drawn from
it. The solver is incomplete but sound: it never claims "unsat" or "entailed"
wrongly. Facts are capped at 32 variables; a fact past the cap is dropped,
which can keep a world no argument takes (a possible false finding, never a
missed one). `src/solver.test.ts` checks it against brute force over a box of
integers.

**Characters are code points.** A skolem known to be a character is held
in the facts as its code point (`characterTerm`): `x = 'a'` is `x = 97`,
and `x ≠ y` on two characters is a disequality. `ord(c)` is then an integer
skolem with the fact `ord(c) = c`, and `0 ≤ ord(c) ≤ 1114111`; comparisons
on it bound the character itself (`isDigit(c: char)<decides>: char := {
ord(c) >= ord('0'); ord(c) <= ord('9'); c }` is proved). A witness's
character is the one the facts pin it to, or a printable ASCII one at an
end of its bounds (`ord(c) < 48` gives `'/'`), or a letter or digit inside
them; one that a literal would not read back as (a surrogate, past the
range) is never written: the world then has no witness, rather than a
wrong one. A world whose characters can only be unprintable (`ord(c) <
32`) has none either, nor one whose only character is a control character,
which no literal holds; past ASCII the low end of the bounds is tried
first, then `é`, `λ`, `€`, `😀` and the high end (`ord(c) > 200` gives
`'É'`).

A known imprecision: the facts are a zone, convex, so they cannot leave out
the surrogates U+D800 to U+DFFF, which are no characters. A world such as
`ord(c) = 55296` describes no argument, yet is not discharged: its finding
is a "may … (no example found)", as no witness is written for it.

**Bounds on arithmetic.** A computed skolem keeps its defining equation
(`World.computed`) and gets the bounds its operands' bounds imply, when it is
made and again whenever a comparison is assumed (`withBounds`, one pass,
operands first): `r = a + b` gives `a + min(b) ≤ r ≤ a + max(b)` and the same
with the operands swapped; `r = a - b` gives the zone's bounds on `a - b` and
`a - max(b) ≤ r ≤ a - min(b)`; `r = a * b` gives the corner products when all
four bounds exist, the sign rules otherwise, and `r ≥ a` (`r ≤ a`) when `b ≥
1` and `a ≥ 0` (`a ≤ 0`). These follow from the facts, so they exclude no
argument; a contradiction discharges the world. They prove rows range-sum and
mult. Only bounds of a product are kept, so `y := x * x; y < 0` is a world no
argument takes ("An example for every finding").

## Reading the worlds

When no world is running, each is read (`readWorlds` in `src/verify.ts`):
failed in the parameter's matches, it is no call; its check passed, it is
fine; its check saw a count the effect does not allow, it is a violation;
stuck, it is a stuck finding or inconclusive (below); discharged, it stands
for no argument; abandoned (a budget, a step not modelled), it makes the
verdict inconclusive. A finding shows the path condition of a world as its
counterexample, and as culprits the sources of the failing (for "several
results", succeeding) steps.

**A check with the wrong count is stuck**, as in Essential Verse, whose
rewriter has no rule for it. The rest of its branch runs on, and a failure
there fails the branch (`check<succeeds>{ fail }; fail` fails). A world with
a broken check in its body or matches is a stuck world. Only the
verification's own check ends a world with an error, on a count its effect
does not allow (`checkInto` in `src/machine.ts`); the machine holds that
error back until the matches are done.

**Stuck is a verdict of its own.** The authors reject a function with a
stuck copy like any other; funl reports "may get stuck" apart from "may
violate" (rows T4, T44, Rec2). A stuck world is one of three things
(`stuckBy`), asked in this order:

- a call taken by declaration, or its range, waits among the stuck work:
  inconclusive (`declaration-waits`). That step waits longer than a body
  might ("The audit of skolem steps"), so the run may be stuck, fail or go
  on;
- a for over a tuple of unknown length waits on its body: inconclusive
  (`for-waits`, "A for over a tuple of unknown length");
- a parameter's match still waits: the run is stuck in the call ("What is a
  call");
- otherwise the body is stuck as a run on such an argument would be.

### What is a call

**A call whose parameter's match fails is not a call. Any other run, one
where the match never finishes included, is read like a call and blamed on
the function, unless a declared type answers for itself.** The authors' `u ⇝
at` is inside the `verify` block, and they reject each case below.

`x: nat` with `nat(n: any) := { n >= 0; n }` waits forever on a tuple. The
matches run the type where the call is, so the call is stuck. A type with no
declared range is run inline: the world is the function's, "may get stuck"
(row nat-loose, `loose(n: any)<decides> := { n >= 0; n }; f(x:
loose)<succeeds> := { x >= 0; x }`; the authors reject `f(x:any where x >=
0)<closed> := 1` and accept `x:int where …`). A type that declares its effect
and range is taken by its declaration and answers for itself (row
nat-declared, `strict(n: any)<decides>: nat := { int[n]; n >= 0; n }; f(x:
strict)<succeeds> := { x >= 0; x }`: both are proved).

**A held check.** Where the function's check ends while a match never
finishes, the world is still a call, but its check is verify's, and a run has
none. The machine holds the check (`WorldOutcome.checkHeld`), or a
`check<decides>` or `<fails>` with no result fails the world at once
(`WorldOutcome.failedIn`). Only one ending is read (`heldEnding`): if the
body counted results, each waits on the matches in a run, which never finish,
so the call is stuck; if it gave none, the world is inconclusive
(`held-ending`). The check changes how such a run ends: a pending match that
may still choose holds the body's choices back in a call, while inside the
check they run freely. With `t(n: any) := if (n >= 0) then { (1 | 2) } else {
0 }`, the world of `f(x: t)<decides> := (fail | fail)` fails twice, while
`f[()]` is stuck before the body's choice.

**A world stuck only because of verify's check is no call.** The check is a
search, which may read the unknowns around it but not bind them. With `t(n:
int) := exists y { y >= 0; y }`, `f(x: t)<succeeds> := { x = 0; 1 }` binds
the `y` the type made: every call `f[0]` returns 1, while the world waits:
"Outer variable y can be checked but not bound inside this search". The
machine keeps on each branch the variables work there waited to bind
(`Branch.rigidWaits`); a world whose check waited on a variable of the
world's own (which only the matches can have made) and never bound it is
inconclusive (`binds-across-check`), before any other reading. A capture is
not such a variable (proviso 2), nor is one a search inside the body may not
bind, which is rigid in a call too. Letting the check bind it would be a rule
of funl's own, wrong where two alternatives bind it differently; with the
type called in the body (`y := t[x]; y = 0; 1`) the function is proved.

**A choice in the parameter's matches**, as the authors'. With `t(n: any) :=
(n | n)`, a call of `f(x: t)<succeeds> := 1` gives two results. The match is
outside the check, so each alternative is a world, verified on its own: `f`
is proved, with the note "The parameter's matches make a choice: the effect
is checked for each alternative".

## Calls

| Callee                                                       | Inside a verification                                                                                                                          |
| ------------------------------------------------------------ | ---------------------------------------------------------------------------------------------------------------------------------------------- |
| a contract's wrapper around a skolem function                | taken by declaration: the function type's count and range (`contractAroundSkolem`)                                                             |
| declared range and a count other than `<iterates>`           | taken by declaration, as the authors' Skolemise (`declaredRange`)                                                                              |
| inlined, its body reaching an ascription of its value        | from the ascription on, taken by declaration ("Skolemise")                                                                                     |
| anything else, not already running on this work's call chain | inlined, as the authors'                                                                                                                       |
| already running (re-entrant), with a declared range          | taken by declaration: the declared count by induction, the result a skolem the range accepts                                                   |
| re-entrant with no declared range, or `<iterates>`           | not modelled: inconclusive                                                                                                                     |
| a skolem in the argument that `type` holds of                | taken as `<decides>` with no range: no result, or a fresh skolem (`callToType`)                                                                |
| any other skolem called with no function type                | a split on "is a tuple", then on "is a function": a tuple is indexed; a function is not modelled (inconclusive); neither is stuck, as in a run |

A call is taken by declaration only with the hypotheses of the declaration
established at the call ("The hypotheses of a declaration"). Where one is
open, a call that is not re-entrant is inlined, which is exact; a re-entrant
one is inconclusive.

**Taking a call by declaration** (`callByDeclaration`, `finishByDeclaration`
in `src/declaration.ts`). The parameter's unification and the body's domain
statements run for real, so a call outside the domain still fails (`g(n:
nat)<succeeds>: ((r: any) => fail) := n` on a negative argument is a failed
call, not a discharged world). Then an `opaque` step, which waits while work
to its left belongs to the call (`domainPending`) and, as a choice does,
while earlier work may still choose. By the effect: `<fails>` fails;
otherwise a result skolem is made (`resultSkolem`, recording the callee in
`World.relies`), `<decides>` splits the world on whether the call returns,
and the declared range runs on the skolem in an `assume` search
(`assumedInto`). The range's one result is the call's; with none, or stuck
for good, the world is discharged; with several, or a stuck check inside it,
the world is abandoned. Running the range, rather than assuming "the result
is in t", is exact for a range that changes its value (row range-shift) or
returns something else (range-captured, range-dispatch).

**Recursion** is detected as it happens: each task carries the chain of calls
it runs inside (`Task.calls`), and a call to a function term on the chain is
re-entrant. Re-entrancy is by function term: a call to another closure of the
term is taken by the term's declaration, which that closure's own
verification checks. With no declared range nothing stands for a recursive
call, and the verdict is inconclusive ("Verify does not unfold recursion, and
this recursive function declares no range to take its call by"). Mutual
recursion needs nothing more: verifying `even` inlines `odd` and takes the
call back to `even` by `even`'s declaration. (`VerifyLimits.unfoldRecursion`
inlines recursive calls instead; only a guide example uses it, to show the
unfolding run out of budget.)

**A call to a type** (`callToType` and `finishTypeCall` in
`src/declaration.ts`). A call to a type is assumed to give at most one
result and not to get stuck. For a closure that holds by its declaration:
`type` rejects one declared `<iterates>`. A `type{e}` term and a built-in
declare nothing and pass `type` all the same (`t := type{1 | 1}; all{t[1]}`
gives `(1, 1)`, and `read` and `write` are types), so for them it is
assumed, as a function type is of the argument. A call `t[x]` to a skolem
the world knows to be a type (the question "type", which only `type[t]`
asks) is taken as one result or none, as `<decides>`, with no range: a
`type-call` step, which waits as a choice does, then splits on "it
returns": no result, or a fresh skolem of which nothing is known
(`World.typeResults`). Each call has its own result and its own split, even
the same written call reached again in another alternative or round; the
second is named `t[x] (call 2)`. The hypotheses are those
of a function type: count, the skolem is part of the argument
(`isArgumentPart`), which the verification assumes of it (proviso 1); step, the
argument holds no unknown; domain, there are no matches; known-result, the
result may be anything, so a world that takes one is inconclusive
(`trustsOpenResult`). So `f(t: type, x: any)<succeeds> := t[x]` is violated
("may fail"), and `f(t: type, x: any)<decides> := t[x]` is inconclusive
(`open-argument-result`). A skolem known only to be a function (`t = g`
splits on it) is not a type.

**`<iterates>`.** A call taken by declaration stands for one result or none,
and `<iterates>` allows any number, so an `<iterates>` callee is inlined, and
a recursive one, or a function type's, is inconclusive.

### The hypotheses of a declaration

Taking a call by declaration is a proof step. Its hypotheses are listed once
(`hypotheses` in `src/declaration.ts`) and established at the call
(`discharge`), or the call is not taken.

- **count**: a finished call has the count the effect allows. Established by
  a verification of the callee: the closure is one the program's run made
  (`closure.inside` unset), and the report holds the world to that
  verification's verdict (`World.relies`, `relative`). For a function type:
  the wrapper was made by the verified function's own parameter matches
  (`closure.inside === "matches"`) around a part of its argument
  (`isArgumentPart`), which is what the verification assumes (proviso 1).
  For a type, the same: a part of the argument.
- **step**: the call does to the caller's branch only what the step taken
  for it does. Established when the argument and the callee's captures hold
  no unknown (`reachesUnknown`, through tuples and captured functions), so
  the body binds nothing of the caller's; and the step waits as a choice
  does.
- **domain**: the argument is in the callee's domain. Integers and tuples
  are checked by the matches, which run for real; a function type's match
  only wraps, so the hypothesis is open where the matches may make a
  contract (`mayWrapArgument`).
- **known-result**: a result holds no unknown. Settled in the report: a
  callee with `knownResults: false` makes the world say nothing, and a
  function type whose range allows more than an integer makes the verdict
  inconclusive (`trustsOpenResult`, reason `open-argument-result`), as does
  any result of a call to a type.

So a closure made inside the verification (`closure.inside` set: a
factory's result, an inner function) is never taken by its declaration,
which no verification checks. A call whose argument or captures hold an
unknown is inlined, since the body may bind it; where it cannot be
(recursion, an unknown function) it waits, marked late, and if the unknown
then comes, the world is abandoned, since the body would have run first.

### The audit of skolem steps

A step on a skolem must be the same kind of transition as the step on the
value it stands for, not only reach the same outcome, because the scheduler
treats kinds differently: a choice waits behind earlier work that may
choose, and blocked work is a stuck run, not a failed one. The table under
"Skolems and worlds" gives each step on a skolem beside the concrete one.

A call taken by declaration is deliberately not the concrete step: the body
is not run. Its unification and domain statements are the concrete ones, in
the concrete order. What the declaration does not say is the kind of each
step of the body: it may fork (and then wait behind earlier work that may
choose), fail at once, or return at once. The step taken for it is the most
patient of these: it waits for the matches, and as a choice waits. So a world
can only wait where the run goes on, never go on where the run waits, and a
world left stuck with such a step waiting says nothing. The step is no
barrier to later choices: whatever holds it back is earlier work, which holds
them back too.

### Why taking a recursive call by its own declaration is not circular

The claim proved of a function is P: "every run on a ground argument of the
domain that ends gives a count the effect allows, and is not stuck". A run
ends when none of its work can run any more, with results or stuck; one that
diverges, or that the nesting limit cuts, does not end (proviso 4). Stuck
means stuck anywhere in the call, body or parameter's matches.

The proof is an induction on the number of machine steps of a run that ends.
Take a run ρ of `f[a]` that ends, and assume P of every shorter run. Take a
call in ρ back into a function on the chain, `f[b]`, which the verification
takes by declaration. Its argument and the callee's captures hold no unknown
(hypothesis "step"), so the work it adds to ρ's branch is that of a run of
`f[b]` by itself, except that a fork in it waits behind earlier work of the
caller that may still choose. That work is strictly less than ρ, and one of
four things happens to it:

- It ends as the run of `f[b]` does. That run is shorter, so P holds of it:
  not stuck, with a count the effect allows, of results the range accepts.
  That is what the step taken for the call gives in some world: a result
  skolem the range accepts, a failure, or for `<decides>` one copy of each.
- It waits for good inside the callee's body. Then the run of `f[b]` by
  itself is stuck, and shorter than ρ: P excludes it.
- It waits for good in the parameter's matches of `f[b]`, or as a fork
  behind earlier work. The matches run for real in the world, and the step
  taken for the call waits wherever a fork waits, so the world is stuck with
  that step waiting: inconclusive, not proved.
- It is cut: other work fails its branch, and the world too.

So, up to its recursive calls, ρ takes the steps of one world: the worlds
split on every question the body asks of the argument and of each result,
and one has ρ's answers. If the function is proved, that world passed its
check or failed in the matches, and is not stuck; so ρ has a count the effect
allows and is not stuck. That is P of ρ. P is used only of strictly shorter
runs, and never to conclude that a run ends.

What the argument takes from elsewhere: that the step taken for a call and
the call's own work agree on when they wait (argued in "The audit of skolem
steps", tested by the grid oracle); proviso 2; and that the function is
proved. One with a finding has no P to assume of its shorter runs, so what
its worlds conclude from its own declaration, a discharge above all, is not a
fact about runs, and its findings say "may".

## Skolemise

Verify follows the authors' Skolemise for every ascription it reaches, with
the departures below.

**The rule in the rewriter** (`reduceOfType`, `Red.hs` 1771-1791). Inside a
verify, an assertion `e |><fx> t`, once `t` is a value, becomes `z = t[sk]`
for a fresh skolem `sk`, placed at the top of the innermost `verify`, outside
every check, so a copy where `t` rejects `sk` vanishes; the assertion's value
is `z`, and `e` is dropped with whatever it would do. `<succeeds>` gives the
copy with `z`, `<decides>` that copy and a failing one, `<fails>` only the
failing one. Outside a verify the assertion is the call `t[e]`, its effect
ignored; inside one, with `t` not yet a value, it waits. An ascription's
effect is `Succeeds ∩ fx`, always `<succeeds>`; `:t` in a range has the
function's own `fx`.

A declared range `f(p): t := e`, as well as `:t = e` and `x: t := e`, is the
assertion `e |> t`. Which assertions a verify reaches depends on where the
code is matched (`matchOfType`, `Mcolon1`/`MColon2`):

| Term                       | in a range (the body's value)                                      | in a domain (a statement, an operand)                    |
| -------------------------- | ------------------------------------------------------------------ | -------------------------------------------------------- |
| `e \|> t` outside a verify | TOfTypeXR: `(x ⇝ e) \|><Succeeds ∩ fx> t`, an assertion            | TOfTypeXD: `x = t[e]`, a plain call, no assertion        |
| `e \|> t` inside a verify  | TOfTypeVR: `y = e; check<succeeds>{ t[y] }`, checked, no assertion | TOfTypeVD: `y = e; check<succeeds>{ t[y] }; y \|><fx> t` |
| `:t`                       | Mcolon1: `x \|><fx> t` on the matched input                        | MColon2: `t[x]`                                          |

A function's term is matched twice (`matchFun`): its verify's copy inside a
verify ("V" forms), the lambda the program calls outside one ("X" forms). So
the function's own verify checks a range ascription (VR), skolemises a
statement after its check (VD), and skolemises `:t` in its range (Mcolon1).
A caller's verify runs the callee's lambda: its statements run (XD), and a
range ascription or `:t` its value comes from (the end of a block, an if's
branches, a choice's alternatives) is skolemised (XR). A recursive call is
inlined the same way, so a range ends the unfolding. A function made inside
a verify from the verified function's own code gets the V forms and no
verify; one made by a callee's code (a factory, a curried definition) gets
the X forms and a verify of its own where it is made.

**In funl.** One body serves a run, the function's verification and its
callers'. The parser marks two assertions (`src/ast.ts`): `ascription`, `e |>
t` in a range, whose body is VR's check; and `ofType`, `:t` in a range or the
end of a statement. A function whose body is an ascription has its range
(`lambda.range`), in both spellings. A declared range whose type is not a
name evaluates the type before the body, as it must be known to skolemise
without running the body. `skolemiseAt` (`src/skolemise.ts`) decides at the
step, by whose code the work runs:

| Reached                                                      | Rewriter                            | funl                                                                               |
| ------------------------------------------------------------ | ----------------------------------- | ---------------------------------------------------------------------------------- |
| own body, range ascription                                   | VR, checked                         | the same                                                                           |
| own body, statement `z: t := e`                              | VD, skolemised                      | the same, after the check; run where the value holds an unknown (a)                |
| own body, `:t` in the range                                  | skolemised                          | **run**, t on the unknown input: stuck (b)                                         |
| an inlined callee the program made, range ascription or `:t` | XR, skolemised                      | the same: from the assertion on, the call is taken by the callee's declaration (c) |
| an inlined callee, statement                                 | XD, `t[e]`                          | run, as in a run                                                                   |
| function made in the verification from its own code          | VR, VD                              | the same                                                                           |
| function made in the verification by a callee's code         | XR, skolemised, verified where made | **run, then forgotten** (d)                                                        |
| a contract's wrapper made by the program's run               | Mcolon1, skolemised                 | the same                                                                           |
| a contract's wrapper made in the verification                | Mcolon1, skolemised                 | **run, then forgotten** (d)                                                        |
| an `<iterates>` function's ascription                        | (no source syntax)                  | **run** (e)                                                                        |

(c) The step is the `opaque` work of a call taken by declaration: it relies
on the callee, fails, returns or splits by the assertion's effect, and runs
the type on a result skolem in an `assume` search. It is held to the
hypotheses of a declaration for the call it ends (`inlinedCallVouched`);
where one is open, the assertion runs as written. It waits for the work
before it in the call and as a choice does; and while something it reads is
still unknown it is a barrier to later choices (`ascriptionOpen`), since a
later choice could bind such a name on one alternative only.

**The departures (a), (b), (d) to (h)**, each approved by the user. Each runs
the assertion (exact), splits it, or runs it before forgetting its value,
where the rewriter skolemises. The labels in parentheses are rows of the
table below.

- **(a)** A statement's value that holds an unknown runs: one skolem would
  stand for a value the alternatives bind differently, and prove a function
  whose calls give two results (A1).
- **(b)** `:t` in the function's own range runs: nothing checks it, and a run
  of `(x: int) => :int` is stuck. The rewriter accepts it; funl reports it
  stuck, and its callers are skolemised by (c), relative to it (S4, P12).
- **(d)** A function made inside the verification by a callee's code, and a
  contract's wrapper made there: funl verifies no function where it is made,
  so nothing stands behind its ascription. It runs as written, then each
  value it gives is forgotten (`forgetAfterRunning`), as the function's own
  statement's value is; a value holding an unknown is kept, as in (a). That
  proves less than running it, never more. The rewriter verifies such a
  function where it is made and skolemises. They agree where the function
  keeps its type (R3-1, P7, P8). Where it does not, funl's run fails or is
  stuck before anything is forgotten (H15, J1).
- **(e)** An `<iterates>` function's ascription runs: one skolem cannot stand
  for any number of results.
- **(f)** An ascription in a `<decides>` function has the effect `<decides>`
  and splits on whether it returns. The rewriter gives it `Succeeds` and
  proves a `<succeeds>` caller a run fails (D2).
- **(g)** A `<succeeds>` function's count is the sum over its alternatives, so
  it is one ascription's count only where no alternative is made on the way
  to it, before it in its block or around it (`countAt`). Where one is, the
  ascription splits as `<decides>`; in a `for` body, a search, a condition or
  another ascription's value it runs. The rewriter proves callers a run
  breaks (F1).
- **(h)** The dropped part may bind an unknown of the callee's own that later
  work reads. funl runs the ascription when, the work before it done, a name
  its dropped part reads, or the call's argument or captures, holds an
  unknown (`openAscription`). A type still unknown is such a name: the
  ascription runs as written, where the rewriter waits for the type (F2).

All but (g)'s `for` body make verify prove less than the rewriter. (f), (g)
and (h) close soundness holes where Verse's own rule proves callers whose
runs fail.

Also conservative (approved with the other inconclusive cases, "Departures
from the authors"): a recursion through an ascription in a branch has no range (its
body is not one ascription), so it is inconclusive (E1); a statement `z: any
:= (x, 1)` forgets a tuple, which may then be no tuple, and a call to it is
not modelled where it is a function, is stuck where it is neither a function
nor a tuple, and where it is a tuple is read as one (E15: its findings have
no example, the value being forgotten). And a `<fails>` ascription fails, where `<fails>`
intersected with `<succeeds>` is an error in the rewriter.

Measured with the rewriter's verify at `d0eabab` ("rejects" is its verdict on
the caller `f`). funl's verdicts on VD1-VD6, S1-S4, P1-P16, R3-1 and A1 are
pinned in `src/machine.verse.test.ts` ("Essential Verse's verify on
ascriptions"); F1 and F2 in `src/verify.machine.test.ts`, beside a test close
to J1 (a made-inside function whose type rejects its value is not proved).
J1 itself, D2, E1, E15 and H15 were checked by running verify on them, and
are not pinned.

| Row     | Program                                                                                                          | Rewriter             | funl                    |
| ------- | ---------------------------------------------------------------------------------------------------------------- | -------------------- | ----------------------- |
| S1      | `g := ((x: int) => (z := x + 1; :int = z)); f(y: int)<succeeds> := g(y) > y`                                     | rejects f            | violated                |
| S3      | `g := ((x: int) => (z: int := x + 1)); f(y: int)<succeeds> := g(y) > y`                                          | rejects f            | violated                |
| S4      | `g := ((x: int) => :int); f(y: int)<succeeds> := g(y) > y`                                                       | accepts g, rejects f | g stuck (b), f violated |
| P12     | `g := ((x: int) => (:int, :int)); f(y: int)<succeeds> := g(y)(0) < y`                                            | accepts g, rejects f | g stuck (b), f violated |
| P1      | `f(x: int)<succeeds> := (z: int := x - 1; z < x)`                                                                | rejects f            | violated                |
| P5      | `g(x: int) := (z: int := x - 1; z); f(y: int)<succeeds> := g(y) < y`                                             | accepts f            | proved                  |
| P6      | `f(y: int)<succeeds> := (g := ((x: int) => (:int = x - 1)); g(y) < y)`                                           | accepts f            | proved                  |
| P16     | `g := ((x: int) => (:int = (x > 0; x))); f(y: int)<succeeds> := g(y)`                                            | rejects g, accepts f | the same                |
| R3-1    | `g(x: int)(w: int): int := x + w; f(y: int)<succeeds> := g(y)(1) > y`                                            | rejects f            | violated (d)            |
| P7      | `mk(n: int) := ((x: int) => (:int = x - n)); f(y: int)<succeeds> := mk(1)(y) < y`                                | rejects f            | violated (d)            |
| P8      | `gg(x: int) := x - 1; h(k: type{(:int)<succeeds> => :int}, x: int) := k(x); m(y: int)<succeeds> := h(gg, y) < y` | rejects m            | violated (d)            |
| H15     | the authors' HO15: `gg := ((x: int) => ())` through `type{(:int)<succeeds> => :int}`                             | accepts; runs fail   | stuck (d)               |
| J1      | `mk(n: int) := ((x: int) => :int); f(y: int)<succeeds> := (mk(1)(y); 1)`                                         | accepts f            | stuck (d)               |
| A1      | `f(x: int)<decides> := (z: any := _; z = (1 \| 2))`                                                              | accepts f            | violated (a)            |
| D2      | `g(x:int)<decides> := (:int = (x > 0; x)); f(y:int)<succeeds> := g[y]`                                           | accepts f; runs fail | violated (f)            |
| F1      | `g := ((x:int) => (:int = (x > 0; x)) \| (:int = (x <= 0; 0))); f(y:int)<succeeds> := (t := all{g[y]}; t[1])`    | accepts f; runs fail | violated (g)            |
| F2      | `g := ((x:int) => (w:any; (:int = (w = 5; x), w))); f(y:int)<succeeds> := (g(y)[1] = 7)`                         | accepts f; runs fail | violated (h)            |
| E1      | `g(n:int)<succeeds> := if (n < 1) then {0} else {:int = g(n-1)}`                                                 | accepts g            | inconclusive            |
| E15     | a statement `z: any := (x, 1)`, then `z` indexed                                                                 | rejects f            | violated (no example)   |
| VD1-VD6 | declared ranges, `:t = e` bodies                                                                                 | as pinned            | agree                   |

The fuzz `src/verify.ascription.soundness.test.ts` generates callees with
these shapes (ascribed values that fail, choose, are not of the type, or
bind an unknown; declared ranges, curried definitions, factories, every
effect) and callers that use them, replays every world and holds every
proved function to the grid.

## Which functions are verified

As in the authors' design, verify checks the closures the program's run
makes, and a function's report joins those of all its closures. A function
the run makes no closure of (one made only inside another function's body,
or on a path the run does not take) is inconclusive, reason `no-closure`.
Functions made inside a verification are not verified there; calls to them
are run, so the caller's verdict does not depend on what they declare. A
contract's wrapper no value was matched against is not reported. Nothing
bounds how many closures are verified but the run's steps. A fork of the
program copies its verifications; copies whose worlds all end the same
(`foundTheSame`) are reported once. Only functions get verdicts: a call
`f[i]` with `i` a logic variable, or a check outside any function, is not
reported.

## Budgets

Per verification (`VerifyLimits`): machine steps, worlds, and assumptions on
one path (`DEFAULT_VERIFY_LIMITS`: 20,000, 64, 32). Per program: the steps
of the whole verifying run (`VERIFY_RUN_STEPS`, 100,000). The product uses
smaller ones (`VERDICT_LIMITS`: 4,000, 48, 24; `VERDICT_RUN_STEPS`, 20,000),
and a row a budget made inconclusive says "budget". The nesting limit, met
inside a world, abandons it. No bound reads a clock, so `verdicts()` is a
function of the program alone.

## Heap effects and references

Heap effects (`<reads>`, `<writes>`, `<allocates>`, `<transacts>`,
`<computes>`) are parsed and accepted, not checked, as the authors' front end
parses them and their core `Effect` has count effects only. A reference
operation inside a verification abandons the world ("Verify does not model
references yet"), so a function that uses references is inconclusive (rows
ref-write, ref-read). A possible design for references inside a
verification: references allocated in the world are exact (its heap is the
branch's); a read of an older reference gives a fresh skolem; a write to one
is recorded; worlds never share a heap; the recorded operations are checked
against `<reads>`, `<writes>`, `<allocates>`. It is not built.

## An example for every finding

A world's path condition may be one no argument satisfies: in `f(x:
int)<succeeds> := { y := x * x; if (y < 0) then { () + 1 } else { 1 } }` the
world where `y < 0` is stuck, and no run reaches it. So a finding carries an
example, a concrete run that shows it, or says "(no example found)"
(`Finding.unconfirmed`); a definite wording ("fails") needs an example, and
the verdict does not depend on one. The example is a witness of the
finding's worlds (up to four are tried), or else the first argument of the
grid oracle's arguments whose run shows the finding (`Finding.searched`). A
call's ending is read from the call as the program runs it, with no check
added; the checked form gives only the body's count per alternative. The
mechanics, and the step and size bounds on each run, are in
`src/verify.examples.ts`.

A function is run only where it is defined by a statement `f := …` (or `f(p)
:= …`) of the program's top-level sequence, followed by more of the program
(`definedAtTopLevel`): a definition that is the program's last expression,
or one inside another statement's value, gets no example. Brackets only
group: `(f(x: int)<succeeds> := x > 0; 0)` gets an example, while `y := {
f(x: int)<succeeds> := x > 0; 1 }; y` and `f(x: int)<succeeds> := x > 0` get
none. Nor does a function whose parameter
may have a function type (`mayTakeFunctionType`), since no grid argument
keeps the type.

**What a finding shows.** Its condition is the path condition without what
the other comparisons or the parameter's type imply (`minimalCondition`), and
names only what the source writes (`readerText`): `argument.0` for an unnamed
part, `…` for a name the machine made up.

## Oracles

- **Replay** (`src/testing/replay.oracle.ts`). Every finished world yields
  witnesses: integers solving the facts (nearest zero, at the ends of the
  bounds and inside), computed skolems computed from their operands, tuples
  of unknown length as long as their length skolem says ("Tuples of unknown
  length"), and, for a value the assumptions leave open, each kind (an
  integer, `()`, a function, a tuple holding a function). The Machine run on each must end as
  the world says. A function the world knows is declared `<iterates>` is
  `(q: any)<iterates> => q`. A world is not replayed, and listed with the
  reason, where its path takes a call by its declaration; where it takes a
  call to an unknown type as `<decides>`; where it forgets an ascription's
  value; where it asks about an item of a for's summarised tuple; where no
  integers satisfying its facts are found; where it waits on a call taken
  by its declaration, or on a for checked per item kind; where its body waits to bind an unknown
  the matches made; where its check ended with no result while a match never
  finishes; where it has no check to count; or where the parameter's matches
  made a choice (a call's count is the sum over the alternatives, though a
  stuck world is still held to a stuck run).
- **The grid** (`src/testing/grid.oracle.ts`). A proved function whose
  relied-on declarations are proved too, transitively, is run over a grid:
  integers from -4 to 9, eight far from zero (to ±10^12), small tuples, a
  character, strings and tuples mixing them with integers, and the program's
  own boundaries (each integer it writes, with the one below
  and above). A stuck call is a violation; where the call ends with results,
  the checked form's count per alternative must be one the effect allows. A
  run the step budget cuts is passed over. A function whose own parameter
  has a function type, or whose worlds call a type in its argument, is run
  only on arguments the caller supplies as keeping the type or the
  declaration (in the table, the row's own arguments); with none, the grid
  does not apply.
- **The differential oracle** (`src/testing/differential.oracle.ts`, its
  programs in `src/testing/differential.programs.ts`). The two above run
  programs someone wrote. This one generates them from a seed: small
  definitions of `f` built from the fragments that broke verify in review
  (a for over x, or over `x[1]`, with or without a filter, holders, stuck
  steps, gated and ungated failures, forks, cell splits, outer unknowns
  bound later by a step, a choice or an ascription to a type that forks, a
  pending declared call collected into a tuple a later for holds on, an
  earlier generator woken by `q = r + (1,)`, declared callees of each
  effect, a parameter of a user type that may give several alternatives,
  a callee's parameter whose type interacts with its body, ascriptions in
  callees and in inlined helpers, a range type that may discharge, guards
  on x, steps that may use references, and an unused `alloc` definition).
  The reviewers' repros, the known open gaps and the oracle's own review
  repros (`src/testing/approximations.corpus.ts`) are run through it too.
  Each call is observed as the program runs it: stuck, with every piece of
  work it waits on (its place, the fors and searches it waits inside, its
  reason and message), or with results, and the body's count in each
  alternative of the parameter's matches (collected unchecked, so a wrong
  count in one alternative does not hold the next back). Then:
  - where the verdict is proved, violated or stuck and every relied-on
    declaration is proved, f is run over the grid's arguments and every
    tuple of length 0 to 2 over a pool of items (the program's literals and
    their neighbours, a character, `()`, a string, the items of verify's
    witnesses), in every order, of length 3 with every literal the program
    writes in every position, and of length 4 where it reads index 3. For
    "proved", every call that ends must keep the count and not be stuck,
    whatever the findings say. Otherwise, where no world was inconclusive,
    a stuck call must wait as one world of a stuck finding does, and a
    wrong count must be one a finding names. A finding said of every call
    must hold of each, and a finding with no example must have none among
    the arguments verify searches within the budget its search gives a run
    (past it, that is a note);
  - each finding must have an eligible world (finished, nothing of
    verify's own unresolved) that ends as it says; its witness must end so
    in the body, and a stuck one must wait as one of those worlds does:
    each piece of the world's work one of the call's, at its place, inside
    its for, and for a blocker of the program's own (not a scheduler's
    gate) with the same reason and message;
  - replay must find no mismatch. Replay counts only witness runs that
    ended; a run cut at its budget is run again with a larger one, and one
    still cut is listed apart (`cut`), which its callers hold empty.

  A run cut short is never agreement: it is run again with a larger budget,
  and a "proved" with a run still cut fails, in either mode. Verify's claim
  is relative to its program; a second mode, `alloc-context`, adds an unused
  `alloc` definition to a proved function's program (where it mentions no
  reference, by `mentionsReferences`), which changes how a run orders its
  effects (the first of the known open gaps), verifies that program again,
  and, where the function is proved there too, runs its calls in it; each
  failure says which mode found it. Every distinct failure of a program is reported; the first few
  are shrunk, each while it keeps its kind, mode and disputed claim or
  blocker. `src/verify.differential.test.ts` runs a fixed range of seeds and
  the corpus, with the failures known at the time listed by program, kind,
  mode, disputed claim and argument, each run again on its argument; a
  longer run is `FUNL_FUZZ=3000 npx vp test run
  src/verify.differential.test.ts` (`FUNL_FUZZ_SEED` moves the range), which
  also tries longer tuples over the whole pool. Its limits:
  - a verdict less precise than it could be (the precision gaps) is no failure;
  - a world of a program with several closures of f (a choice before f's
    definition) is held to some closure's call, not to its own;
  - a count the counting run cannot establish (a match that waits on what
    the body binds) is checked only against a "proved" (`uncounted`);
  - a stuck run is accounted for by place and the program's own blockers;
    a gate's wording, and a blocker naming an unknown of the world, are
    matched by place only;
  - the argument pool covers tuples up to length 4, of literals the
    program writes; a value computed otherwise is reached only through
    verify's witnesses;
  - a missed example is judged against verify's search order and budget
    as replicated here (without the `: type` arguments), so near the
    budget's edge it may be a note where verify would find it, or the
    reverse;
  - `KNOWN` is keyed by exact shrunk text: a change to the generator means
    rebuilding it.

Over the 68 rows of `src/verify.table.test.ts`, replay runs 190 worlds on 710
witnesses with no mismatch, and leaves 11 worlds, each because its path takes
a call by declaration. The grid holds 186 functions (the shared `nat` and
`three` once per row among them) to 9,472 runs, of which 9,463 finish, with
no violation and no stuck run; the rest are recursion from far arguments, cut
by a smaller step budget.

## Three-way comparison

`src/verify.table.test.ts` holds 68 small functions, 22 translated from the
authors' `tests/verify.versetest` and 46 of funl's own, with three verdicts
each: verify's, the analysis's (`src/infer.ts`), and the authors' tester's.
The first two are asserted by the test. The third was measured by writing
each row in Verse and running it with the authors' tester at `d0eabab`,
built in Docker (`haskell:9.10`, `cabal build exe:tester`). A row's verify
verdict is the worst over its program's functions. For the comparison
`stuck` counts as a rejection (the authors have no such verdict).

No verify verdict among the 68 is wrong on the merits: each row's expected
verdict is checked on the Machine on concrete arguments, and the test
asserts that a row that breaks its effect is never proved and one that keeps
it is never rejected. Nor on adversarial variants near the disputed rows:
`x * 2 >= x` on an int, `x * 2 > x` on a nat and a `one{}` with a gap at 5
are violated with a witness; mutual recursion with `even(n - 2)` is stuck
with a witness; a lying range is stuck itself, and its caller proved
relative to it.

Verify and the authors agree on 50 rows: T3, T4, T15, T16, T39, T43, T44,
T49, T50, Rec2, Dec11, FO20-suc, FO20-dec, Dec8a, Fin2b, HO1, HO2, HO13-arg,
HO14-arg, HO15-arg, implied, not-implied, else, equal, join, nat-not, call,
call-not, nat-loose, nat-declared, nat-ge, minus, sequence, two-vars, alias,
disequal, tuple, choice-in, compound-else, all-escape, unbound-bad,
else-equal, join-identity, unproved, not-exclusive, one-cover, exclusive,
unbound, range-bad and range-shift. Seven of these are stuck in funl where
the authors fail (T4, T44, Rec2, HO2, call-not, nat-loose, range-bad): both
reject, and funl names the reason. T50 and Fin2b pass there with the domain
written `where x = 3`, `type{3}` or a `<closed><decides>` type. The rows using
`nat` were measured with the authors' prelude type, which asks for an
integer first, as funl's shared `nat` does:

```
nat(x:any) := { isInt$[x]; x >= 0; x }          # the authors' prelude
nat(n: int)<decides> := { n >= 0; n }           # the table's prelude
```

Three of these, as the table writes them:

- **Rec2**, `f(n: any)<succeeds> := if (0 < n) then { n + f(n - 1) } else { 0
  }`: stuck in funl on a tuple (`0 < n` only accepts integers), before the
  recursive call. The authors' test is `sum(n:any)<closed>:int := …`, with
  the comment "can't compare any": it declares `:int`, which funl's row drops
  (note 1).
- **HO13-arg**, `gg(x: nat)<succeeds> := 1; f(h: type{(:int)<succeeds> =>
  :int}, x: int)<succeeds> := h(x)`, with `f` used on `gg`: violated, since a
  function of the type may fail where `gg`'s `nat` does.
- **nat-loose** and **nat-declared**: see "What is a call".

They differ on 18:

| Row            | About                           | Verify       | Authors   | Analysis |
| -------------- | ------------------------------- | ------------ | --------- | -------- |
| offset         | x + 1 > x                       | pass         | fail      | pass     |
| nat            | nat x: x + 1 > 0                | pass         | fail      | pass     |
| call-result    | g(x) > x via body n + 1         | pass         | fail      | fail     |
| call-range     | dependent range r > n           | pass         | fail      | fail     |
| range-down     | declared nat range on recursion | pass         | fail      | fail     |
| range-sum      | nat range on n + f(n-1)         | pass         | fail      | fail     |
| mult           | nat x: x * 2 >= x               | pass         | fail      | fail     |
| Rec1           | recursive sum, base n < 1       | inconclusive | pass ¹    | pass     |
| Rec3           | recursive sum, base returns n   | inconclusive | pass ¹    | pass     |
| down           | nat countdown, base n < 1       | inconclusive | pass ¹    | pass     |
| down-equal     | nat countdown, base n = 0       | inconclusive | fail ¹    | pass     |
| down-not       | nat countdown, wrong base       | inconclusive | fail ¹    | fail     |
| down-gt        | nat countdown, test n > 0       | inconclusive | pass ¹    | pass     |
| mutual         | even/odd, no ranges             | inconclusive | timeout ¹ | fail     |
| ref-write      | fact after cell write           | inconclusive | n/a ²     | fail     |
| ref-read       | fact through cell read          | inconclusive | n/a ²     | fail     |
| range-captured | range returning captured value  | fail         | n/a ³     | fail     |
| range-dispatch | range dispatching on shape      | fail         | n/a ³     | fail     |

1. The rewriter does not end on a recursive function with no range. The
   authors' Rec1, Rec2 and Rec3 declare `:int` (`sum(n:int)<closed>:int :=
   …`), which funl's rows drop; the column records the authors' verdict on
   their test. For funl's own rows (down, down-equal, down-not, down-gt,
   mutual) an `:int` range was added on the Verse side. mutual times out as
   written, fails with `:int` ranges, and passes with ranges and `n < 1` as
   the test; in funl, mutual with `: int` ranges is proved.
2. Not expressible: the authors' front end stops on `var`.
3. The rewriter also rejects sound controls of these traps (a range `{r > 0;
   r}`, a body declared `<fails>`), so its rejection says nothing about them.

Why:

- **Verify proves, the authors reject.** offset, nat, call-result, call-range:
  an overflow in the authors' solver (below); call-range passes there with
  `n - 1` and `r < n`. range-down: their solver does not sharpen `n >= 0` and
  `n <> 0` into `n >= 1`; it passes there with `n < 1` as the test.
  range-sum, mult: bounds on a sum and a product, which their solver does not
  keep (it rejects `x + y >= 0` for two naturals, and `x * 2 >= x` in four
  spellings).
- **Verify is inconclusive on recursion with no range**, where the rewriter
  does not end: nothing stands for the recursive call.
- **References** and the range traps: notes 2 and 3.

Against the analysis, leaving aside the nine rows where verify is
inconclusive, verify differs on 15 rows, each listed with its reason in the
test: the seven stuck rows, a case split where the analysis joins, and facts
the analysis does not carry across a binding, a call or arithmetic.

**The authors' solver overflows on `x + 1 > x`.** This is not a departure.
funl proves `x + 1 > x` and the slides' f7 (`inc7(x:int) := x+1;
f7(x:int)<succeeds> := inc7(x)>x`, "Accept f7"), as the slides intend. The
authors' rewriter fails both, from a bug:

- The call is not the cause: the rewriter inlines a known closure, and
  `(x+1) > x` with no call fails the same way. f5 (`inc5(x:int):int`, a
  declared range) is rightly rejected by both.
- The facts are refutable: `not(r1 > u1)` and `r1 = u1 + 1` give a negative
  cycle in the difference constraints `Core/Solver.hs` builds. But
  `Epic/BellmanFord.hs` gives a vertex it has not reached the distance
  `maxBound`, and `shrinkEdge` adds a weight with no guard: across an edge of
  weight +1 out of such a vertex the distance wraps to `minBound`, and the
  poisoned distances hide the cycle. Whether a case is hit depends on the
  order of the vertices: `x - 1 < x` and `x + (-1) < x` pass; `x + 1 > x`,
  `x < x + 1`, `1 + x > x`, `x + 2 > x` and `{ y := x + 1; y > x }` fail.
- On a private patched copy of the tester, with `shrinkEdge` relaxing only
  from a vertex already reached, f7 is proved, f5 still rejected, every
  spelling above passes, and so do offset, nat, call-result and call-range.
  All 204 verdicts of the authors' `tests/verify.versetest` are unchanged.
  range-down, range-sum and mult still fail: they need sharpening and bounds.

**Other tests of the authors'**, outside the table. Their file states their
intent, which the public rewriter does not fully reach: of its 204 tests the
rewriter gets 176 as expected, and accepts 25 that the file expects to fail.
The authors' tests mark every function `<closed>` (not extensible), which
plays no part here.

- **T47**, `foo(n:any)<closed>:int := if (0 < n) then { n } else { n }`,
  expected to fail (grouped under "Unfold-If is UNSOUND; instead use
  Fork-If"). funl's `f(n: any)<succeeds> := if (0 < n) then { n } else { n }`
  is stuck: `<` only accepts integers, with `f[()]`.
- **Rec0a**, `f(n:int)<closed>:int := f[n]`, expected to pass: proved with
  `: int` in funl, inconclusive without.
- **Guard10, Guard11, Guard11b**, `f(x:int)<closed>:int := x; y := f[y]`,
  the same with body `3`, and the same with body `3` and no range. The file
  expects fail, fail, pass; for Guard11 its comment reads "y=f[y] is still
  stuck, because f is opaque". The rewriter gives fail, pass, pass: a range
  hides a body only inside a verify, and this call is at top level. funl
  reads ranges as the rewriter does: Guard11 and Guard11b run to 3 with no
  finding, and Guard10's run is stuck, also with no finding (`f` itself is
  proved, and no verification covers a top-level call).
- **HO13**, expected to fail ("should be rejected because f may apply gg to
  an negative number"); the rewriter accepts it. funl reports the function
  type violated: a function of `(:int)<succeeds> => :int` may fail (no
  example found).

  ```
  gg(x:nat)<closed> := 1;
  foo(f(g(:int)<closed>:int)<closed>:int)<closed>:int := { f(gg) }
  ```

## Departures from the authors

Verdicts are Essential Verse's except where a line says otherwise. Each
departure below is approved by the user, as listed in
[departures.md](departures.md).

### Approved

- **Verify is a splitting verifier run on the real Machine**, as a mode beside
  the program's own run, with the analysis kept apart; theirs runs with the
  program.
- **Skolemise (a), (b), (d) to (h).** See "Skolemise".
- **`held-ending`.** A world whose check ended with no result while a
  parameter's match never finishes has no verdict from running: it is
  inconclusive ("What is a call").
- **`<iterates>` on a function** is funl's own extension (the authors'
  parser accepts only `<fails>`, `<succeeds>` and `<decides>` there).
- **Findings are reported, not rejected.** A violation does not stop the
  run, where a broken `verify` stays stuck in the rewriter: funl lists
  findings and runs the program, Verse rejects it.
- **A skolem the facts equate with a tuple is that tuple.** Where a world's
  facts equate a skolem with a tuple, the skolem is that tuple, so `f :=
  ((p: any)<decides> => (p = (1, 2); p + (1,)))` appends and is proved, as is
  `p = (1, 2); p[0] + 1`. Verse keeps the skolem, and rejects the function.
- **`type` is always `<decides>`.** `type` rejects a function declared
  `<iterates>`, and a call to a type in the argument is taken as
  `<decides>` with no range ("A call to a type"), assuming it gives at most
  one result and is not stuck. Essential Verse has no `type`, and its
  `VSkolApply` gives a skolem's call exactly one fresh result; a type's call
  here may also give none.
- **Ask before splitting.** An entailed comparison does not split, so a
  discharged copy is a trace message, not a branch. Verdicts are the same.
- **Functions with no closure.** As theirs, verify checks every function
  term (no count written is `<succeeds>`), and only closures the program's
  run makes, so functions made inside a verification are not verified there
  (theirs adds a `verify` where a function term is matched; measured: a
  function made only inside an uncalled function's body, or only on a
  failing path, is not verified there either). funl lists the others as
  inconclusive; theirs says nothing.
- **Stuck is a verdict of its own**, not a rejection like any other.

Where running cannot be sure, the verdict is inconclusive, with the reason;
verify claims proved only for every argument. Approved as one principle:

- **Verdicts come from running only.** A function running cannot decide is
  inconclusive, with the reasons: no fallback to the analysis, and no
  summary for a recursive call, so rangeless recursion is inconclusive, where
  the rewriter does not end. Budgets end a verification as inconclusive,
  where theirs times out.
- **`early-call`.** A function the run calls before its captures are bound
  is inconclusive (proviso 2).
- **A call taken by declaration waits as a choice does**: it is taken only
  once the parameter's matches are done and no earlier work may still
  choose, and a stuck world where it waits is inconclusive
  (`declaration-waits`).
- **A cut run proves nothing**: every function is inconclusive when the
  run's step budget cuts it.
- **Calls taken by declaration** only for a closure the program's run made,
  only if the argument and captures hold no unknown, and only if the matches
  make no contract ("The hypotheses of a declaration"); theirs fires where
  the rewriter reaches it.
- **Skolemise, beyond (a)-(h)**: held to the same hypotheses, and waiting as a
  call taken by declaration does (c).
- **`binds-across-check`.** A world whose body waits to bind an unknown the
  parameter's type made is inconclusive. The rewriter's answer on such
  programs is not measured.
- **References** make a verification inconclusive. They have none.
- **A finding only summarised worlds show** ("Tuples of unknown length"),
  with no example, is inconclusive (`summarised`), as `{ s: string = "ab";
  … }` read at two unknown indices can be.
- **`for` over a tuple of unknown length** is checked once per item kind
  ("A for over a tuple of unknown length"); a kind on which its body gives
  several results, a filter keeping an item more than once, and an unknown
  index are not modelled:
  inconclusive. A world stuck with such a for waiting, on its rounds or as
  a choice does, is inconclusive (`for-waits`), and so is any world that
  ends while such a for, a call taken by declaration or a Skolemise step
  is unresolved ("Verify's own approximations are never evidence"). Rule
  D, which extends this to any step taken while one is reached and
  unresolved, awaits the user's confirmation
  ([departures.md](departures.md#inconclusive-where-verify-cannot-be-sure)).
- **An `<iterates>` callee is inlined**, not taken by its declaration, and a
  recursive one is inconclusive.
- **A call holding an unknown** in its argument or captures is inlined, or,
  where it cannot be, waits and is given up if the unknown comes.
- **A caller of a callee whose verdict is inconclusive, or whose results may
  hold unknowns, is inconclusive.**
- **A recursion through an ascription in a branch** (E1) has no declared
  range, so it is inconclusive, where the rewriter unfolds it and accepts it.
- **A skolem applied as a function that is not a type** (`VSkolApply`): the
  authors give its result a fresh skolem; funl splits on "is a tuple", then
  on "is a function". A function is inconclusive ("Verify does not model a
  call to an unknown function with no function type"); neither a function
  nor a tuple, the call is stuck, as a run applying an integer, a character
  or a reference is, so `f(t: any, x: any)<decides> := t[x]` may get stuck,
  with `f[0, 0]` ([departures.md](departures.md#a-call-to-a-skolem-that-is-neither-a-function-nor-a-tuple-is-stuck)).
- **Tuples of unknown length** ("Tuples of unknown length"): `x[i]` on a
  skolem tuple splits on its bounds, so `f(x: any)<succeeds> := { tuple[x];
  x[0] }` is violated with `f[()]`, where `VSkolApply` accepts it; `+` on
  skolem tuples appends, where the rewriter is stuck; `string` asks whether
  every item is a character (the rewriter has no `string`,
  [departures.md](departures.md#a-string-type)); a `for` over a skolem tuple
  is checked once per item kind, where the rewriter runs one optimistic round
  (`VSkolApply` on `x[i]`), so `for (c: x) { int[c] }` declared
  `<succeeds>` on `x: tuple` is violated with `((),)`.
- **The solver** sharpens a bound with a disequality (row range-down), and a
  computed integer keeps the bounds its operands give, for sums, differences
  and products (rows range-sum, mult), where theirs is a fresh unknown. On
  offsets (`x + 1 > x`) theirs rejects from an overflow; funl follows the
  slides (not a departure, "Three-way comparison").
- **A `<fails>` ascription fails** in a caller's verification, where
  `<fails>` intersected with `<succeeds>` is an error in the rewriter
  ("Skolemise").

The stuck-type rule ("What is a call": a run stuck in the parameter's type is
the function's, unless the type declares its effect and range) is also the
user's decision; it follows the authors.

Not departures: heap effects are parsed and not checked, a choice in the
parameter's matches is verified per alternative, and a check with the wrong
count is stuck, all as theirs.

## Open questions and known limits

- **References inside a verification** are not modelled ("Heap effects and
  references" gives a possible design).
- **A held world with no result.** Reading it needs the body run as a call
  runs it, beside the matches and not inside a check.
- **Function types.** A function type is established of an argument only as
  the verified function's own typed parameter, and even then the callee is
  inlined, since a wrapper keeps a type only for idempotent types (`t(k: any)
  := { k > 0; k - 10 }` as a range is not one). So recursion with a
  function-typed parameter is inconclusive. Verifying the wrapper on a skolem
  inside the caller's world, or comparing types, would establish it. No grid
  argument keeps a function type either, so such a function's findings have
  no example: generate functions of the type?
- **A declared "may fork".** A stuck world where a call taken by declaration
  waits is inconclusive, though the run is often stuck too. A declaration
  saying whether the body forks would let the step wait only where the body
  does.
- **`trustsOpenResult`** flags a world as soon as the result's skolem exists,
  also where the call then fails: an inconclusive reason more than needed,
  never a wrong verdict.
- **The result of a call to a type** may be anything, so every world that
  takes one is inconclusive (`open-argument-result`): a function whose
  worlds reach a call to a type in its argument can be violated or stuck,
  never proved (`{ fail; t[x] }` is proved, `{ t[x]; fail }` is not). Returning
  the result unexamined keeps the count, but the skolem would make the
  function's own results look known to its callers. Marking such results
  open (`check.open`) would let it be proved.
- **A capture the program never binds.** `exists c { f(x: int)<succeeds> := {
  c = 0; 1 }; 0 }` reads "may get stuck" with `f[0]`, and the example is
  stuck since it calls `f` inside `all{ … }`, where `c` is rigid; a call at
  top level binds `c` and returns. A body that binds a capture itself is
  outside proviso 2. Inconclusive instead?
- **Discharged copies in the debugger.** Should a comparison the world
  already decides show as a pruned branch in the tree, for teaching, although
  no state is copied for it?
- **Not modelled**, inconclusive: a `for` over a tuple of unknown length
  whose filter keeps an item more than once, or whose body gives several
  results on an item, an unknown
  index into one, appending a tuple that holds an unknown or
  a function to one, skolem references, two different skolems that are not
  integers.
- **`x = (x,)` on a skolem** splits "tuple of 1" again and again: each world
  where the skolem is not such a tuple fails, and the deepest is abandoned
  by the assumption budget. `f(x: any)<succeeds> := { x = (x,); 1 }` is
  violated ("may fail", with a deeply nested tuple as the example), and its
  report also lists the budget reason. The verdict is right: no ground value
  equals a tuple of itself.
- **Not attempted**: SMT, invariant inference. A declared range is the only
  invariant a recursive call is taken by.

## The analysis (`src/infer.ts`)

An abstract interpretation of the Core: values are known by their shape (int,
tuple, function), paths carry facts about integers in the same solver, and
paths are joined where they meet. It gives the debugger's Core view its
inferred signatures and, for each node, the shape of its values and how many
results it can give. It also computes count-effect diagnostics, with its own
soundness statement: no diagnostic means that, for every ground argument in
the domain, every run that finishes gives a count the effect allows (stuck
runs are not covered). `src/infer.soundness.test.ts` holds it to the Machine
on random programs. Verify does not use it: its diagnostics are shown nowhere
as verdicts, it supplies no summary for a recursive call, and checks no
effect. `src/verify.table.test.ts` asserts its diagnostics beside verify's
verdicts, as the "Analysis" column.

[repo]: https://github.com/augustss/verse-semantics
