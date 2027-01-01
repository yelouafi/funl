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

## Separate research model

The [checked core experiment](../experiments/checked-core/README.md)
defines its own language on the exploratory branch. It makes a demanded
broken check a persistent fault, composes searches in order on ground
answers, and restricts public contracts to shapes and count intervals.
Local variables receive one ground value per alternative. The model
leaves out suspension and the rewriter's general equations. In addition
to safety, it checks termination by tracking decreasing arguments and
productivity by tracking which answers reach the consumer before recursion.
Tuple matching inspects ground tuples of arbitrary finite length. The
tail decreases in length, while the head and fixed arguments have no
assumed size relation to the input. The checker distinguishes exact
decreases from lower bounds on a decrease and derives answer-count
intervals indexed by the input rank. The branch-sensitive check uses
size facts to discard impossible case arms and carries verified counts
from smaller inputs into recursive calls. Erasing verified assertions
preserves the reported interval. A finite certificate covers inputs through the checked rank.
A universal proof covers all ranks. A separate program enumerates
encoded splits with exactly one answer per prefix length. Running the
same concatenation definition in both directions remains open.
A [separate analysis](../experiments/checked-core/FILTER-COHERENCE.md)
counts numbers and tuples independently in a nonrecursive fragment. It
checks the same ordered evaluator and imposes no change on Verse execution.
The [shared call experiment](../experiments/checked-core/SHARED-CALLS.md)
assumes that repeated calls on the same input observe the same search.
Under a numeric input and optional result contract it tracks the entry
argument and one selected literal. It also uses ordered answers to
check progress for a repeated search.
The [numeric recursion experiment](../experiments/checked-core/RANKED-CALLS.md)
shares replies by numeric argument at a given input. For a closed
definition it uses results on strictly smaller numbers. A demanded call
outside this order can leave the count inconclusive. This is a limit on
static evidence and imposes no cutoff on execution.
The [safety judgment](../experiments/checked-core/SAFETY.md) combines
contract and shared-call evidence with a finite partition of numeric
inputs up to the first demanded call. A separate count query can use
binary counts directly when the operators need no answer values.
The [provisional Coq typing rules](../experiments/checked-core/DISCIPLINE.md)
check a fixed partition of ground inputs and locals. A number is zero or
positive and a tuple is empty or nonempty. This lets the checker keep
case decisions consistent across uses of a value. Essential Verse can
record assumptions about symbolic values and solve equations between
them. This experiment uses finite tables to give the rules an exact
decision procedure. Calls share no inferred equality across uses.
A search proved to give zero answers requires no evidence for a
continuation that consumes those answers. A cutoff still differs from
exhaustion when choosing the next alternative.
The [finite interface](../experiments/checked-core/INTERFACE.md) preserves
these rules exactly, including their inability to distinguish the order
of alternatives.
The [ordered first-answer experiment](../experiments/checked-core/ORDERED-ANSWERS.md)
checks what a consumer can observe up to the first answer. Following
demand in the ordered Coq evaluator, it accepts code where `One` stops
before a later fault. A cutoff still differs from normal failure.
The experiment adds no scheduling rule.
The [reference typing judgment](../experiments/checked-core/ANSWER-SETS.md)
for the separate model is `SetTyped`, defined by the rules and the
functions in `setReading`. It retains any union of the four classes
across `One` and `AssertOne`. The rules distinguish a full
search from a request for its first answer. The choice to exempt faults
beyond the demand of `One` remains provisional. At a valid call contract
interface equality captures exactly the public typing distinctions
visible to source contexts, including agreement of checker verdicts.
An invalid contract makes every verdict negative.

The model analyzes repeated expressions independently, even without
recursion. [Sharing one answer](../experiments/checked-core/SHARING.md)
preserves approvals across alternatives under the `shareable` condition.
For two consecutive bindings we prove preservation when wrapping the
producer in `One` preserves both execution and its static interface.
The weaker condition alone can lose a count guarantee. These are laws
of the existing model. It performs no automatic sharing. Whether to
track equations between results in this ground model remains open.

### Relational experiment

The project owner accepted the nine recommendations in section 5,
“My recommendations on the owner's decisions”, of the assessment of
[Review 22](../experiments/checked-core/REVIEW-22.md). This approval
is limited to the decisions below for the exploratory branch. The
demo, its verifier and the ground Coq model are unchanged.

1. **Mode declarations.** Essential Verse verifies effects on ground
   arguments. The experiment allows separate contracts for each
   supported mix of inputs and fresh outputs.
2. **Unbound reads.** A Verse operation can wait for a missing value.
   Funl [reports findings and still runs](#findings-are-reported-not-rejected).
   The checked fragment rejects reads of unbound variables.
3. **Order of checking.** Start with left-to-right static checking and
   defer scheduling. Verse can use equations out of order. This choice
   excludes some programs that resume in Funl, such as
   `exists x { y := x + 1; x = 2; y }`.
4. **Termination.** Require every accepted goal in this finite fragment
   to finish. Funl's [intended count guarantee](verify.md#what-proved-claims)
   applies when execution ends.
5. **Execution.** Give each alternative its own copy of the incoming
   bindings. Each solution supplies its bindings to the next goal.
6. **Relationship to the Machine.** Give the experiment independent
   semantics and compare runs with the Machine through differential
   tests. The [survey's Lemma W](verify-survey.md#3-three-designs-for-funl-proposals)
   about wait-free runs on ground arguments remains a conjecture.
7. **Declared definitions.** Callers rely solely on the declaration,
   even when the source is available.
8. **Transparent definitions.** Allow richer summaries that callers
   can combine with the summaries of other goals.
9. **`One` and `All`.** Defer both collectors in the relational fragment.

#### Decisions after Review 23

The owner agreed to explicit modes and the additional restrictions for
this [finite numeric experiment](../experiments/checked-core/RELATIONAL-TARGETS.md)
following [Review 23](../experiments/checked-core/REVIEW-23.md). These
choices apply to the experiment on `explore/checked-core`. They do not
prescribe which restrictions a larger language should keep.

- Every named relation lists the modes it supports, including a
  transparent relation. Each promises a count interval and fully bound
  numeric answers for all inputs in that direction. All modes are
  checked together against one body. A call selects a listed mode on
  each incoming path. A definitely reached missing direction is unsupported.
- No linking two fresh variables and no repeated fresh variable among
  a call's output positions. The Machine can link variables and run
  `edge[x,x]`. Here one side of an equation must be known when reached.
  Callers can generate separately and then test equality.
- A successful return must bind every promised output. The Machine
  can return an open variable and let the caller bind it later.
- Comparisons, even on known inputs, and arithmetic feeding a goal
  are outside this first fragment. The Machine can evaluate both.
- Reject a reached fault even if a subsequent failure would discard
  the branch. The Machine can finish `(() + 1; fail)` with no answers.
  An earlier failure leaves the next goal unreachable.

The [report rule](../experiments/checked-core/RELATIONAL-TARGETS.md#4-where-the-first-checker-stops)
distinguishes a violation, an unsupported construct or direction, and
insufficient evidence for safety or a count. Ordinary failure has count zero.

#### Decisions after Review 24

The owner accepted the [Review 24](../experiments/checked-core/REVIEW-24.md)
follow-up on the exploratory branch. The earlier experiment consulted
the mode table during execution. Essential Verse and Funl treat a
declaration as static. The Coq evaluator now runs bodies alone. A
separate monitor checks entry directions and complete returns. Erasing
that instrumentation preserves every accepted trace.

A possible fault behind a hidden call can be an artifact of losing
information. Report **unproved** when the checker cannot establish
whether execution reaches it. Reserve **reject** for a demonstrated
violation. A failed lookup of a required mode is **unsupported** when
the checker establishes that it occurs. If a hidden call may prevent
the lookup, the result can be **unproved**.

The first [tuple-pattern experiment](../experiments/checked-core/TUPLE-PATTERNS.md)
extends the static guarantees to unknown tuple lengths. It checks
nonrecursive relations between flat tuples of naturals. Each clause
consumes fixed prefixes, then either matches the end or preserves a
shared suffix. This is a new restricted model. The Machine comparisons
encode those lists as nested pairs. The demo and its scheduler are
unchanged.

#### Follow-up to Review 25

The owner approved the [Review 25](../experiments/checked-core/REVIEW-25.md)
follow-up on the exploratory branch. A possible cause such as a missing
mode now accompanies an uncertain path. It carries no claim that a real
execution reaches that operation. The complete-output rule still applies.

[Tuple patterns](../experiments/checked-core/TUPLE-PATTERNS.md) check
matching clauses on one shared input, using the same visibility rules
as numeric calls. [Recursive tuples](../experiments/checked-core/RECURSIVE-TUPLES.md)
add a three-place relation over finite lists of naturals. Its two
clauses use earlier tuple relations for the base and each head pair.
The model verifies termination and affine count promises for unknown
lengths by structural induction. For append it proves one concatenation
or exactly one split per cut, in order. This extends the static
experiment to properties left open by the Verse reference. It does
not change the Funl evaluator or model general suspension, unification
or scheduling.

#### Follow-up to Review 26

The owner approved the [Review 26](../experiments/checked-core/REVIEW-26.md)
follow-up on the exploratory branch. A recursive mode can promise
termination, fault freedom and fully bound answers without giving an
upper count. An absent mode still forbids the call. Tuple patterns
are visible to this analysis. Numeric definitions with declared
interfaces remain private. The checker uses the actual input shapes
of each call and keeps the base and step on the same suffix when
splitting. It can reject a recursive count with a concrete witness.
Failure of the induction proof alone gives **unproved**.

These [static guarantees](../experiments/checked-core/RECURSIVE-TUPLES.md)
extend the experiment for arbitrary finite lengths. The runtime, the
order of answers and the complete-output rule are unchanged.

#### Follow-up to Review 27

The owner approved the [Review 27](../experiments/checked-core/REVIEW-27.md)
follow-up for the exploratory Coq model. The author may supply a
stronger [private induction hypothesis](../experiments/checked-core/RECURSIVE-TUPLES.md#private-induction-hypotheses)
per recursive mode. The verifier checks it and proves that its count
interval lies inside the published one at every size. Callers receive
the public bounds. This extends the static experiment for arbitrary
finite tuples. Evaluation and the Funl demo are unchanged.

Certification runs without counterexample search. Diagnostics can try
an ordered list of concrete requests against the public promise. The
default list is independent of the program. The examples make the
always-successful unit helper transparent. Declared bodies retain the
privacy agreed above.

#### Composing recursive tuple calls

The owner chose [rotate](../experiments/checked-core/TUPLE-COMPOSITION.md)
as the first composition example on the exploratory branch. This extends
the static guarantees for tuples of unknown length beyond the Verse
reference. Each recursive mode can publish a checked equation equating
the length of the whole to the sum of the two parts. Each answer passes
its own fully bound values to the next call. The caller sees public
counts and any certified length equation. This adds no new evaluation
rule to Funl or Verse.

#### First-order structural recursion and Review 28

The owner approved [first-order structural recursion with explicit
modes](../experiments/checked-core/FIRST-ORDER.md) on the exploratory
branch. This extends the experiment's static guarantees for tuples
of unknown length beyond the Verse reference. Each mode can designate
a tuple input as its measure. Each self call must use a declared mode
with a strictly shorter measure. Earlier definitions are callable by
their public modes. Other arguments can change, including a growing
accumulator. All successful returns are fully bound.

One scoped cons equation matches a known whole on entry and checks or
constructs it on exit. This gives append one body for both directions.
The first-order examples use natural addition and zero tests on known
numbers, including arithmetic on a recursive result. The earlier
numeric fragment retains its restrictions. There is no general
suspension, equation scheduling or mutual recursion in this model.

Following [Review 28](../experiments/checked-core/REVIEW-28.md), the
specialized tuple verifier can check private counts at initial lengths
before starting ordinary induction. Public promises are unchanged.
Certification determines acceptance. Search can supply diagnostic
evidence. Structural checks cover relation references and argument
layouts even on unreachable paths. Availability of modes remains
path dependent. These choices concern the Coq experiment. The Funl
parser, verifier and runtime are unchanged.

#### Rules whose equations wait and Review 29

The owner decided the five questions of
[Review 29](../experiments/checked-core/REVIEW-29.md) for the
exploratory branch. [A separate Coq layer](../experiments/checked-core/RULES.md)
implements them:

- An equation waits until its values are known. Calls and choices keep
  their written order. This brings the model closer to Verse, where the
  order of equations doesn't matter.
- A direction declares `succeeds`, `decides` or `iterates`, and the
  checker verifies the count. A direction can also promise that a result
  is shorter than the measure, which is what permutations need.
- A known value where a direction has an output is a test. The owner
  approved it as shorthand for a call followed by a comparison. The
  result of a function is compared after its body. A known argument of a
  relation is known from the start, as on the Machine. That this gives
  the same answers as comparing afterwards is tested, not proved.
- What is known about one side of an equation holds for the other.
- The measure is still one argument.

The model differs from Verse, which unifies values that are known in
part and lets work wait for later calls. Here an equation waits until
one side is known, a tuple is built once both its parts are known, and a call whose arguments fit
no direction is refused, as is one with the same unknown twice.
Values are naturals and flat tuples of them, an equation between the two
kinds is refused, and a relation without a promised result cannot be
read for its value. A relation must also end on every input. Verse
verifies a function by running it. These rules are checked statically.
The Funl parser, verifier and runtime are unchanged.

#### Whole programs, checked by promises

[The worlds layer](../experiments/checked-core/WORLDS.md) checks funl
source with nothing added by the author. The owner gave the experiment a
free hand. These choices were made under it, on the exploratory branch,
and have not been approved one by one:

- A declared range hides nothing. With `inc(x: int): int := x + 1` the
  checker also knows `inc(x) > x`. In Verse a range is opaque, so
  `f(x: int)<succeeds> := inc(x) > x` is rejected there and accepted here.
- Nor does a declared effect always, unless the function is recursive. With
  `half(n: int)<decides>: int := { n > 0; n }`, Verse rejects
  `g(n: int where n > 0): int := half[n]`, as `half` is declared to be able to
  fail. The checker runs `half` and accepts `g`, which never fails.
- A function has to end on every argument it accepts. Verse has no such
  requirement.
- A function that is used as a type also has to end for every value, and to
  have at most one answer. Verse takes any function.
- A function that is a parameter, as in `g(f: type{(:int) => :int})`, is taken
  to say the same each time that it is called with the same arguments. A
  function that counts its calls in a reference doesn't. References aren't
  covered, so a program that passes such a function isn't proved, but `g` is.
- Recursive calls are taken by promises that the checker guesses and
  then proves. Verse verifies a function by running it. Where a type runs
  an ordinary function, as `fewer(xs)` may run `left(xs)`, the bodies of earlier
  functions that are called are run too, also of recursive ones.
- A call with unknown arguments, such as `(1, 2) = app[a, b]`, is taken to end
  if the function ends by the shape of its tuples alone, with later equations
  applied first. This leans on the Machine's
  [check ahead](feature-map.md). Verse may run forever on it.
- "Every call" means every call with integers and tuples. Verse's `any` also
  accepts functions.
- What the layer can't translate is reported as not covered. That includes
  programs with a clear meaning in Verse, such as some where an index gets
  its value after `xs[i]`.

The Funl parser, verifier and runtime are unchanged.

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

Verify does not account for every fork this check skips, which gives
[known false proofs](verify-forks.md).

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
function as it rejects a broken effect (and only with a run that shows it:
"Stuck only with an example" below). Functions the run never makes are not
verified, as in the authors' design, and funl lists them as inconclusive
("not verified on its own"), where the authors say nothing of them.

#### Inconclusive where verify cannot be sure

Verify claims proved only when it holds for every argument. Where running
cannot follow the program exactly, the verdict is inconclusive, with the
reason, where the rewriter unfolds a recursion without end, times out, or
assumes a result. This covers: recursion with no declared range, and one
through an ascription in a branch; a budget that ends a verification, and a
program run cut by its step budget; a call to an unknown function that is
neither typed nor a type (`f(t: any, x: any)<decides> := t[x]`, where the
authors' `VSkolApply` gives one fresh result); references; a function called
before its captures are bound (`early-call`, now mostly said by
`open-capture`, below); a function the run made a closure of whose
verification never started, because a call failed its branch first or
searches nested too deep (`never-verified`; the rewriter verifies every
function term); a body that binds an unknown
the parameter's type made (`binds-across-check`); a call taken by
declaration that waits behind earlier choices (`declaration-waits`), or
falls outside its hypotheses; an `<iterates>` callee, a call holding an
unknown, and a caller of an inconclusive callee. Each is described in
[verify.md](verify.md#approved). The clean-world entries below add more.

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
`g(n: int)<fails> := (n > -5; :int = (n < -5; n)); f(x: int)<fails> := { g[x]; x }`
proves `f`. (With `:int = n`, `g` breaks its effect on `n = 0`, and `f` is
inconclusive: "Proved only through proved callees" below.) The rewriter stops with an error there (`<fails>` intersected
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

#### A held check is not read

Where a verified function's check ends with no result while a parameter's
match never finishes, the check is verify's, not a run's, and changes how
such a run ends. funl reads no verdict from such a world: it is
inconclusive (`held-ending`, [verify.md](verify.md#what-is-a-call)). For
example, with `nat(n: any)<decides> := { n >= 0; n }`, the function
`g(x: nat)<succeeds> := { int[x]; 1 }` is inconclusive. What the rewriter
gives on such a program is not measured.

#### Clean worlds

Approved together (2026-11-24), from Design B of
[verify-survey.md](verify-survey.md): only a _clean_ world counts towards
"proved" ([verify.md](verify.md#clean-worlds)). The five entries below are
its parts. "Open results" and "Proved only through proved callees", which
come from Design B's definition of a clean world, were approved on
2026-11-28. Each makes a verdict inconclusive, or a finding need a run, where
the rewriter proves or rejects; none makes a proof less safe (a finding
shown by a world that relied on a broken callee is still reported, relative
to it, as before).

#### A wait makes a world unclean

A world in which any task, in any search nested in it, took a `blocked`
transition is not clean, even if the task later resumed. Such a world
proves nothing, and a function with one is inconclusive (`waited`). This
covers a world discharged after a wait: a range "stuck for good" on a
skolem does not show that no argument gets there. Only a discharge with no
wait is taken to stand for no argument. For example
`p(n: int) := (n > 0; n); f(x: int)<succeeds> := { q: p := x; p := 7; 1 }`
waits for the body's own `p` and is inconclusive (`all{f[0]}` is stuck), and
`t(r: any) := { r + (); r }; f(x: int)<fails> := { z: t := (0,); 1 }` is
discharged after `r + ()` waits on a skolem, and is inconclusive (`f[0]`
gives `(1,)`). The rewriter accepts a function whose verification waits and
then goes on, as it accepts `f(x: int)<decides> := { check<succeeds>{ fail };
fail }`, which funl now leaves inconclusive. Why: in a world where nothing
waited the scheduler has no choice of order to make, so we take the world to
be the sequential evaluation on every argument it stands for (a conjecture,
argued in the survey and tested by the oracles, not proved); a world that
waited may hang on an order a run does not take (survey, section 0).

This is not enough: at a fork the Machine skips, a world where nothing waited
can miss what a call does ([counterexamples](verify-forks.md)).

#### Open captures

A closure whose captures, directly or through a captured function, reach an
unknown when its verification starts is not clean: it is inconclusive
(`open-capture`). This covers a forward reference
(`f(x: int)<succeeds> := x + c; c := 1`) and the first of two mutually
recursive functions, whose partner is not yet bound when it is made; the
others in the cycle rest on it, so no function of a mutual recursion is
proved. A function that calls itself is bound by then. It replaces the
earlier rule that only a closure the run calls while a capture is unknown is
unproved (`early-call`, which stays as a backstop for a call made before the
verification starts). The rewriter
verifies the function where its term is; whether its verdict there differs
on such programs is not measured.

#### Open results

A world whose counted results hold an unknown is not clean: `f(x:
int)<succeeds> := exists y { y }` is inconclusive (`open-results`), where it
was proved, and a caller that takes it by declaration is inconclusive as
before (`open-callee-results`). The fourth condition of a clean world, a call
taken by declaration only on a known argument and a callee with known
captures, is the step hypothesis already (`src/declaration.ts`): nothing new
is recorded for it.

#### Proved only through proved callees

A function is proved only if every callee whose declaration its worlds took
is proved by the same claim. Before, a caller of a violated or stuck callee
stayed proved "relative to" it. Now a world that took such a declaration is
no evidence of a proof (the function is inconclusive, `unverified-callee`),
though what it finds against the effect still stands relative to the callee,
as in the rewriter. Such a finding may be one no run shows:
`g(n: int)<succeeds>: int := fail; f(x: int)<fails> := { g[x]; 1 }` reports
`f` "may succeed (no example found)", though every run of `f` fails, since
`g` never returns. Whether such findings should need an example, as findings
of worlds that are not clean do, is open.
Two exceptions, as before: the function's own recursive calls, taken by
induction, and a parameter's function type, which the argument is assumed
to keep. In the rewriter each function's verify stands on its own: with
`g := ((x: int) => (:int = (x > 0))); f(y: int)<succeeds> := g(y)`, it
accepts `f` and rejects `g`; funl leaves `f` inconclusive (VD6 and P16 in
`src/machine.verse.test.ts`). Why: `f[0]` fails there, and the claim of
"proved" ([verify.md](verify.md#what-proved-claims)) is about runs.

#### Stuck only with an example

A stuck finding is reported only with a replayed concrete example: a call
the ordinary machine was run on and seen stuck where the world is. Without
one the function is inconclusive (`unconfirmed`). Every stuck world waited,
so this is the rule for findings of worlds that are not clean: a violation
shown only by such worlds also needs a run to show it, and otherwise is
`unconfirmed` too. A violation a clean world shows stays a finding, "(no
example found)" when no run shows it. For example
`f(x: tuple)<succeeds> := one{ (x + (1,); 1) | 2 }` was reported stuck, and
`f[()]` gives `1`: it is now inconclusive. The rewriter rejects a function on
a stuck copy, with no run.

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
character, as `char` asks. A skolem tuple of no assumed length could have
any number of items, which the world cannot say are all characters, so
`string` of one gives up the world (unmodelled). A function is then
inconclusive, unless a match first fixes the tuple's length, if it has a
parameter `x: string`, calls a function declared `: string`, or ascribes
`: string` in its body, even `s: string = "ab"`: the ascribed value is
skolemised (verify.md, "Skolemise"), so the check meets a skolem tuple.

`string` is a reserved built-in name, as `int` and `char` are. The
rewriter has no `string`, so a program that binds the name, `string := 1`,
is valid there and a parse error in funl.

#### Grid and boundary arguments include characters and strings

Verify's search for examples, and the test grid, run each function on
`'a'` and `"ab"` beside the integers and tuples, and on each character the
program writes. This is tooling, not semantics: it changes which arguments
are tried.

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
