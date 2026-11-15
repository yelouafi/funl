# The first machine

This is an experimental abstract machine for a selected Verse-calculus subset.
The reference is `verse/verse-icfp23.pdf`, especially sections 2, 3, and 4.1.1.
Machine transitions are implementation steps, not a one-to-one transcription of
the paper's rewrite rules. The tests record the supported semantic examples; this
implementation is not a proof of equivalence to the full calculus.

## Core syntax

```text
atom ::= integer | variable | (atom, ...) | variable => expression

expression ::= atom
             | exists variable { expression }
             | atom = expression
             | expression ; expression
             | expression | expression
             | all { expression } | one { expression }
             | fail
             | arithmetic(operator, atom, atom)
             | compare(operator, atom, atom)
             | apply(atom, atom)
             | atom |><effect> atom
```

The TypeScript constructors in `src/ast.ts` build this representation. `letIn`
expands into an existential and an equation. Compound arguments must be named
explicitly; the parser lowers surface declarations into this core. Scope is validated
before execution, including inside lambda bodies.

Integers use `bigint`. The number overload of the literal constructor rejects
unsafe integers instead of silently rounding. Arithmetic supports `+`, `-`, and
`*`; comparisons support `<`, `<=`, `>`, and `>=`. Comparisons return their left
operand on success and fail otherwise. These operators require integer operands,
except that `+` also appends two tuples, as Essential Verse's `Add` on two
arrays: they suspend on unknowns and do not solve arithmetic backwards. Known
unsupported operand types are stuck with a diagnostic.

An operator also waits for the steps that name its operands (`waits` on the
node, `operand` on each step's equation): the work a step starts carries its
temporary (`Task.operands`, inherited by all it becomes), and the operator is
blocked while any other work of the branch carries one it waits for. In
Essential Verse the operands' statements stay in the primitive's argument,
which must be a value before the primitive reduces, so `8 - (3 * y; 3)` waits
for `3 * y`.

## State and ownership

Each branch owns a variable store, an ordered task list, a result variable, and a
status. A flat ordered list of leaf branches represents the current search tree;
fork events preserve the parent relationship in branch IDs. Each branch also
records the forks on its path (step, alternative position and count, a label
for the alternative, and source ranges), so the debugger can rebuild the tree
without retaining interior branches.

Source names map to numeric variable IDs through lexical environments. IDs are
local to a branch's store. Each function application allocates a fresh parameter
and each existential allocates a fresh variable. Closures capture environments,
not a particular store, so a captured ID resolves in the currently executing
branch. Syntax, environments, cells, and runtime values are treated as immutable.

Choice replaces a branch with ordered children. Each child receives its own copy
of the store map and task records, including earlier suspended work and all later
work. Immutable values and syntax can be shared. No child can modify a sibling's
bindings or suspension state.

## Tasks and transitions

Evaluation expands syntax into smaller tasks. Result destinations are values or
logical variables; delivering a result means unifying it with the destination.
There is no assignment that can overwrite an already constrained result.

Sequencing schedules both expressions and retains the second result. The first
expression still has to succeed even when its value is unused. An equation
evaluates its right side against its left side, and connects the agreed value to
the surrounding result destination. (The parser writes an equation whose
side is a tuple, a `:t`, a `for` or another equation as Essential Verse's
MUnif, both sides matched against one input: see docs/parser.md.) A known output never cancels pending work.

Unification links distinct unknowns, binds unknowns to values, decomposes tuples,
and rejects incompatible data. Essential Verse has no occurs check: its
rewriter promotes `x = v` only when `x` does not occur in `v`, so `x = (x,)` is
an equation no rule reduces. funl's unification, which follows tuple edges and
aliases but not closure environments, holds such an equation blocked on `x`
(stuck, not failed); if `x` gets a value elsewhere, the equation compares it
and fails, since no finite tuple contains itself. Equal values unify, as
Essential Verse's EqVal: `x = x` holds at once, whatever `x` will hold, and a
function equals itself, reached through two names or as the copy a search
hands back (the same function term capturing the same cells). Two different
functions are not compared: that equation waits, as unsupported, and so do
two closures made by two calls (the rewriter freshens their names, and is
stuck too). (Verse's EqVal also equates two function terms written alike,
which funl does not: an approved departure, listed in docs/feature-map.md.)

A `check<fx>` whose results have the wrong count is stuck, as in Essential
Verse, whose rewriter has no rule for it: the check waits for good (blocker
reason `broken`, whose message names the check and its count), and the rest
of its branch still runs, so a failure there fails the branch. A stuck
branch's diagnostic names the broken check found under it. Only a
verification's own check ends a world with an error on its count (verify's
reading of the world, not a run's), and the machine's nesting limit ends a
branch with an error: a resource limit, funl's own.

Primitive operations wait for their operands. A known closure can be called with
an unknown argument. The assertion `v |><fx> t` (Essential Verse's OfType,
which the parser writes for `:t` in a function's range) runs as the call
`t[v]`, its effect ignored, as the authors' rewriter reduces it outside a
verification (`reduceOfType`); the trace says `Assertion 'u5 |> int runs as
the call int['u5].`. Applying a tuple to an unknown index exposes an ordered
choice over its finite index range; each alternative constrains the index and
returns the corresponding element. Known integer indices are checked directly.

## Scheduling and result order

The scheduler scans work in structural order. A blocked task stays in its original
position while later tasks can run. After progress, the branch revision changes
and suspended operations are reconsidered. This simple scan avoids a dependency
subscription mechanism in the first implementation. A suspension is reported
once per task, and successful execution after suspension is marked `resumed`.

Choice splitting follows Essential Verse's rewriter (`choiceFree` in
`reduction/Red.hs`): the leftmost redex is always taken first, so a choice fires
only once everything before it is stuck and choice-free. Runnable work runs
before a later choice; of work that waits (`mayChoose` in `src/evaluator.ts`),
these are choice-free and let a later choice split:

- a call or an index whose function or tuple is unknown, whatever it turns out
  to be: once known, the call is a redex before the choice;
- a started `for` and its continuation, whose bodies are work of their own, and
  a `for` waiting for its bodies' tuple;
- an `all` or a `check` waiting for its search.

A waiting `if` or `one` is not (the rewriter's `iter(IF)`), nor a choice waiting
for its turn, so a later choice waits for them. For example:

```text
exists f, a, b {
  a = f[0];
  b = (10 | 20);
  f = ((ignored: any) => (1 | 2));
  (a, b)
}
```

produces `(1, 10) | (2, 10) | (1, 20) | (2, 20)`: `f[0]` waits for `f`, `b`'s
choice splits, and each branch then binds `f` and calls it. As in Verse, a
waiting `if` or `one` can leave a program stuck where a later choice would have
supplied what it waits for: `all { exists x { y := one { x > 0; 5 }; x = (1 |
2); (x, y) } }` is stuck, in the rewriter too.

The scheduler is leftmost and is not a general normalizing or fair evaluation
strategy: endlessly runnable work may starve later work, including failure.
Untyped self-application can diverge even without a dedicated recursion
construct. Step budgets expose this as `limited`; they do not claim that a
program fails or cannot make progress under another strategy.

Reference operations follow program order within a branch, and across
alternatives they take turns, as VC threads its store (Appendix F). Every
search runs its alternatives in order (`all` and `check` head-first, `one`,
`if` and `for` their first open one), so a branch steps only once every branch
before it in its search has succeeded or failed, and its reference operations
never wait for an earlier alternative. Verify's worlds are not alternatives and
hand on no heap.

Within a branch, work that may use references (a call of a function, a search,
a `for`'s next round) holds later reference operations back. A program that
mentions no reference at all (no `var`, `set`, read of a var, `alloc`, `read`
or `write`, function bodies included) has no heap to order, so none of these
waits exist there (the purity gate, `mentionsReferences`): pure programs run as
Essential Verse orders them.

When it first steps, a branch takes the heap of the nearest earlier branch that
succeeded in its own turn, if that happened after the branch's heap was set;
otherwise the heap it was forked with is current. A branch that succeeded
without its turn never touched the heap, so it is skipped. The heap is copied
once, when needed (`handOverHeap`): bound variables are replaced by their
values, cells the two branches still share stay shared, and any other cell the
heap needs, an unknown or a closure capture, is copied with its binding. A
failed branch hands on nothing. `all` commits the heap of its last success that
had its turn.

A search started before a fork is copied into each alternative. When the
branch takes a new heap, each pending
search is rebased onto it: the new heap with the search's own writes on top,
since they belong to this branch's copy of the search. Reference numbers come
from one counter per machine, so a reference is fresh in every branch and a
rebased heap never reuses a number.

A `for` takes its condition's successes one at a time, as VC's `split`
desugaring does. Like `one`, its search schedules only the first alternative it
has not taken. Once that alternative succeeds, the `for` commits its heap and
copies its declared variables into the enclosing branch, then replaces its task
with the body's work and a `for-next` task. The `for-next` task keeps the
`for`'s task id, and with it the search. In program order it is a reference
operation whenever the `for`'s code may use references, so in a program that
mentions references it waits for the body.

The body's work belongs to its round (`Task.rounds`, inherited by all it
becomes). Once the condition has no success left, a `for-result` task gives the
tuple of the bodies' values, and, as Essential Verse's `IFor` conses each body
onto it, it waits while work of one of its rounds is unfinished: the tuple
exists only when every body is a value (an unknown counts as one). A body's
failure still fails the branch at once.

A `for` matched against a value (Essential Verse's MFor, `x ⇝ for(t0){t1}`,
which the parser makes of a `for` in a parameter) has an input: each round binds
a new unknown, the round's item, which its body matches against t1, and once
the condition is done the value must be the tuple of the items (`'1 ⇝ for (c)
'u1 => { … }` in the core view). That equation does not wait for the bodies, and
a value of the wrong length fails only then. When it runs, the remaining alternatives are rebased onto the branch's
heap and count as already having it, so their turn does not hand them the heap
of the success before the body. The search is decided only when no alternative
remains. A fork in between, such as a body with two results, clones the search,
and each fork continues the condition on its own heap.

One limitation: an unknown stored in the heap by one alternative reaches the
next as a fresh copy. If an earlier answer of `all` also holds it, binding one
later does not bind the other, just as different answers of `all` have
independent cells.

## Example: a suspended equation survives branching

```text
exists x, y, total {
  total = x + y;
  total = 12;
  (x, y) = ((1, 10) | (2, 10) | (2, 20));
  (x, y, total)
}
```

1. Addition suspends on `x` and `y`.
2. The later equation binds `total` to 12.
3. Choice creates separate stores that retain the suspended addition.
4. Tuple unification determines each branch's inputs.
5. Addition resumes and checks its result against 12.
6. The first and third branches fail; the second returns `(2, 10, 12)`.

## Results and inspection

- A successful branch has no remaining work. Its output may contain explicit
  residual unknowns; a bare unknown is a value, not a suspended arithmetic task.
- A failed branch has a contradiction, a failed comparison, explicit `fail`, or
  no tuple index alternatives. It contributes no answer.
- A stuck branch has required work but nothing runnable. Its snapshot includes
  the blocked tasks and their reasons.
- `run(maxSteps)` returns `limited` when runnable branches remain after its
  additional-step budget. Calling `run` again continues the same machine.

Answers expose only the completed ordered prefix. If an earlier branch is stuck,
later completed branches remain visible in snapshots but are not published as if
the gap had failed. Data answers are resolved out of the store. Closure answers
are inspectable runtime values, not standalone callable JavaScript functions.

Snapshots contain printable bindings and work descriptions used by the browser
debugger. Trace events contain branch IDs, operation kinds, suspension,
resumption, splitting, terminal outcomes, and the cells a successful step bound.
Rigid proxies synchronized from an enclosing computation are not reported as
bound by the inner step. Neither uses a DOM or Node API.

## Local search and outer variables

`all { e }` evaluates `e` in a separate search and returns one tuple of its
successful results, in order and including duplicates. No successful results
means `()`. The search is head-first, as Essential Verse's `iter(ALL)`: it runs
only its first alternative that has not succeeded or failed, so while that one
is stuck no later alternative runs, and a divergent later alternative behind it
leaves the search stuck rather than out of steps. `check` runs the same way, and
so does the machine's own search over the program: an answer after a stuck or
broken alternative is never computed. A running inner branch remains subject to
the outer step budget; limits never stand in for failure. Nested `all` collects
tuples without flattening.

Collection follows the Verse paper, section 2.6. Outer variables are rigid inside
`all` (sections 2.5 and 6.2): they can be read, but cannot be bound by its equations.
An inner equation with an unknown rigid operand suspends. A flexible local may
alias an outer unknown in either equation orientation; subsequent unification
follows the alias and still respects rigidity. The same rule applies to unknowns
inside imported tuples and function environments. Every nested search treats
variables from its immediate enclosing computation as rigid, even if they were
flexible in that enclosing search.

For example:

```text
exists x, answers {
  answers = all { x = 1; 99 };
  x = 2;
  (x, answers)
}
```

The search waits without binding x. The outer branch binds x to 2, then the
original inner task resumes and fails. The result is `(2, ())`, not failure of
the outer branch. An outer choice instead copies the waiting search, so each
copy observes only its own enclosing branch's bindings.

At entry, the child store imports the body's free-variable environment as rigid
proxy cells. A map records each proxy's immediate-parent ID; newly discovered
cells inside supplied tuples or closures receive fresh local IDs. Before retrying
the search, synchronization copies newly available bindings inward. Actual new
information advances the child revision and reopens stuck branches. Pending task
IDs, completed alternatives, and trace history remain intact; no search is
restarted. Local progress or irrelevant outer progress cannot itself manufacture
new bindings. An inactive completed search retains its final inspection state.

The evaluator requests collection; the machine owns a child search state attached to
the task. Starting the search, advancing a single child transition, and delivering
the final tuple are observable outer transitions. There is no unbounded inner
`run()` call. A `search` event wraps the child event, propagates its source and
internal flag, and retains the enclosing branch/task identity. Inner forks and
failures do not change the enclosing branch's status. Inner choices are not an
outer choice-order barrier, and a waiting `all` is choice-free.

Completed child states remain in branch-owned `searches` for inspection. An
outer fork clones these states and their stores. Collecting an answer copies
its reachable local cells into the caller with fresh IDs: aliases and closure
captures within one answer stay shared, while different answers have independent
local cells. References to outer variables map back to their original caller
cells, so returned values preserve sharing with the enclosing computation.
Returned functions can therefore still be called, and returned unknowns can be
constrained later without referring to a discarded child store. Copying registers
cells before their bindings so self-capturing closures terminate correctly.

The scheduler remains leftmost: a divergent inner search can starve later outer
work, as ordinary divergent application already can. This slice does not claim a
normalizing strategy or full equivalence to VC.

## Ordered commitment with `one`

`one { e }` shares the isolated stores, rigid captures, result copying, and
bounded stepping of `all`, but returns the first successful value directly.
All preceding alternatives must have failed. If every alternative fails, `one`
fails the enclosing branch. This follows the paper's sections 2.5–2.6.

A `one` search schedules only its first unresolved alternative. If that branch
is stuck, the search suspends and enclosing work can supply outer input. It does
not run a later alternative while waiting, so even a divergent fallback cannot
prevent the enclosing binding from arriving. This is a sequential strategy, not
a claim to implement the paper's unrestricted rewrite system. A divergent first
alternative still consumes the budget; neither suspension nor a budget limit is
converted into failure.

After the winning branch succeeds, a separate `commit` event imports its value
and marks all remaining alternatives `pruned`. Their stores, choices, and pending
tasks remain available for inspection, but cannot run or receive refreshed input.
Any still-active nested work under a discarded branch is pruned too. Failed
alternatives keep their failed status. Unexpanded choices remain one pruned leaf;
the debugger does not execute them merely to display all possible descendants.

The imported value is unified with the caller's destination only after commitment.
If that or a later constraint fails, discarded alternatives never reopen. Returned
unknowns and closure captures use the same sharing rules as `all`. Search snapshots
carry their `all`/`one` kind, and wrapped events carry `searchKind` so tree labels,
source previews, and history preserve mixed search paths.

## Deliberate boundaries

There is no static type system (verify only reports), division, equality of
two different functions, or general constraint solver. The
top-level answer collector remains a host API distinct from language-level `all`
and `one`, though it orders its alternatives as `all` does.
Limits bound
machine transitions, not the cost of one very large bigint operation or a deeply
nested host-constructed AST.

## Browser debugger

`src/ui/worker/session.ts` adapts the machine to reset, step, and bounded-run
commands. The worker owns the machine; React receives printable snapshots,
answer strings, and event deltas through the typed protocol. Runtime closures and
stores stay inside the worker. The protocol is internal to the application, not a
public API for untrusted input.

`src/ui/useMachine.ts` manages worker lifetime and rejects stale responses. Reset
terminates the worker, including ongoing execution, and creates a fresh session.
Switching examples also clears selections and history. Only one execution request
is in flight at a time. The trace retains the most recent 500 events while the
machine's transition count stays cumulative.

The inspector shows either the live state or a past state. A past state is
rebuilt by replaying a fresh machine for that many transitions in the worker;
no per-step snapshots are retained, and the live machine is unaffected. Waiting reasons reflect a task's last scheduler check; a subsequent
binding can unblock it on the next step. Failed branches retain their work for
inspection, but those tasks no longer run. Results display only the machine's
completed ordered prefix.
