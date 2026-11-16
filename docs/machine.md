# The abstract machine

The machine (`src/machine.ts`, `src/machine.state.ts`, `src/evaluator.ts`)
runs a subset of the Verse Calculus and of Essential Verse. Its references are
the Verse Calculus paper (VC, ICFP'23, [paper](https://simon.peytonjones.org/verse-calculus/)), especially sections 2, 3 and
4.1.1, and the authors' Essential Verse rewriter. Machine transitions are
implementation steps, not a one-to-one transcription of the rewrite rules. The
tests record the supported semantic examples; the implementation is not a
proof of equivalence to either calculus. [feature-map.md](feature-map.md)
compares the two construct by construct, and [departures.md](departures.md)
lists the approved departures.

## Core syntax

`src/ast.ts` defines the core that `parse` produces and `new Machine(...)`
accepts:

```text
atom ::= integer
       | variable
       | (atom, ...)
       | pattern<fx> => expression          lambda; <fx> and a range are optional
       | int | tuple | any | type           built-in types
       | alloc | read | write               built-in reference operations
       | current(x)                         the value of the var x

pattern ::= variable | (pattern, ...)

expression ::= atom
             | exists x { expression }
             | var x := expression; expression
             | set x = expression
             | atom = expression
             | expression ; expression
             | expression | expression
             | all { expression } | one { expression }
             | check<fx> { expression }
             | if (expression) then expression else expression
             | for (expression) expression
             | atom ⇝ for (expression) x => expression     MFor
             | fail
             | arithmetic(operator, atom, atom)
             | compare(operator, atom, atom)
             | atom[atom]                                   application
             | atom |><fx> atom                             assertion (OfType)
             | expression |><fx> atom                       ascription
```

The constructors in `src/ast.ts` build this representation by hand: `letIn`
expands into an existential and an equation, `declare` into `x: t`'s
`exists x, x' { x = t[x']; … }`, `call` into `check<succeeds> { f[x] }`, and
`check("iterates", e)` is `e` itself, as the authors' rewriter makes
`check<iterates>` its block. Compound arguments must be named explicitly; the
parser lowers surface programs into this core ([parser.md](parser.md)). Scope
is validated before execution, including inside lambda bodies: an unbound
name throws a `ScopeError`.

A lambda carries metadata the run ignores: its declared effects (a count and
heap effects, which only verify reads) and its declared range. The parser
always gives a lambda a single name as its pattern, as Essential Verse's
`λu. u ⇝ t`; a tuple pattern is MTup's equation at the start of the body. Tuple
patterns remain for hand-built ASTs. An `if` or `for` condition's leading
`exists` declarations scope over the `then` body or the `for` body.

Integers use `bigint`. The number overload of the literal constructor rejects
unsafe integers instead of silently rounding. Arithmetic supports `+`, `-` and
`*`; comparisons support `<`, `<=`, `>` and `>=`. Comparisons return their left
operand on success and fail otherwise. These operators require integer
operands, except that `+` also appends two tuples, as Essential Verse's `Add`
on two arrays. They wait for unknown operands and do not solve arithmetic
backwards. Known unsupported operand types are stuck with a diagnostic.

An operator also waits for the steps that name its operands (`waits` on the
node, `operand` on each step's equation): the work a step starts carries its
temporary (`Task.operands`, inherited by all it becomes), and the operator is
blocked while any other work of the branch carries one it waits for. In
Essential Verse the operands' statements stay in the primitive's argument,
which must be a value before the primitive reduces, so `8 - (3 * y; 3)` waits
for `3 * y`.

## State and ownership

A search (`SearchState`) owns an ordered list of leaf branches, which
represents its current search tree. Each branch (`Branch`) owns a variable
store with its heap, an ordered task list, a result variable, the searches its
tasks started, and a status: `running`, `succeeded`, `failed`, `stuck`,
`error` or `pruned`. Each branch also records the forks on its path (step,
alternative position and count, a label for the alternative, and source
ranges), so the debugger can rebuild the tree without retaining interior
branches.

Source names map to numeric variable IDs through lexical environments. IDs are
local to a branch's store. Each function application allocates fresh
parameters and each existential allocates a fresh variable. Closures capture
environments, not a particular store, so a captured ID resolves in the
currently executing branch. Syntax, environments, cells and runtime values are
immutable; bindings are write-once.

Choice replaces a branch with ordered children. Each child receives its own
copy of the store and task records, including earlier suspended work and all
later work, and copies of the searches its parent started. Immutable values and
syntax are shared. No child can modify a sibling's bindings or suspension
state.

A task (`Task`) holds one operation and the bookkeeping that follows it: an
`id`, the step that `created` it, its source range, the call `frame` it belongs
to (such as `fact[2] › for #1`), the fork it descends from (`origin`), and the
chains of calls (inside a verification), `for` rounds and operand steps it
belongs to. A waiting task records the branch revision at which it last
blocked and why.

## Tasks and transitions

Evaluation expands syntax into smaller tasks. The operations are `evaluate`
(an expression into a destination), `unify`, `arithmetic`, `compare`, `apply`,
`choose`, `for-next` and `for-result`, and, in verify mode, `verify`, `opaque`
and `assume`. Executing one gives a `Transition` (`src/runtime.ts`):
`progress` (replacing the task with new tasks), `fork`, `collect` (a search to
start or advance), `blocked`, `failure`, or `error` (a search that ends with an
inner error, or a verification's own check with the wrong count); inside a
verification also a request to its world: `assume` (split on a question),
`unmodelled` (abandon the world) or `discharge` (drop a world that cannot be).
The machine itself turns a search nested past its limit into an error.

Result destinations are values or logical variables; delivering a result means
unifying it with the destination. No assignment can overwrite an already
constrained result.

Sequencing schedules both expressions and retains the second result. The first
expression still has to succeed even when its value is unused. An equation
evaluates its right side against its left side, and connects the agreed value
to the surrounding result destination. The parser writes an equation whose
side is a tuple, a `:t`, a `for` or another equation as Essential Verse's
MUnif, both sides matched against one input ([parser.md](parser.md), Statements
as terms). A known output never cancels pending work.

Unification links distinct unknowns, binds unknowns to values, decomposes
tuples, and rejects incompatible data. Essential Verse has no occurs check: its
rewriter promotes `x = v` only when `x` does not occur in `v`, so `x = (x,)` is
an equation no rule reduces. funl's unification, which follows tuple edges and
aliases but not closure environments, holds such an equation blocked on `x`
(stuck, not failed); if `x` gets a value elsewhere, the equation compares it
and fails, since no finite tuple contains itself. Equal values unify, as
Essential Verse's EqVal: `x = x` holds at once, whatever `x` will hold, and a
function equals itself, reached through two names or as the copy a search
hands back (the same function term capturing the same cells). Two different
functions are not compared: that equation waits, as unsupported, and so do two
closures made by two calls (the rewriter freshens their names, and is stuck
too). Verse's EqVal also equates two function terms written alike, which funl
does not, an approved departure. A function unified with an integer or a tuple
fails, as Essential Verse's EqFail fails two different heads. A reference
unifies only with itself.

A `check<fx>` whose results have the wrong count is stuck, as in Essential
Verse, whose rewriter has no rule for it: the check waits for good (blocker
reason `broken`, whose message names the check and its count), and the rest of
its branch still runs, so a failure there fails the branch. A stuck branch's
diagnostic names the broken check found under it. Only a verification's own
check ends a world with an error on its count (verify's reading of the world,
not a run's). The machine's nesting limit, `MAX_SEARCH_DEPTH` (200 nested
searches), ends a branch with an error: a resource limit of funl's own, an
approved departure.

Primitive operations wait for their operands. A known closure can be called
with an unknown argument. Applying a tuple to an unknown index exposes an
ordered choice over its finite index range; each alternative constrains the
index and returns the corresponding element. Known integer indices are checked
directly, and an index out of range fails. Applying an integer or a reference
is stuck as unsupported.

The built-in types are visible partial identities, as Essential Verse's
prelude defines `int`: `int[x]` returns an unknown `x` at once, and only its
check waits until `x` is known; `tuple` does the same for tuples, and `type`
for functions (a closure, a built-in or a `type{…}` wrapper). `any` returns its
argument and checks nothing.

The assertion `v |><fx> t` (Essential Verse's OfType, which the parser writes
for `:t` in a function's range) runs as the call `t[v]`, its effect ignored, as
the authors' rewriter reduces it outside a verification (`reduceOfType`); the
trace says, for example, `Assertion 'u5 |> int runs as the call int['u5].`. An
ascription `e |><fx> t` runs its body, `y := e; check<succeeds>{ t[y] }`
(TOfTypeVR). Inside a verification both may be Skolemise's instead
([verify.md](verify.md)).

A blocked task records why it waits: `unknown` (an unknown it needs),
`rigid` (an outer unknown a search cannot bind; see
[Outer variables](#outer-variables)), `choice-order` (a choice
behind work that may still choose), `effect-order` (a reference operation
behind work that may still use references), `search` (an unfinished search or
`for` round), `unsupported` (an operation outside the subset, such as two
different functions compared) or `broken` (a check with the wrong count).

## Scheduling and result order

The scheduler scans work in structural order. A blocked task stays in its
original position while later tasks run. After progress, the branch revision
changes and suspended operations are reconsidered; there is no dependency
subscription mechanism. A suspension is reported once per task, and successful
execution after suspension is marked `resumed`.

Choice splitting follows Essential Verse's rewriter (`choiceFree` in
`reduction/Red.hs`): the leftmost redex is always taken first, so a choice
fires only once everything before it is stuck and choice-free. Runnable work
runs before a later choice; of work that waits (`mayChoose` in
`src/evaluator.ts`), these are choice-free and let a later choice split:

- a call or an index whose function or tuple is unknown, whatever it turns out
  to be: once known, the call is a redex before the choice;
- a started `for` and its continuation, whose bodies are work of their own, and
  a `for` waiting for its bodies' tuple;
- an `all` or a `check` waiting for its search.

A waiting `if` or `one` is not (the rewriter's `iter(IF)`), nor a choice
waiting for its turn, so a later choice waits for them. For example:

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

Before a fork, the machine checks ahead (`failureAhead`): it runs the later
work that cannot fork, call a function, start a search or use a reference on a
scratch copy of the store. If that work fails there, it fails in every
alternative, so the branch fails at once instead of forking. Where the
alternatives, or work the check does not run, reach a rigid outer unknown
(one of an enclosing branch, which a search reads but cannot bind), the
check stops at the first step that binds an unknown they reach, since that work
may alias it to the rigid one: `x: any; all{ v := (x | x); v = 1; v = 2 }; 5`
is stuck, as in Verse. The copy is discarded either way, so a check that finds
nothing leaves the order of work unchanged. This check lets `append` run
backwards without unfolding its recursion forever; it is an approved
departure, since it ends some programs on which Verse runs out of steps
([feature-map.md](feature-map.md), Fork order).

The scheduler is leftmost and is not a general normalizing or fair evaluation
strategy: endlessly runnable work may starve later work, including failure.
Untyped self-application can diverge even without a dedicated recursion
construct. Step budgets expose this as `limited`; they do not claim that a
program fails or cannot make progress under another strategy.

## References and vars

`alloc(v)`, `read(r)` and `write(r, v)` are VC Appendix F's references, as
built-in functions. Values may contain unknowns; only the reference itself must
be known. `var x := e; body` allocates a reference holding `e`'s value and
binds `x` to it; each plain `x` in `body` is a `current(x)` atom, read when the
enclosing step resolves its names. `set x = e` writes `e`'s value to `x`'s
reference and returns `()`.

Reference operations follow program order within a branch. Work that may use
references (a call of a function, a search, a `for`'s next round, a reference
operation) holds later reference operations back (blocker `effect-order`). A
program that mentions no reference at all (no `var`, `set`, read of a var,
`alloc`, `read` or `write`, function bodies included) has no heap to order, so
none of these waits exist there (the purity gate, `mentionsReferences`): pure
programs run as Essential Verse orders them.

Across alternatives, reference operations take turns, as VC threads its store
(Appendix F). Every search runs its alternatives in order (`all` and `check`
head-first; `one`, `if` and `for` their first open one), so a branch steps only
once every branch before it in its search has succeeded or failed, and its
reference operations never wait for an earlier alternative. Verify's worlds are
not alternatives and hand on no heap.

When it first steps, a branch takes the heap of the nearest earlier branch that
succeeded in its own turn, if that happened after the branch's heap was set;
otherwise the heap it was forked with is current. A branch that succeeded
without its turn never touched the heap, so it is skipped. The heap is copied
once, when needed (`handOverHeap`): bound variables are replaced by their
values, cells the two branches still share stay shared, and any other cell the
heap needs, an unknown or a closure capture, is copied with its binding. A
failed branch hands on nothing. A search starts from its branch's heap; `one`,
`if`, `check` and each round of `for` commit the heap of the alternative they
take, and `all` commits the heap of its last success that had its turn.

A search started before a fork is copied into each alternative. When the branch
takes a new heap, each pending search is rebased onto it: the new heap with the
search's own writes on top, since they belong to this branch's copy of the
search. Reference numbers come from one counter per machine, so a reference is
fresh in every branch and a rebased heap never reuses a number.

One limitation: an unknown stored in the heap by one alternative reaches the
next as a fresh copy. If an earlier answer of `all` also holds it, binding one
later does not bind the other, just as different answers of `all` have
independent cells.

## Searches

`all`, `one`, `check`, `if` and `for` each run a local search: a child
`SearchState` owned by the task that started it (kept in the branch's
`searches`, keyed by task ID). The evaluator requests the search (a `collect`
transition); the machine owns it. Starting the search, advancing a single child
transition, and delivering the result are observable transitions of the
enclosing branch. There is no unbounded inner `run()` call, so a running inner
search remains subject to the outer step budget. A `search` event wraps the
child event, propagates its source and internal flag, and carries the
enclosing branch and task identity and the search kind. Inner forks and
failures do not change the enclosing branch's status.

Every search runs one alternative at a time, in order. `all` and `check` run
their first alternative that has not succeeded or failed, as Essential Verse's
`iter(ALL)`; `one`, `if` and `for` run their first alternative that has not
failed. While that alternative is stuck, no later one runs, so a divergent
later alternative behind it leaves the search stuck rather than out of steps.
The machine's own search over the program is an `all` in this sense: an answer
after a stuck or broken alternative is never computed.

### Outer variables

Outer variables are rigid inside a search (VC sections 2.5 and 6.2): they can
be read, but cannot be bound by its equations. An inner equation with an
unknown rigid operand suspends (blocker `rigid`). A flexible local may alias an
outer unknown in either equation orientation; subsequent unification follows
the alias and still respects rigidity. The same rule applies to unknowns inside
imported tuples and function environments. Every nested search treats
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

The search waits without binding `x`. The outer branch binds `x` to 2, then the
inner task resumes and fails. The result is `(2, ())`, not failure of the outer
branch. An outer choice instead copies the waiting search, so each copy
observes only its own enclosing branch's bindings.

At entry, the child store imports the body's free-variable environment as rigid
proxy cells. A map records each proxy's immediate-parent ID; newly discovered
cells inside supplied tuples or closures receive fresh local IDs. Before each
child step, synchronization copies newly available bindings inward. Actual new
information advances the child revision and reopens stuck branches. Pending
task IDs, completed alternatives and trace history remain intact; no search is
restarted.

Delivering a result copies its reachable local cells into the caller with fresh
IDs: aliases and closure captures within one answer stay shared, while
different answers have independent local cells. References to outer variables
map back to their original caller cells, so returned values preserve sharing
with the enclosing computation. Returned functions can still be called, and
returned unknowns can be constrained later. Copying registers cells before
their bindings so self-capturing closures terminate correctly.

### `all`

`all { e }` returns one tuple of `e`'s successful results, in order and
including duplicates; no result gives `()`. Collection follows VC section 2.6.
It waits while any alternative is stuck. Nested `all` collects tuples without
flattening.

### `one`

`one { e }` returns the first successful value directly. All preceding
alternatives must have failed; if every alternative fails, `one` fails the
enclosing branch. This follows VC sections 2.5–2.6. If the first unresolved
alternative is stuck, the search suspends and enclosing work can supply outer
input; it does not run a later alternative while waiting.

After the winning branch succeeds, a `commit` event imports its value and
marks all remaining alternatives `pruned`. Their stores, choices and pending
tasks remain available for inspection, but cannot run or receive refreshed
input; any still-active nested work under them is pruned too. Failed
alternatives keep their failed status. The imported value is unified with the
caller's destination only after commitment. If that or a later constraint
fails, discarded alternatives never reopen.

### `if`

`if (c) then t else e` searches its condition `c` as `one` does. The variables
`c` declares are created in the search's root store. The condition's first
success commits: its declared variables are copied out into the `then` body's
environment, its writes are kept, and the remaining alternatives are pruned.
A condition with no success selects `else`, and its writes are undone. Either
way the chosen body runs in the enclosing branch, so its own choices and
failures are not undone by the `if`: a failing `then` body does not fall back
to `else`.

### `for`

A `for` takes its condition's successes one at a time, as VC's `split`
desugaring does. Like `one`, its search schedules only the first alternative it
has not taken. Once that alternative succeeds, the `for` commits its heap and
copies its declared variables into the enclosing branch, then replaces its task
with the body's work and a `for-next` task. The `for-next` task keeps the
`for`'s task ID, and with it the search. In program order it is a reference
operation whenever the `for`'s code may use references, so in a program that
mentions references it waits for the body.

The body's work belongs to its round (`Task.rounds`, inherited by all it
becomes). Once the condition has no success left, a `for-result` task gives the
tuple of the bodies' values, and, as Essential Verse's `IFor` conses each body
onto it, it waits while work of one of its rounds is unfinished: the tuple
exists only when every body is a value (an unknown counts as one). A body's
failure still fails the branch at once. Each body is evaluated, as VC's map
does, rather than flattened: a body with several results forks the branch, one
tuple per combination.

A `for` matched against a value (Essential Verse's MFor, `x ⇝ for(t0){t1}`,
which the parser makes of a `for` in a parameter) has an input: each round
binds a new unknown, the round's item, which its body matches against `t1`, and
once the condition is done the value must be the tuple of the items (`'1 ⇝ for
(c) 'u1 => { … }` in the core view). That equation does not wait for the
bodies, and a value of the wrong length fails only then.

When a body has run, the condition's remaining alternatives are rebased onto
the branch's heap and count as already having it, so their turn does not hand
them the heap of the success before the body. The search is decided only when
no alternative remains. A fork in between, such as a body with two results,
clones the search, and each fork continues the condition on its own heap.

### `check`

`check<fx> { e }` collects `e`'s results as `all` does, then requires the
count `fx` allows: `succeeds` exactly one, `decides` at most one, `fails` none.
Where the count allows it, no result is a failure, and one result is the
check's value, with its writes. A count the effect does not allow is stuck (see
Tasks and transitions): `check<succeeds> { fail }` is stuck, not failed. The parser writes
`check<iterates> { e }` as `e`, so a run meets no `iterates` check.

## Verify mode

`new Machine(program, { verify: limits })` also verifies each function with a
count effect where the run makes one: a `verify` task runs the function's body
on a skolem argument, an unknown constant that stands for every argument, in a
`verify` search whose branches are worlds. A primitive whose answer depends on
a skolem splits its world in two, one assuming the question and one its
negation (`assume` events); a world whose assumptions contradict each other is
discharged, and a world verify does not model is abandoned. A call to a
function with a declared range and count may be taken by its declaration (an
`assume` search over an unknown result). Verifications are hypothetical: they
give the program no value, hand on no heap, and never hold the program's own
run back, whose steps and answers are those of an ordinary run. Budgets bound
each verification's steps, worlds and assumptions. [verify.md](verify.md)
describes the mode, its verdicts and its departures.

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
  residual unknowns; a bare unknown is a value, not a suspended task.
- A failed branch has a contradiction, a failed comparison or type check,
  explicit `fail`, an index out of range, a `one` with no result, or a
  `check<decides>` or `check<fails>` with none. It contributes no answer.
- A stuck branch has required work but nothing runnable. Its snapshot includes
  the blocked tasks and their reasons.
- A branch ends with an error when a search nests deeper than the machine's
  limit. A search that reaches an alternative with an error (once every
  alternative before it is resolved) ends with that error too, so the error
  passes out through the searches around it.
- `run(maxSteps)` returns `complete`, `stuck`, `error`, or `limited` when
  runnable branches remain after its additional-step budget. Calling `run`
  again continues the same machine.

Answers expose only the completed ordered prefix. If an earlier branch is stuck
or has an error, later completed branches remain visible in snapshots but are
not published as if the gap had failed. Data answers are resolved out of the
store. Closure answers are inspectable runtime values, not standalone callable
JavaScript functions.

`step()` performs one observable transition, including at most one inner
transition, and returns its `StepEvent`; `peek()` computes the next event on a
copy of the state. An event carries the branch ID, its kind (`progress`,
`commit`, `suspend`, `fork`, `succeeded`, `failed`, `stuck`, `error`, `search`
or `assume`), the operation, a message, the source range and task ID, an
`internal` flag for bookkeeping steps, and the cells it affected: `bound`, the
cells that acquired a binding, and `changed`, the cells whose value, read
through the store, changed, with the unknown each still reads as. It also
marks a branch's first transition (`branchStart`), the first transition of a
body an `if` selected (`bodyStart`) and the call frame. Rigid proxies
synchronized from an enclosing computation are not reported as bound by the
inner step.

`snapshot()` gives printable bindings, references, pending work with its
waiting reasons, the searches each branch started (with their kind, source and
recursive snapshots, kept after collection or commitment), and `nextStep`, the
scheduler's next action. Neither events nor snapshots use a DOM or Node API.

Task IDs survive suspension and copying into child branches; qualify them
with the branch ID. Replacements receive new IDs even when they share a source
range, so execution feedback never mistakes new work for the task that created
it. Each task's `created` step (in its search's numbering) lets the UI tag
tasks created by the last Step as new. Events carry `taskId`, null for
branch-wide events, and a `source` range ([parser.md](parser.md), Source
ranges and errors). Each branch snapshot keeps its `lastStep` and
`lastVisibleStep` (the last step that is not internal) independently of the
UI's bounded trace; new branches inherit the fork event as their last step.

`nextStep` is either an `attempt` with branch and task IDs, a branch
`complete` or `stuck` transition, or null when finished. It reads the same
revision check the scheduler uses, without executing anything: an eligible
task may still block, and a retry can be skipped silently before the next
event comes from a later task. It drives automatic branch selection; it does
not predict the next event.

The `internal` flag marks only the wiring of a fresh, unused result
(`isBookkeeping`), judged by the operation and the current store. Constraints,
output production, possibly failing unification, evaluation, choices and
suspension stay visible. Inside a search, branch and task IDs belong to that
search, not the enclosing machine. The core `step()` and `run()` are raw:
budgets and step numbers count every transition, and filtering in the debugger
never deletes execution.

## Deliberate boundaries

A run has no static type system (verify only reports), division, equality of
two different functions, or constraint solving: operators do not run backwards.
The top-level answer collector is a host API distinct from language-level
`all` and `one`, though it orders its alternatives as `all` does. Limits bound
machine transitions, not the cost of one very large bigint operation or a
deeply nested host-constructed AST.

## Browser debugger

`src/ui/worker/session.ts` adapts the machine to reset, step and bounded-run
commands. The worker owns the machine; React receives printable snapshots,
answer strings and event deltas through the typed protocol. Runtime closures
and stores stay inside the worker. The protocol is internal to the
application, not a public API for untrusted input.

`src/ui/useMachine.ts` manages worker lifetime and rejects stale responses.
Reset terminates the worker, including ongoing execution, and creates a fresh
session. Switching examples also clears selections and history. Only one
execution request is in flight at a time. The trace retains the most recent
500 events while the machine's transition count stays cumulative.

The default Step runs the pending transition, then stops before the next key
event (`isKeyEvent` in `src/ui/eventSignificance.ts`): a source variable's
value changes (read from `changed`, ignoring the lowering's own names), a
primitive or call computes, work waits or resumes, a choice forks, a branch or
a selected body starts, a search commits, or a branch ends. Small step stops
before the next transition that is not internal. Both keep every
intermediate event, and skipping is bounded at 10,000 transitions per request.
A session can also run in verify mode for one declared function, so its worlds
appear in the tree and can be stepped.

The source pane highlights the next transition's source, which the worker
knows from `peek()`; once nothing remains to run, it shows the selected
branch's last step. By default the inspector follows the branch of the next
transition; a manual selection holds while paused, and Step and Run resume
following the scheduler. Hovering or keyboard-focusing a task or trace entry
previews that entry's source, including entries from other branches.

The inspector shows either the live state or a past state. A past state is
rebuilt by replaying a fresh machine for that many transitions in the worker;
no per-step snapshots are retained, and the live machine is unaffected. Waiting
reasons reflect a task's last scheduler check; a subsequent binding can unblock
it on the next step. Failed branches retain their work for inspection, but
those tasks do not run. Results display only the machine's completed
ordered prefix.
