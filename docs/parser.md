# Source parser

`parse(source)` returns the core `Expression` accepted by `new Machine(...)`.
This is a small surface language for our experimental machine, not a full Verse
parser. It adds no evaluation rules. The browser parses its displayed examples;
the manual AST examples remain independent references for testing.

## Syntax

| Form                                 | Meaning                                                                           |
| ------------------------------------ | --------------------------------------------------------------------------------- |
| `123`, `-123`                        | Exact arbitrary-precision integer literals                                        |
| `x`, `some_name2`                    | Variables; ASCII letters/underscore, then letters/digits/underscore               |
| `()`, `(x,)`, `(x, y)`               | Empty, singleton, and larger tuples                                               |
| `(expression)`                       | Grouping                                                                          |
| `exists x, y { expression }`         | Introduce fresh logical variables                                                 |
| `x := expression; body`              | Introduce `x`, equate it with the expression, then evaluate the body              |
| `x: type; body`                      | `x := :type`: `exists x, x' { x = type[x']; body }`, x the type's result          |
| `:type`                              | An unknown of the type: `exists u { type[u] }`                                    |
| `type{term}`                         | A type matching its argument against term; a function term wraps it (a contract)  |
| `(p1, p2) => body`                   | The parameter is a term matched against the argument; see README                  |
| `(x: any) => body`                   | Bind the argument to `x`; a bare name `x` in a parameter is an occurrence         |
| `e1 where e2`                        | `e1`'s value once `e2` holds; in a parameter, `e2`'s names reach the body         |
| `var x := expression; body`          | A var: a reference holding the value; plain `x` reads it                          |
| `set x = expression`                 | Write a var in scope; returns `()`                                                |
| `expression = expression`            | Unification; not assignment or Boolean comparison                                 |
| `first; second`                      | Evaluate both; return the second result                                           |
| `left \| right`                      | Ordered choice, retaining duplicate results                                       |
| `all { expression }`                 | Collect a local search into one tuple                                             |
| `one { expression }`                 | Return the first successful value and prune later alternatives                    |
| `fail`                               | Explicit failure                                                                  |
| `int`, `tuple`                       | Built-in types: functions returning their argument or failing                     |
| `any`                                | The type of every value: returns its argument, never fails or waits               |
| `_`                                  | In a term matched against a value, matches anything and binds nothing             |
| `alloc(v)`, `read(r)`, `write(r, v)` | Create, read and update a reference; plain calls, not checked                     |
| `a + b`, `a - b`, `a * b`            | Integer arithmetic                                                                |
| `a < b`, `<=`, `>`, `>=`             | Filter; return the left operand on success                                        |
| `x => expression`                    | `(x) => expression`: x is an occurrence; use parentheses when embedded            |
| `callee[argument]`                   | The plain call (core application): may fail or give several results; indexing too |
| `callee(argument)`                   | `check<succeeds> { callee[argument] }`: the call must give exactly one result     |
| `check<effect> { expression }`       | Collect the results; `succeeds` needs one, `decides` at most one, `fails` none    |
| `{ first; second }`                  | Group an expression or sequence, including function bodies                        |
| `// comment`                         | Line comment                                                                      |

`exists`, `fail`, `all`, `one`, `if`, `then`, `else`, `for`, `var`, `set`, `check`, `type`, `where`, `_`,
`int`, `tuple`, `any`, `alloc`, `read`, and `write` are reserved. Whitespace and newlines separate tokens but do
not sequence expressions. Use semicolons. A final semicolon is optional in a
program or parenthesized/braced expression. Tuple lists allow a trailing comma.
There are no strings, Boolean literals, division, or general unary negation yet.

Application always has one argument: `f()` and `f[]` pass the empty tuple, and
`f(x, y)` and `f[x, y]` pass a tuple, as in Verse. `f[x]` is the core
application. `f(x)` wraps it in `check<succeeds> { … }`, a search whose result
count must be exactly one (otherwise the branch stops with an error), except
for `alloc`, `read` and `write`, whose calls always give one result. A
check's other effects are written directly: `check<decides> { e }` and
`check<fails> { e }`.

An **atom** is an integer, variable, tuple of atoms, or function value. The core
requires atoms in arithmetic/comparison operands, tuple elements, application
positions, and the left side of an equation. Source may write any expression
there: the parser names it first with a fresh variable, as VC's desugaring into
A-normal form does, left to right, in one flat list of steps:

```text
r := alloc(0); write(r, read(r) + 1)
```

becomes

```text
exists r {
  r = alloc[0];
  exists $1 { exists $2 { $1 = read[r]; $2 = $1 + 1; write[r, $2] } }
}
```

The operands are named before a call's check, as the authors' desugaring pulls
them out of `f(a)`, so `f(g(x))` is `$1 = check<succeeds> { g[x] };
check<succeeds> { f[$1] }`.

The names start with `$`, which source cannot write, and the debugger shows
them as intermediate values (see **Show internal variables**). Each step keeps
the source range of the operand it names. Because the steps run in source
order, choices keep their order (`f(1 | 2) + (10 | 20)` gives `11`, `21`, `12`,
`22`) and so do reference operations. A plain variable stays where it is, but a
var used before a later named operand is read in a step of its own, so
`var x := 0; x + { set x = 1; x }` reads `0` and gives `1`.

From tightest to loosest, precedence is application/indexing, multiplication,
addition/subtraction, comparison, equation, choice, `where`, sequence. Equations and
comparisons do not chain. Choice and sequence associate to the right, matching
the existing AST examples. A lambda's body extends through choices; use braces
or parentheses to include a sequence in its body.

In particular, `x = 1 | 2` means `(x = 1) | 2`. Write `x = (1 | 2)` to constrain
`x` to a choice. The right side of `:=` extends through choices, so
`x := 1 | 2; x` binds a choice to `x`.

`where` follows the reference parser (`Def where Defs`, with
`Def := … ':=' (BraceInd | Def)`): it is looser than a choice and an
annotation, and the value of `:=` includes it, so `x := 1 | 2 where x > 1` is
`x := ((1 | 2) where x > 1)` and `x: int where c` is `(x: int) where c`. Its
right side is a list of statements separated by commas, so in a parameter list or a tuple it takes the items after
it: `(x: int where x > 0, y: int)` is one parameter whose condition declares
`y`. A lambda's body includes a `where` after it. `e1 where e2` lowers to
`exists $1 { $1 = e1; e2; $1 }`; matched against a value it is MWhere,
`w := (u ⇝ e1); e2; w`.

## Lowering and scope

`exists x, y { body }` becomes nested `exists` nodes in declaration order.
`x := value` is the equation `x = value`, and `x` belongs to the enclosing
block: the program, a choice branch, a function body, an `if` or `for`
condition or body, or a `one`, `all` or `exists` body. Its `exists` wraps the
first statement of the block that mentions `x`, so `x := value; body` becomes
`exists x { x = value; body }` as with the manual `ast.letIn` helper, while a
use before the declaration moves the `exists` earlier. A name is declared once
per block; a nested block may shadow it. A `var` is declared once per block too,
but scopes over the statements after it.

`all { expression }` and `one { expression }` are core expressions, not atoms
or desugarings; as operands they are named like any other expression.
The parser requires braces and preserves separate ranges for the search boundary
and its body. Its body has ordinary lexical access to enclosing variables;
local declarations may shadow those names. At runtime, outer unknowns are rigid
inside the search: an inner equation can check their values or wait for them,
but cannot supply their bindings. This also applies through aliases, tuples,
and function captures. Each nested `all` or `one` establishes its own boundary. `one` returns the first
successful value and prunes later alternatives; it fails if none succeeds.

Parsing checks syntax and declarations. `Machine` separately checks for
unbound variables, including inside function bodies, and throws a
`ScopeError` with the name's source range. Thus `parse("missing")` succeeds,
while constructing a machine from it rejects the unbound name. A name in a
parameter is an occurrence, so one that is unbound there, as in
`(y) => 1`, gets a message suggesting `y: any`. A syntactically valid program can still fail, suspend, or exhaust
its execution budget.

## Source ranges and errors

Every parsed AST node has a `source: { start, end }` range. Offsets are zero-based
UTF-16 positions in the original input, with an exclusive end:

```ts
const source = "  12 + 3  ";
const expression = parse(source);
source.slice(expression.source.start, expression.source.end); // "12 + 3"
```

Ranges exclude surrounding whitespace/comments and include intervening text.
Grouping parentheses or braces belong to the grouped root's range. Distinct
occurrences of the same variable have distinct ranges.

Lowered nodes retain their surface origins:

- All nested binders from one `exists x, y` share that whole expression's range.
- The binder and sequence introduced by `:=` span the declaration and body;
  the generated equation spans the declaration alone. Its left variable points
  to the declared identifier.
- Function bodies retain their own ranges, including after closure creation.

Source metadata is optional in the public core AST types to preserve the manual
AST API. It does not affect scheduling, unification, or result order. A range
refers to the source string passed to that parse call; keep the string alongside
the AST. Nodes introduced by lowering can share ranges, so a range is not a
unique runtime task ID.

The machine propagates these origins into tasks and exposes them as `source`
on pending-work snapshots and `StepEvent`s. Evaluating a child expression uses
that child's range; generated administrative work inherits its parent's origin.
This includes tuple-index choices and the unification that checks a calculated
result. Entering a function body switches to the body's definition-site range;
binding its parameter retains the call-site range.

Suspension and branch copies preserve ranges. Each branch snapshot also retains
its `lastStep`, independently of the UI's bounded trace. New branches inherit the
fork event, including its parent branch identity. Whole-branch `succeeded` and
`stuck` events have `source: null`; manual ASTs without source metadata also
produce null origins.

The debugger highlights the source of the next transition, which the worker
knows exactly from a lookahead on a copy of the machine; once nothing remains to
run, it shows the selected branch's last step instead. By default it follows the
branch of the next transition. Manual selection allows inspection while paused;
Step and Run resume following the scheduler. Hovering or keyboard-focusing a task
or trace entry previews that entry's source, including entries from other
branches. Leaving the preview restores the default highlight.

Tasks also carry an `id`, and events carry `taskId` (null for branch-wide events).
IDs survive suspension and copying into child branches; qualify them with the
branch ID. Replacements receive new IDs even when they share the same source
range, so execution feedback never mistakes newly generated work for the task
that created it. Each task also records `created`, the step (in its search's
numbering) whose transition created it; the UI tags tasks created by the last
Step as new.

`MachineSnapshot.nextStep` describes the scheduler's next action: an `attempt`
with branch/task IDs, a branch `complete`/`stuck` transition, or null when finished.
It is read-only inspection of the same revision check used by the scheduler.
An eligible task may still block, and a retry can be skipped silently before
the next observable event comes from a later task. This metadata drives automatic
branch selection; it is not a prediction of the next successful operation or
trace event.

Pending tasks and events expose an `internal` flag for fresh unused-result
bindings. Classification is based on the operation and current store, not its
description. Ordinary constraints, output production, potentially failing
unification, evaluation, choices, and suspension remain visible. Branch snapshots
retain `lastVisibleStep` as well as `lastStep`, so filtering does not leave source
highlighting or task markers pointing at hidden bookkeeping.

The core `step()` and `run()` APIs remain raw. The browser's default Step executes the pending transition, then stops before
the next key event (including commitment). Small step stops before the next
shown transition. Both retain all intermediate events. Automatic
skipping is bounded at 10,000 transitions per request. Run budgets and transition
numbers still count every raw transition; filtering never deletes execution.

Syntax errors throw `ParseError` (a `SyntaxError` subclass) with `range`, one-based
`line` and `column`, and a message. Columns count UTF-16 code units; LF, CRLF, and
CR line endings are recognized. Missing input points to a zero-width range at
EOF. Parsing stops at the first error; editor recovery is not implemented yet.

Inner transitions are wrapped as `search` events with a `searchEvent` containing
the child's local event. The wrapper has a global step number, the enclosing
branch/task IDs, the child's source range, its bookkeeping flag, and the
`all`/`one` search kind.
Each branch snapshot retains its `searches`, keyed by the owning task ID, with
the search kind and recursive snapshots for local inspection even after
collection or commitment. Pruned branches retain their pending work. Branch and task
IDs inside a search belong to that search, not the enclosing machine.
