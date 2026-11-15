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
| `x: t; body`                         | `x := :t`: `exists x, x' { x = t[x']; body }`, x the type's result                |
| `:t`                                 | An unknown of the type: `exists u { t[u] }`; no operand, see below                |
| `type{term}`                         | A type matching its argument against term; a function term wraps it (a contract)  |
| `(p1, p2) => body`                   | The parameter is a term matched against the argument; see README                  |
| `(x: any) => body`                   | `(x': any) => exists x { x = any[x']; body }`; a bare name `x` is an occurrence   |
| `f(p) := body`                       | Verse's definition form: `f := (p => body)`; see Definitions below                |
| `f(p)<fx>: t := body`                | `f := ((p)<fx> => (body \|> t))`: the function with the declared range `t`        |
| `e1 where e2`                        | `e1`'s value once `e2` holds; in a parameter, `e2`'s names reach the body         |
| `var x := expression; body`          | A var: a reference holding the value; plain `x` reads it                          |
| `set x = expression`                 | Write a var in scope; returns `()`                                                |
| `expression = expression`            | Unification; not assignment or Boolean comparison                                 |
| `first; second`                      | Evaluate both; return the second result                                           |
| `left \| right`                      | Ordered choice, retaining duplicate results; tighter than `=` and comparisons     |
| `all { expression }`                 | Collect a local search into one tuple                                             |
| `one { expression }`                 | Return the first successful value and prune later alternatives                    |
| `fail`                               | Explicit failure                                                                  |
| `int`, `tuple`                       | Built-in types: functions returning their argument or failing                     |
| `any`                                | The type of every value: returns its argument, never fails or waits               |
| `type`                               | The type of types: returns a function (closure, built-in, `type{…}`), else fails  |
| `_`                                  | In a term matched against a value, matches anything and binds nothing             |
| `alloc(v)`, `read(r)`, `write(r, v)` | Create, read and update a reference; plain calls, not checked                     |
| `a + b`, `a - b`, `a * b`            | Integer arithmetic; `+` also appends two tuples, `(1, 2) + (3,)` is `(1, 2, 3)`   |
| `a < b`, `<=`, `>`, `>=`             | Filter; return the left operand on success; chains, as `0 < x < 20`               |
| `x => expression`                    | `(x) => expression`: x is an occurrence; use parentheses when embedded            |
| `x: t = expression`                  | `(x: t) = expression`, an ascription; `:t = expression` likewise                  |
| `callee[argument]`                   | The plain call (core application): may fail or give several results; indexing too |
| `callee(argument)`                   | `check<succeeds> { callee[argument] }`: the call must give exactly one result     |
| `check<effect> { expression }`       | Collect the results; `succeeds` needs one, `decides` at most one, `fails` none    |
| `{ first; second }`                  | Group an expression or sequence, including function bodies                        |
| `// comment`                         | Line comment                                                                      |

`exists`, `fail`, `all`, `one`, `if`, `then`, `else`, `for`, `var`, `set`, `check`, `type`, `where`, `_`,
`int`, `tuple`, `any`, `alloc`, `read`, and `write` are reserved. `type` is
both: followed by `{` (after any space) it starts `type{…}`, and anywhere else
it is the built-in type of types, as in `t: type`, `:type`, `type[v]` and
`type{(:type) => :int}`. No other reading of `type {` parses, since a built-in
is never followed by a block. Whitespace and newlines separate tokens but do
not sequence expressions. Use semicolons. A final semicolon is optional in a
program or parenthesized/braced expression. Tuple lists allow a trailing comma.
There are no strings, Boolean literals, division, or general unary negation yet.

**Approved departures: syntax the reference rejects.** funl accepts three
forms the authors' parser gives a parse error on (measured):

- A trailing comma, `(x,)` and `(1, 2,)`. `(x,)` is funl's singleton tuple,
  and how funl prints one; the reference writes it `array{x}`.
- `x = :t`: a statement whose whole right side is `:t`, after a plain
  operand (no operator outside brackets) and a single `=`, as in
  `x = :int`, `(x) = :int` or `(y = :int; 1)`. Approved in this extent: a
  statement is one of the program, of a brace block (including the bodies
  of `all`, `one`, `exists`, `check`, `type{}`, `then`, `else` and `for`) or
  of a bracketed group or condition that holds a `;`; and any bracketed
  left side counts as plain (`(x | 2) = :int`, `{x} = :int`). The reference reads
  `y := :int`, `(:int) = 3`, `(3, :int)` and `f[:int]`, but not
  `x = :int`; funl reads `:t` there as the same unknown it is at the start
  of a statement. Every other `:t` after `=` is rejected at the `:`, as the
  reference rejects it: in a chain (`x = 1 = :int`, `x = :int = 1`), in a
  value (`y := 1 = :int`), a condition (`if (x = :int)`), a parameter item,
  a function's body, a tuple item, a lone bracket (`(x = :int)`), before a
  `where`, or after an operator (`x | 1 = :int`). The type extends as after
  any `:`, so `x = :int | 3` is `x = :(int | 3)`, approved with `x = :int`
  (the reference rejects both at the `:`).
- A bare block or a `set` as an operand: `x := {1} | 2`, `1 + {2}`,
  `y = set x = 5`. funl's braces only group, so `{1}` is `1`, and a `set`
  gives `()`.

Application always has one argument: `f()` and `f[]` pass the empty tuple, and
`f(x, y)` and `f[x, y]` pass a tuple, as in Verse. `f[x]` is the core
application. `f(x)` wraps it in `check<succeeds> { … }`, a search whose result
count must be exactly one (otherwise the check is stuck, as in Essential
Verse), except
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

Precedence follows the authors' parser (`parser/Parser/Verse.hs`), for every
operator funl has. From tightest to loosest:

| Level          | Operators                              | Associativity | Reference rule                   |
| -------------- | -------------------------------------- | ------------- | -------------------------------- |
| call, index    | `f(x)`, `f[x]`                         | left          | `Call := Base {Postfix}`         |
| multiplication | `*`                                    | left          | `Mul`                            |
| addition       | `+`, `-`                               | left          | `Add`                            |
| choice         | `\|`                                   | right         | `Choose := To ['\|' Choose]`     |
| greater        | `>`, `>=`                              | right         | `Greater := Choose [… Greater]`  |
| less           | `<`, `<=`                              | right         | `Less := Greater [… Less]`       |
| equation       | `=`                                    | left          | `Eq := NotEq {'=' NotEq}`        |
| declaration    | `x := e`, `x: t`, `x: t = e`, `:t = e` | right         | `Def`                            |
| `where`        | `e where c, …`, `e where {c}`          | left (blocks) | `Def … 'where' (KeyBlock\|Defs)` |
| `set`, `var`   | `set x = e`, `var x := e`              |               | `Var … ('='\|':=') Def`          |
| function       | `p => e`                               | right         | `Fun := Def {'=>' Fun}`          |
| tuple          | `,`                                    |               | `Commas := Expr {',' Expr}`      |
| sequence       | `;`                                    | right         | `List := Commas {';' Commas}`    |

So a choice binds tighter than a comparison or an equation: `x = 1 | 7` is
`x = (1 | 7)`, `x < 1 | 2` is `x < (1 | 2)`, `a | b = c` is `(a | b) = c`, and
`x := 1 | 2; x` binds a choice to `x`. Write `(x = 1) | (x = 2)` for a choice of
equations. A comparison gives its left operand, and comparisons chain to the
right, so `0 < x < 20` is `0 < (x < 20)`, which holds when both do. A chain may
turn, grouped as the reference groups it, `>` inside `<`: `3 > 2 < 5` is
`(3 > 2) < 5` and `1 < (x) > 0` is `1 < ((x) > 0)`. The reference's parser
also reads `< c >` after an operand as a specifier
(`Spec := '<' Choose '>'`), and such a chain is an error in funl, asking for
parentheses: after a `<` (not `<=`), when a `>` or `>=` follows the choice
`c`, and `c` starts right after the `<` (no space, as in `1 <(x) > 0`) or
starts with a name (as in `x < y > 0`, `1 < g[2] > 0`, `1 < x + 1 > 0`). The
builtins and `for`, `check`, `type` and `_` count as names there; `exists`,
`one`, `all`, `if` and `fail` do not. A space between an index and the `<`
prevents the specifier: `g[2] < x > 0` is a chain. There the reference gives a
parse error, or reads `x < y >= 0` as `x<y> = 0`, which its tester cannot run;
funl rejects all of these and reads every other chain as the reference does
(measured). `x = y = 3` is `(x = y) = 3`. A comma binds tighter than a semicolon, so `(1; 2, 3)` is
`1; (2, 3)`, and a parameter list with a `;` of its own, like
`(x: int, y > 7; y: int)`, is one sequence term, `(x: int, y > 7); y: int`. The
type in `x: t` and `:t` extends through comparisons and choices, as the
reference's `In` takes a `NotEq`: `:int > 4` is `:(int > 4)`; write
`(:int) > 4` for an unknown int above 4. A `:t` itself is not an operand: as
the reference tries `In` only where a declaration may start (a statement, a
tuple item, a bracketed argument, a parameter item, a function's body, a
`where` condition, the value after `:=`, `x: t =`, `:t =` or `set x =`, or the
type after another `:`), `x | :xs`, `:xs | :ys`, `1 + :int` and
`x < :int` are errors asking for parentheses, `x | (:xs)`, as the reference
gives a parse error there (measured). `:xs | x` is `:(xs | x)`, and
`(:xs) | x` the choice. The one exception is the statement `x = :t`, an
approved departure (above). A declaration is not an operand:
`1 | x := 2`, which the reference reads as `(1 | x) := 2`, is an error, as
there (its desugarer rejects that left side, `Bad LHS to :=`; likewise
`1 + x := 2`).

After `x: t` or `:t`, as in the reference's `Def`:

- `:=` is `=`: `:t := e` and `x: t := e` are the ascriptions `:t = e` and
  `x: t = e` (DSTY1/2, DSWILD2 desugar both alike), so `:int := 3` gives
  `3` and `x: int := (1, 2)` fails.
- A further `: u` is the reference's infix colon, `e1 : u`, which desugars
  to `e1 := :u`: `y: int : int` is `y := (:int |> int)`, and `:int : int`
  is `(:int) |> int`. A chain nests from the right, `y: t : u : w = e`
  being `y := ((e |> w) |> u) |> t`, the last type giving the value `:w`
  when no `=` follows. A colon after any other term is an error, as the
  reference's desugarer rejects it (`3 : int`, `Bad LHS to :=`).

**Functions.** As the reference's `Fun := Def {'=>' Fun}`, funl reads a
function wherever a declaration starts (a statement, a tuple item, a
parameter item, a bracketed group or argument, a function's body, the value
after `:=`) when a `=>` follows outside brackets before the statement ends
(`;` or a closing bracket) and before a `,`, unless a `where` with a list
condition came first, whose conditions take commas (after `where {c}` a
comma is the enclosing list's again). Everything from the declaration's
start to that `=>` is the parameter, a term matched against the argument:

- `x => e`, `(p) => e`, `x: int => x`, `_: int => 3`, `:t => e`
  (`(:t) => e`), `1 => 3`, `int[1] => 2`;
- `:int = 3 => 7`, `:int := 3 => 7`, `y: any = 3 => y`, `x = 1 => 2`,
  `:int : int => 7`;
- `1 | x => x`, which is `(1 | x) => x`, and `x: any = (y: int) => y`, which
  is `(x: any = (y: int)) => y`;
- `(x: int) where x > 0 => x` and `x where x > 0, x < 5 => 7`: the where is
  part of the parameter, as inside brackets, and its conditions never start
  a function at that `=>` (`(x: int) where (x > 0) => x`).

After brackets, `(p) => e` and `(p)<fx> => e` keep funl's meaning; effects
go only there, so `(x: int)<decides> where c => e` is an error (the
reference's tester stops with NotImplemented).

**Approved departure: effects on `=>`.** Verse's `=>` takes no effects: its
parser builds `Lam e1 e2` and the rewriter gives it `<succeeds>`, so
`f := ((x:int)<decides> => x+1)` stops the tester with NotImplemented;
Verse writes a function's effects on `function(p)<fx>{e}` or on a
definition `f(p)<fx> := e`. funl reads `(p)<fx> => e` as that function,
because funl has no `function(p){…}` syntax, and this is its only way to
write an anonymous function with effects (the catalog's `effectFunctionType`
passes two to `apply`).

A `=>` has no range, as in
Verse, whose parser builds `Lam e1 e2` from `Def '=>' Fun`: a `: t` after
the brackets is the infix colon on the parameter (`ds (e1 : e2) = defn e1
(Range e2)`), so `(x: int): int => x` has the parameter `x := (:int |> int)`,
which ignores the argument, and `f := ((x: int): int => x); f[3]` is stuck.
After effects a `: t` is an error, as `(x: int)<decides>: int => x` is in
the reference (NotImplemented). A range is declared in a definition (below).
Two forms start no function: `x := …` is a definition, whose value may be
one (the departure below), and `set` and `var` are never parameters.

**Definitions.** funl reads Verse's definition form as the reference's
rewriter does (`rewriteDef` in `parser/Language/Verse/Rewrite.hs`, then
`defn` in `FrontEnd/Desugar.hs`, DSFUN and DSTY). A name followed by a
bracketed group, `f(…)`, is a definition when, after its groups and their
effects, a `:=` or a `:` follows; otherwise `f(…)` is a call.

- `f(p) := e` is `f := (p => e)`, and `f(p)<fx> := e` is
  `f := ((p)<fx> => e)`: the group is the parameter, a term as for any
  function (`f(x: int, y: int)` takes a tuple, `f()` takes `()`, `f(3)`
  matches 3, and a bare name is an occurrence). The reference makes a
  definition's function open (`getLamSpecs` defaults to `O`) and a `=>`
  closed; nothing in its front end uses the difference, and funl's
  functions are all closed.
- `f(p)<fx>: t := e` is `f := ((p)<fx> => (e |> t))` (the rewriter's
  `lam p fx (rhs ofType t)`), the function with the declared range t: in
  the range `e |> t` is an `ascription` node, whose body is TOfTypeVR
  (below), and verify takes its calls by declaration. t is in the
  parameter's scope. `f := ((p)<fx> => (:t = e))` is the same core in the
  reference, and the same in funl: a function whose body is an ascription
  (through the names the body declares) has its range, whichever way it is
  written. An ascription elsewhere in a body's value (after statements, in
  an if's branches, bound to a name) is the same node, which a caller's
  verification skolemises (`docs/verify-machine.md`, "Skolemise").
  Matched against a value, as a parameter `g(f(x: int): int := 3) := …`
  is (MFUN's contract), its body is that ascription `e |> t`, which ignores
  the wrapped call's result.
- `f(p)(q) := e` is curried, `f := (p => (q => e))`, each group with the
  effects written after it (`f(p)<decides>(q)` puts `<decides>` on the
  outer function); a range applies to the innermost function.
- Further colons nest from the right, as for `x: t : u`: `f(p): t : u := e`
  has the range t and the body `(e |> u) |> t`. Only t is the declared
  range, whose rejection leaves the call stuck; `e |> u` inside is an
  ascription computed in the domain, so a value u rejects fails the call
  (`f(x: int): int : nat := x; f[0 - 3]` fails, as in the reference).
- `f(p): t = e` defines as `:=` does (the reference's `Def '=' Def` with an
  infix colon on the left is a definition); `f(p) = e`, with no colon, is
  an equation with a call.
- With no value the last type is the value `:t`: `f(p): t` is
  `f := (p => :t)`, with no range, and `f(p): t : u` is
  `f := (p => (:u |> t))`. Verify reads `:t` in the function's own body
  by running t, not by the reference's Skolemise, so it finds such a
  function stuck where the reference accepts it as a signature (a
  departure, (b) in `docs/verify-machine.md`, "Skolemise"); a caller's
  verification skolemises it.
- `f` is in scope in its body, as for `f := …`, so it may recurse.
- The definition is no exception to `Fun := Def {'=>' Fun}`: in
  `f(x: int) := (y: int) => y` the whole definition is the parameter, as in
  the reference, and `f` is not defined outside it.

Rejected, as the reference rejects them: `f[x] := e` (`Bad LHS to :=`), a
type with effects after it, `f(p): t<fx> := e` (NotImplemented), an
effect other than funl's function effects (`SpecError`), and two counts,
`<decides><succeeds>` (`SplitEffectError`).

**Approved departure: funl's effects on a definition.** They are those of
`(p)<fx> => e`, so a definition also takes `<iterates>` and the heap
effects, which the reference's `getLamSpecs` rejects (`SpecError`): the
approved effect extensions for functions cover the definition form too.

**Approved gaps: forms the reference reads and funl rejects.** Each is an
error in funl rather than given a meaning, to keep the parser small:

- `<open>`, `<closed>` and `<invariant>` on a definition (the reference
  runs them; funl's functions are all closed);
- a bracketed head, `(f)(x) := e`, `(f(x: int)) := e`,
  `(f(x: int)): int := e` or `(f(x: int): int) := e`, which the reference
  reads as the unbracketed definition (its `expToPat` sees through
  brackets);
- `(): int => 7`, whose parameter the reference reads as `() := :int` (the
  call then fails); `(x: int, y: int): int => 7` is rejected by both
  (NotImplemented);
- a built-in name as a head, `int(x: int) := …` or `tuple(x: any) := 5`,
  which the reference lets a program shadow (funl reserves the names, as
  for `int := …`).
  Measured: DF1 to DF37, DR1 to DR10, G1 to G17 in `src/machine.verse.test.ts`.

**Approved departure: `:=` around a function.** In the reference `=>` is looser
than `:=`, so `f := (x: int) => x + 1` is `(f := (x: int)) => x + 1`, a function
whose parameter is the term `f := x: int`, and `f` stays unbound (measured: a
later `f[2]` is stuck, while `f := ((x: int) => x + 1); f[2]` gives `3`). funl
reads `f := p => e` as `f := (p => e)`, so that a definition written with `=>`
needs no parentheses: the guide and the examples once wrote every definition
that way. They now use Verse's definition form, `f(p) := e`, except where the
`=>` spelling is the point (the guide's first function, `dup`). funl does so
for every parameter above (`f := x: int => x` is `f := (x: int => x)`), except
one with a `where` outside brackets, where the reference makes the whole
declaration the parameter: `x := 1 where (y: int) => y` and
`x := 1 where f := (y: int) => y` are errors asking for brackets. So are a
function as the value of `set x =` or `var x :=`, which the reference would
also make the parameter. Outside those cases the approved reading does give
some programs another meaning than the reference's: `x := 3 => x; 5` is
`x := (3 => x)` in funl, where the reference reads `(x := 3) => x` (both
give 5, but a later use of x is stuck in the reference). That is the extent
of the approved departure. A function's body extends through choices and
`where`; use braces or parentheses to include a sequence in it.

`set x = e` and `var x := e; body` take a declaration's value, as the
reference's `Var` does: `set x = 1 | 2 where c` sets `x` to
`((1 | 2) where c)`.

funl has no `/`, `..`, `->`, `<>`, `|||`, `not`, `and`, `or`, `&`, `is` or `@`,
whose places in the reference table are left free.

`where` follows the reference parser (`Def where Defs`, with
`Def := … ':=' (BraceInd | Def)`): it is looser than a choice and an
annotation, and the value of `:=` includes it, so `x := 1 | 2 where x > 1` is
`x := ((1 | 2) where x > 1)` and `x: int where c` is `(x: int) where c`. Its
right side is either a braced block alone or a list of statements separated by
commas (`where (KeyBlock | Defs)`). A list, in a parameter list or a tuple,
takes the items after it, while after a block a comma belongs to the
enclosing list: `(x: int where {x > 0}, y: int)` is two parameters, and
`(x: int where x > 0, y: int)` is one parameter whose condition declares
`y`. Another `where` may follow a block, applying to the whole:
`e where {c} where d` is `(e where {c}) where d`, in a parameter item too, and
`where {}` holds no condition. After a list, a later `where` belongs to its
last item. A lambda's body includes a `where` after it. `e1 where e2` lowers to
`exists $1 { $1 = e1; e2; $1 }`; matched against a value it is MWhere,
`w := (u ⇝ e1); e2; w`.

A parameter term follows Essential Verse's match rules for every form that
has one, whatever its parts: a choice is MChoice, `(u ⇝ 1) | (u ⇝ 2)`, a
sequence MSemi, an `if` MIf (the condition computed, the branch it takes
matched) and a `for` MFor. MFor is the core `for` with an input,
`u ⇝ for (t0) 'u1 => { 'u1 ⇝ t1 }`: each round matches a fresh unknown 'u1
against t1, u must be the tuple of those unknowns once t0 has no success left,
and the value is the tuple of the matches' values. A name as the body is MAll,
`u = all { t0; i }`. `one{e}` is the reference's
`if (x := e) then x else fail`, matched by MIf:
`if (exists x { x = e }) then { u = x; u } else { fail }`. Names, integers,
calls, operators, `check` and `all` are equations, `u = e`.

Every function's core pattern is a single name, as Essential Verse's
`λu. u ⇝ t`. A tuple parameter is MTup: `(x: int, y: any) => e` is
`('1: any) => exists x, y, x', y' { '1 = (x', y'); x = int[x']; y = any[y']; e }`,
the split first, then each item matched against its part. `x: any` and `:any`
are `x = any[x']` and `'2 = any['1]`, like any other type, and `x := e` is MDef,
`x = ('u1 ⇝ e)`: for an `e` computed, `x = { 'u1 = e; 'u1 }`. Last comes
MFun's `p := (u ⇝ at)`: a new name bound to the parameter's value, as the
reference's lambda binds it, though nothing uses it, here `'2 = (x, y)`; a
parameter whose value already has a name of its own, like `(:int)`'s
`'2 = int['1]`, adds nothing. `type{t}` is Essential Verse's
`function(x := t){x}`: `('u1: any) => exists 'u2, 'u3 { 'u3 = ('u2 = ('u1 ⇝ t)); 'u2 }`,
and as a contract it calls the wrapped function on `'u3` and requires the
result to equal `'u2`. A function term matched against a value `f` is MFun's
wrapper, `λu. p := (u ⇝ at); q := f[p]; q ⇝ bt`: `p` is named as in the plain
function, and `f` is called on it.

Where a term is matched matters for `:t`, as the reference's `DRContext` says.
In a domain (a parameter, a `type{t}`'s term) `u ⇝ :t` applies `t`, `t[u]`
(MColon2). In a range (a function type's `bt`, and a function's own body,
which MFun matches against its result `q`, with the function's effect fx) it
is the assertion `q |><fx> t` (Mcolon1), the core's `ofType`, printed so in
the Core view, with `<succeeds>` left out. Outside a verification the
assertion runs as the call `t[q]`, as the rewriter's `reduceOfType` does.
Every plain function's body is written as that match, as the reference's
matchFun does: a term whose rule is an equation is `'u1 = e; 'u1`, a tuple is
MTup on the result, an `if` matches each branch, and so on. In a plain
function's range a function term is its lambda (MFun with blob MTop); in a
function type's range it wraps, as in a domain. So the body of
`(x: any) => (:int, :int)` ends, after the parameter's matches, with MTup on a
new `'u1`: `'u1 = ('u2, 'u4); 'u3 = 'u2 |> int; 'u5 = 'u4 |> int; ('u3, 'u5)`.

A declared range, `f(p)<fx>: t := e`, is the reference's body `e |> t`
(TOfType), which matched in the range is `y := e; check<succeeds>{ t[y] }`
(TOfTypeVR: the rewriter running verified code, as funl's run compares to
it): `'u1 = e; check<succeeds> { t['u1] }`, with `e` computed as an
expression (matched in the domain) and `t` named before the check when it is
not an atom. What reads the
argument's shape (verify's grid and path conditions, the display of a
function value) puts the split back into a pattern (`parameterPattern`).

### Statements as terms

Essential Verse turns the whole program into a term and reduces `matchTop t`,
`{u. u ⇝ t}` with u new, in a domain and with the blob MTop (a function term is
its lambda there, not a contract); every statement of a block and every
computed part (a call's callee and argument, a definition's value, a check's
body) is `matchTop` of a new unknown again. Matching a term against a new
unknown is computing it, for every rule but MUnif: `t1 = t2` is `(u ⇝ t1) =
(u ⇝ t2)`, both sides matched against the same input, left first. So funl
writes only equations as matches, and only those whose match differs from
computing them, where a side uses its input otherwise than to equal its
value: a tuple (MTup binds the input to a tuple of new
parts before the items are matched), `:t` (t is applied to the input itself),
a `for` with a body that is not a name (MFor), another equation, and those
reached through a sequence's last statement, the branches of a choice or an
`if`, a `where`'s left side and a definition's value. With the left side a
name, or computed (its match against a new input gives that input), the
right side is matched against it:

```text
x = ((x,),)    →   exists 'u1 { 'u1 = (x ⇝ ((x,),)); x = 'u1 }
```

where `x ⇝ ((x,),)` is MTup on x: `x = ('u2,); 'u3 = ('u2 ⇝ (x,)); ('u3,)`.
x is a tuple of one new part before that part meets x, so `x = ((x,),); x[0]
= 9` fails, as in the rewriter, where computing the tuple first left the
equation blocked on x, and the program stuck. Otherwise (a `:t` on the left)
both sides are matched against a new `'u1`. A tuple, of integers or not,
matches by MTup. An equation reached on the right side is split, as the
rewriter's Norm2 (`v = (e1 = e2)` is `v = e1; v = e2`): `x = (a = b)` is `x =
(x ⇝ a); x = (x ⇝ b)`, the two parts meeting x and not each other (an outer x,
rigid in a search, then waits in both, where comparing the parts would fail).
The value is handed on to it as the rewriter does (`meetsIn` in the parser):
through a block's last statement (Norm1), the branches of a choice and an
`if`, an `exists` or `var` body, and a definition, `x = (k := e)` being `x =
k; x ⇝ e` (MDef, then Norm2). The same holds wherever an equation is matched
against an input u (a parameter, a function body's tail against q, a
`where`): a left side whose rule is an equation is `u = t1`, and u is then
the value (Norm4); and the `u = e` of a part whose rule is an equation is
split too, `v = u; v = e`, so `((y: any,) = 3) => 5` fails on an unknown
argument, as in the rewriter. A term with a rule of its own (a tuple, a
`where`, a type) is matched by that rule there, not split by its core's shape.
At MTop a function term leaves its input alone, its value being the lambda
(MFun with blob MTop), and `()` is MTup with no items: the input must be `()`,
and the value is `()`. Measured Y0 to Y7, Z12 to Z21, and NR1 to NP12
in `src/machine.verse.test.ts`.

**Approved departure: equations are written as matches only where it
matters.** Essential Verse matches every equation, `(u ⇝ t1) = (u ⇝ t2)` with
a new u. funl keeps two shortcuts, each giving the match's results: an
equation whose sides do not use their input is the plain equation
(`usesInput`); and a left side whose match against a new input gives that
input is computed, and the right side matched against its value
(`valueIsInput`). (A third, matching a tuple of integers as the equation with
it, was dropped: such a tuple is MTup like any other.) Why:
the Core view stays readable and the step counts small; every program
measured agrees (`src/machine.verse.test.ts`). The literal match costs: the
first fork of the "Constrained sum" example comes at step 55 instead of 25.

**Ascriptions.** `(:t) = e` and `(x: t) = e` are not equations in Essential
Verse but definitions (DSTY1/2, DSWILD2): `e |> t` and `x := e |> t`, with the
effect `<succeeds>` (the rewriter ignores the one written). As the rewriter
runs verified code, an ascription matched in a domain is TOfTypeVD, `y := e;
check<succeeds>{ t[y] }; y |> t`, and in a range TOfTypeVR, the same without
the last assertion, inside an `ascription` node with the function's effect,
which a caller's verification skolemises (TOfTypeXR); either way its input is
not used. Measured C6, E11, E13,
N6, N7, W5, Y90, Z5 to Z8, AS1 to AS6.
`x := e` is MDef, `x = (u ⇝ e)` with u new: e computed, as before. Measured: `src/machine.verse.test.ts`, S1 to S26, T1 to T13.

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
`(y) => 1`, gets a message suggesting `y: any`.

**Approved departure: an unbound name is an error.** Essential Verse takes a
name declared nowhere as an unknown constant, a skolem (`initialBlk` in
reduction/Red.hs), so `1 | (x := 2); x`, whose last `x` is declared only in
the choice's right branch, gives `(x, x)` there. funl rejects the program:
the check catches a misspelt name, and the guide relies on it.

An operator's compound operands are named by steps before it, `8 - (3 * y; 3)`
becoming `$1 = (3 * y; 3); 8 - $1`, and the operator
waits until every step naming one of its operands, nested operators' steps
included, has no work left (`Equal.operand`, `waits` on the arithmetic or
comparison node). This is Essential Verse's reading: there an operator is a
primitive applied to the tuple of its operands, whose statements stay inside
the argument (`intSub$[u0 = intMul$[<3, u1>]; <8, 3>]`), and a primitive
reduces only when its argument is a value. So `y: any; 2 = 8 - (3 * y; 3)` is
stuck rather than failed. A call names its operands too but does not wait
for its argument: the rewriter's beta takes an argument with statements in it.
⚠ Not approved, not modelled: the rewriter does wait for statements in a call's
callee (`y: any; 99 = (3 * y, 2)[1]` is stuck there; funl fails). A syntactically valid program can still fail, suspend, or exhaust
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
