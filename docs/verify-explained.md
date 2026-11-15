# How the authors' verify works, by example

This page walks small programs through the verifier in the authors' rewriter
([augustss/verse-semantics][repo] @ `d0eabab`), to prepare step 6 (see
[domains.md](domains.md)). Each example is one of their tests from
`tests/verify.versetest`, with its expected verdict, the same program in funl,
and what funl says of it. The page was written when funl's verify was the
analysis of step 4; the "funl today" notes were measured again once verify
ran on the Machine as the authors' does
([verify-machine.md](verify-machine.md)), and say what changed. Examples 1–6 are traced by hand
from the rules in `reduction/Red.hs`; examples 7 and 8 give the expected
verdict and the test's own comment, because their mechanism could not be
traced. The funl verdicts were measured, and so were the authors': their
tester, built in Docker, runs the 204 tests of `verify.versetest`. It gets
176 as expected; 25 that the file expects to fail are accepted, among them
Guard11 and HO13 below. So the file states the authors' intent, which the
public rewriter does not fully reach.

Every test marks its functions `<closed>`. That is Verse's marker for a
closed (not extensible) function, not an effect, and it plays no part here.

## The idea in one paragraph

To check a function, verify calls it once on an argument it knows nothing
about, and runs the body. Whenever the body asks a question about that
argument ("is it greater than 0?"), verify cannot answer, so it splits the
run in two: one copy assumes yes, the other assumes no. Each copy carries
its list of assumptions. A copy whose assumptions contradict each other
describes no real argument, so it is thrown away. Every copy left must end
with what the function's effect promises. If every copy does, every real
argument does, because every real argument follows exactly one copy.

Three words for this:

- **Skolem:** the unknown argument, an unknown constant. Not a logic
  variable: nothing may bind it, verify may only make assumptions about it.
- **Path condition:** the list of assumptions a copy carries.
- **Unsatisfiable (unsat):** a path condition no value meets, such as
  `x > 5` and `x ≤ 3`. The solver decides this.

## The setup

For each function `f(x:int)<fx> := body` defined outside a verify, the
rewriter generates (MFUN, `matchFun`, `Red.hs` 1638-1643; a function defined
inside a verify gets none, 1634-1636):

```
verify(u) { u matches (x:int); check<fx>{ body } }
```

`u` is the skolem. The domain match comes first and is outside the check: a
copy where `u` is not an int is not a call of `f`, so it is not a violation.
The body runs inside `check<fx>`, so in each copy the body must give what
`fx` allows. With no effect written, Verse means `<succeeds>`: exactly one
result (`FrontEnd/Expr.hs` 376-377). funl does the same: every function term
with no count written is `<succeeds>`, and verified. The fourth effect,
`<iterates>`, allows any number of results.

The copies come from two rules:

- **A comparison on a skolem** (`reduceVerifyOpGV`, 1876-1904), like `u > 0`,
  splits into: one copy per precondition violated (`u` is not an int), which
  is _stuck_; one copy assuming `not(u > 0)`, where the comparison fails; and
  one copy assuming `u > 0` and the preconditions, where it succeeds.
- **An equation on a skolem** (`reduceVarEq`, 1227-1238), like `u = 3`,
  splits into a copy assuming `u = 3` and one assuming `u ≠ 3`, where it
  fails.

After each step, a copy whose assumptions are unsat is discharged (`VUnsat`,
1801-1802). A copy that ends with a value passes (`VVal`). There is no
explicit "fail" verdict: a copy is rejected by getting stuck. An operation
outside its domain becomes an `error{}` term with no rule, and a `check` that
sees the wrong number of results has no rule either. A test's verdict is
"fail" when the program cannot reduce to a value (`tester/Main.hs` 549-560).
Waiting forever on an unbound variable is stuck too. Running forever is not:
the program simply never finishes, and it is not rejected (example 6).

## 1. Both sides of an `if` (T16, T39: pass)

```
f(x:int,y:int)<closed> := if (x > 0) then { 1 } else { 2 }      # T16
```

- The domain match first splits `u` into a pair `(x, y)`, against a copy
  where it is not a pair. That copy fails outside the check, so it is not a
  call. It then assumes `isInt(x)` and `isInt(y)`.
- `x > 0` splits three ways:
  - `not(isInt(x))`: stuck, but it contradicts the domain, so unsat and
    discharged.
  - `not(x > 0)`: the condition fails, so the `if` takes `else`, which
    gives `2`. One result.
  - `x > 0`: the `if` takes `then`, which gives `1`. One result.
- Both remaining copies give one result: `<succeeds>` holds. **Pass.**

T39, `if (0 <= x) then { 1 } else { 2 }`, goes the same way.

**funl today:** proved, both. The machine mode splits on the comparison as
traced above, and each world returns once. (The analysis of step 4 passed
them too, without facts: the `if` absorbs its condition's failure.)

## 2. A comparison implied by earlier ones (ours: should pass)

The authors have no test of this form; it is the gap step 6 starts from.

```
g := (x: int)<succeeds> => if (x > 5) then { x > 3; x } else { 0 }
```

- `x > 5` splits. The `else` copy gives `0`: fine.
- The `then` copy carries `x > 5` and reaches `x > 3`, which splits again:
  - `x > 3`: gives `x`. One result.
  - `not(x > 3)`, that is `x ≤ 3`, would fail inside `<succeeds>`: a
    violation, unless the copy is unsat. Its path condition is `x > 5` and
    `x ≤ 3`.

The solver turns each comparison into a _difference constraint_, a bound
on the difference of two values, and draws it as a weighted edge
(`Core/Solver.hs` 695-705): `a ≤ b` is an edge `a → b` of weight 0, and
`a < b` an edge `a → b` of weight -1. Each literal is a vertex of its own,
tied to the literal `0` by a pair of edges that fix its value:

| Fact         | Edges                      |
| ------------ | -------------------------- |
| `x > 5`      | `5 → x`, -1                |
| `not(x > 3)` | `x → 3`, 0                 |
| literal `5`  | `0 → 5`, -5 and `5 → 0`, 5 |
| literal `3`  | `0 → 3`, -3 and `3 → 0`, 3 |

Read an edge `a → b` of weight `w` as "`a - b ≤ w`". Following a cycle adds
up its edges' bounds, and the values cancel out: the cycle
`5 → x → 3 → 0 → 5` weighs `-1 + 0 + 3 - 5 = -3`, so the facts together say
`0 ≤ -3`. A cycle of negative weight means no `x` satisfies them, and
Bellman–Ford finds such cycles. The copy is discharged, and `g` passes.

**funl today:** proved. The machine mode asks before it splits: in the
world that assumed `x > 5` the facts entail `x > 3`, so there is no second
split and no copy to discharge. (When this page was written the analysis
gave a false "may fail" here; step 6a fixed it there by keeping `x > 5` as a
fact inside `then`.)

## 3. A comparison on a value of unknown type (Rec2, T47: fail)

```
sum(n:any)<closed>:int := if (0 < n) then { n + sum(n-1) } else { 0 }   # Rec2
```

The test's comment is "can't compare any". `0 < n` splits into three copies,
and one is `not(isInt(n))`: stuck, as an `error{}`. Nothing in the domain
(`any`) contradicts it, so the copy stays. **Fail.** The copy mirrors a real
run: at run time too, a comparison on a value that is not an int is stuck
(`Red.hs` 1341).

T47, `foo(n:any)<closed>:int := if (0 < n) then { n } else { n }`, fails for
the same reason, though less cleanly: its `else` copy also returns `n`,
which the range `:int` may reject. The test file groups it under "Unfold-If
is UNSOUND; instead use Fork-If". That the third, stuck copy is what rejects
it is our reading.

**funl today:** T47's funl version,
`f := (n: any)<succeeds> => if (0 < n) then { n } else { n }`, is reported:
"declared <succeeds>, but this function may get stuck: < only accepts
integers", when `n` is not an integer, e.g. `f[()]`. A call `f[(1, 2)]`
does not fail in funl: the comparison waits for an int forever, and the run
is stuck. The machine mode has a world for it, and "stuck" is a verdict of
its own, where the authors reject the function like any other. (The
analysis is silent here: its statement covers runs that finish.)

## 4. A question about an unknown that is not the argument (T43 pass, T44 fail)

```
f(x:int)<closed> := {y:any; if (x > 1) then { y = 1 } else { y = 2 }; y}   # T43
f(x:int)<closed> := {y:any; if (y > 1) then { y = 1 } else { y = 2 }; y}   # T44
```

`y` is a logic variable, not a skolem. In T43 the comparison is about `x`,
the skolem, so it splits as in example 1, and each copy binds `y`: pass. In
T44 the comparison is about `y`, which is unbound, and nothing binds it
before the comparison needs it. No rule applies: the copy is stuck, here by
waiting rather than as an `error{}`. **Fail.**

This is why splitting is only done on _ground_ values: values fully known
except for skolems. A comparison on a variable waits for it to be bound, at
run time and in verify alike.

**funl today:** T43 is proved. T44 is reported, "may get stuck: > needs two
known integer operands", at `y > 1`, and its run is stuck. (The analysis
gives no diagnostic for T44.)

## 5. Equalities (T49 fail, T50 pass)

```
ex_flex2rigid1(x:int)<closed> := { x = 3 }                      # T49
ex_flex2rigid2(x:int where x=3)<closed> := { x = 3 }            # T50
```

In T49, `x = 3` splits: the `x = 3` copy succeeds, and the `x ≠ 3` copy
fails inside `<succeeds>`. **Fail.** Verify may not bind `x` to `3`: `x`
stands for every argument, and most of them are not `3`.

In T50 the domain `where x=3` splits first: its `x ≠ 3` copy fails outside
the check, so it is not a call, and the other copy carries `x = 3`. In the
body, the `x ≠ 3` copy is then unsat and discharged. **Pass.**

Equalities are the other half of the solver: union-find groups the values
assumed equal, and `x ≠ 3` is unsat when `x` and `3` are in the same group
(`checkNeg`, `Core/Solver.hs` 209-213).

**funl today:** T49 gets its diagnostic, correctly. funl has no `where`, but
a user type expresses the same domain:

```
three := ((n: any) => { n = 3; n });
f := (x: three)<succeeds> => { x = 3 }
```

This is proved: the parameter's match runs outside the check, the world
where it succeeds assumes `x = 3`, and the body's equation holds there.
(Before step 6b the analysis gave a false "may fail": the domain gave `x`
the shape int and forgot that it equals 3.)

## 6. Recursion through a declared range (Rec1, Rec0a: pass)

```
sum(n:int)<closed>:int := if (n < 1) then { 0 } else { n + sum(n-1) }     # Rec1
```

The `:int` after the parameters is a _range_: what the function promises to
return. The body is the assertion `body |> int`. Inside a verify, a call to
`sum` is inlined, and the assertion it reaches is not run: it is replaced by
a fresh skolem `sk`, with `z = int[sk]` placed at the top of the verify,
outside every check (`Skolemise`, `Red.hs` 1771-1789 and 1817-1820), so the
body does not run. The copy where `sk` is not an int fails there and
vanishes, which is how "assumed to be an int" is implemented. Any
ascription a callee's value comes from is taken the same way (`:int = e` at
the end of a block, in an if's branches). Outside a verify, the range is
checked by running the body (1787-1788).

`sum(n-1)` is `check<succeeds>{sum[n-1]}` (`Desugar.hs` 76-82). In the
`else` copy:

- `n - 1` gives a fresh skolem `r1` with `r1 = n - 1` (the rule is named
  `VUnaryOp-`, despite the name). The solver adds that `r1` is an int,
  because `-` gives ints (`Solver.hs` 575-592).
- The domain check `isInt[r1]` splits; its failing copy would violate
  `check<succeeds>`, but it is unsat. `sum[r1]` then gives the int skolem
  `sk`, without running `sum` again.
- `n + sk` gives a fresh int `r2`, and the range check `int[r2]` succeeds.

Each copy gives one result. **Pass.** The range acts as the induction
hypothesis: assuming each recursive call keeps the promise, the body keeps
it too. Nothing infers an invariant.

```
f(n:int)<closed>:int := f[n]                                     # Rec0a
```

This loops forever, and verify accepts it: the call is assumed to return an
int. The authors check _partial correctness_: if a call returns, it returns
what was promised. Termination is not checked.

**funl today:** Rec1 is proved with its range: the recursive call is taken
by the declaration as traced above. Without one, where the authors'
rewriter inlines the call and never ends, the verdict is inconclusive: a
recursive call is taken by its declared count and range only, and nothing
else stands for it. (For a while the analysis supplied the kind of the
result, an integer, from its fixpoint; that was funl's own addition, and
verify no longer uses the analysis.) Rec0a is the same: proved with `: int`,
inconclusive without.

## 7. Opaque or transparent (Guard10, Guard11 fail; Guard11b pass)

```
f(x:int)<closed>:int := x;  y := f[y]        # Guard10
f(x:int)<closed>:int := 3;  y := f[y]        # Guard11
f(x:int)<closed>     := 3;  y := f[y]        # Guard11b
```

Each defines `y` from a call on `y` itself. In Guard10 the result is the
argument, so `y` is never known: the domain check `isInt[y]` waits, and the
program is stuck. Fail. In Guard11b, `f` has no range, so the test calls it
transparent: the body's `3` binds `y`, and the domain check then passes.

Guard11's body also returns `3`, yet the test expects fail. Its comment:
"y=f[y] is still stuck, because f is opaque, just like Guard10, so this
should be rejected despite the fact that the actual result, 3, is
independent of x". Their rewriter accepts Guard11 all the same. In
`Red.hs` a range hides a body only inside a verify, and this call is at top
level, so it reduces like Guard11b. The expected verdict is the authors'
intent, which the public rewriter does not implement.

Our reading of these tests: a range is a choice. It gives modular
verification (callers rely only on the promise, as in example 6), at the
price of what the body could have shown. This is the trade 6c faces.

**funl today:** funl has ranges now (`f(x: int)<succeeds>: int := …`), and
reads them as the public rewriter does, not as the test file intends: a
range hides a body only inside a verification. Guard11's and Guard11b's
programs (`f(x: int)<succeeds>: int := 3; y := f[y]; y`, and the same
without `: int`) run to `3` with no diagnostic. Guard10's is stuck when
run, also with no diagnostic: `f` itself is proved, and nothing verifies a
call at top level that passes an unknown.

## 8. A function argument (HO13: fail)

```
gg(x:nat)<closed> := 1;
foo(f(g(:int)<closed>:int)<closed>:int)<closed>:int := { f(gg) }
```

`foo` takes `f`, a function whose own argument `g` must be a function from
int to int. `foo` passes `gg`, which accepts only naturals. `f` is free to
call `gg` with `-1`, where `gg`'s domain check fails, so `gg` does not
satisfy `(:int) => :int`. **Fail.** The test's comment: "should be rejected
because f may apply gg to an negative number". The direction matters: a
function type needs the passed function to accept at least the whole
declared domain. Their rewriter accepts HO13 all the same, against the
test's expectation.

**funl today:** the core of this is caught. Matching `gg` against
`type{(:int)<succeeds> => :int}` gives "declared <succeeds>, but a function
of this type may fail (no example found)", when the argument is below 0,
because `gg`'s `nat` check fails there. (No example: a function type is
not run on its own.)

## Summary

| Test                 | Authors                 | funl today                          | funl when this was written |
| -------------------- | ----------------------- | ----------------------------------- | -------------------------- |
| T16, T39             | pass                    | proved                              | pass                       |
| ours (example 2)     | pass                    | proved                              | false diagnostic           |
| Rec2, T47            | fail                    | stuck                               | silent, run stuck          |
| T43                  | pass                    | proved                              | pass                       |
| T44                  | fail                    | stuck                               | silent, run stuck          |
| T49                  | fail                    | violated                            | fail                       |
| T50 (as a user type) | pass                    | proved                              | false diagnostic           |
| Rec1                 | pass                    | proved with `:t`, else inconclusive | pass                       |
| Rec0a                | pass                    | proved with `:t`, else inconclusive | pass                       |
| Guard10/11/11b       | f/f/p (rewriter: f/p/p) | no diagnostic (see above)           | no ranges                  |
| HO13                 | fail (rewriter: pass)   | violated, at the type               | fail                       |

What the traces showed for step 6, and what became of it:

- **The false diagnostics were few and precise.** They came from facts lost
  at comparisons (example 2) and at domains (example 5). Steps 6a and 6b
  closed them in the analysis; the machine mode has neither problem, since
  an assumption holds everywhere in its world.
- **Recursion is not the hard part for counts.** funl's fixpoint already
  handled it. For the authors, a range also hides the body from callers and
  makes verify terminate on recursion. The machine mode does both: a call
  to a function with a declared range (and a count other than
  `<iterates>`) is taken by its declaration, and a recursive call with no
  range makes the verdict inconclusive instead of looping.
- **A stuck run is a violation for the authors.** When this page was
  written funl was silent on T44, Rec2 and T47. The machine mode reports
  them as "may get stuck", a verdict apart from "may violate", for both of
  their kinds: an operation given the wrong kind of value (Rec2, T47) and
  a wait on a variable nothing binds (T44). A world stuck in the
  parameter's type is reported the same way, against the function, as the
  authors reject it; a type that declares its effect and range answers for
  itself.

The full comparison, 68 rows under the analysis, the machine mode and the
authors' tester, is in [verify-machine.md](verify-machine.md).

[repo]: https://github.com/augustss/verse-semantics
