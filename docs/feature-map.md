# Feature map: funl vs the Verse Calculus

This compares funl with the Verse Calculus paper (VC, ICFP'23,
`verse/verse-icfp23.pdf`), and then with the parts of Verse described in the
lecture notes and slides that VC does not cover.

Legend: ✅ as in the paper · ≈ same results, different mechanism ·
⚠ deliberate departure · ✗ missing

## 1. Core calculus (VC Fig. 1)

| VC construct                           | funl                | Notes                                                                                   |
| -------------------------------------- | ------------------- | --------------------------------------------------------------------------------------- |
| Values: integers, tuples, `λx.e`, vars | ✅                  | Integers are arbitrary precision. A lambda takes one parameter or a tuple pattern.      |
| `∃x. e`                                | ✅ `exists x { … }` |                                                                                         |
| `v = e` (left side a value)            | ✅                  | A general `e1 = e2` names its left side first, as VC's desugaring does.                 |
| `eq; e`                                | ✅                  |                                                                                         |
| `e1 \| e2` (choice)                    | ✅                  | Ordered, duplicates kept.                                                               |
| `fail`                                 | ✅                  |                                                                                         |
| `v1 v2` (application)                  | ✅                  | Applying a tuple indexes it; an unknown index forks over the positions (app-tup).       |
| Primops `add`, `gt`                    | ✅ and more         | Also `-`, `*`, `<`, `<=`, `>=`. All wait on unknowns; none solve backwards (nor in VC). |
| `one{e}`, `all{e}`                     | ✅                  | Outer variables are rigid inside (§2.5, §6.2).                                          |
| Program is `one{e}`                    | ⚠                   | funl returns every answer of the top level; VC takes the first.                         |
| ANF: `v1 v2`, atom operands            | ✅                  | `f(1+2)` names `1+2` with a fresh `$` variable, left to right, as VC desugars it.       |

## 2. Desugarings (VC Fig. 1, Fig. 2, §2.8)

| Sugar                                                | funl                | Notes                                                                                                                   |
| ---------------------------------------------------- | ------------------- | ----------------------------------------------------------------------------------------------------------------------- |
| `x := e1; e2`                                        | ✅                  |                                                                                                                         |
| `∃x y z. e`                                          | ✅ `exists x, y`    |                                                                                                                         |
| Tuple-pattern lambda                                 | ✅                  | Also nested patterns and `()`.                                                                                          |
| `if (∃xs. e1) then e2 else e3` into `one` and thunks | ≈ its own construct | Same results; kept primitive so the debugger shows Holds/Fails and the decision. Condition variables scope over `then`. |
| `for(e1) do e2` into `split` (App. F)                | ≈ its own construct | Successes one at a time, each body before the next. `map`, not `flatMap`: a multi-valued body multiplies tuples.        |
| Definitions `f(x) := e`                              | ✗                   | Write `f := x => …`.                                                                                                    |
| Library (`head`, `map`, `filter`, … Fig. 2)          | ✗ no prelude        | Writable in funl; some catalog examples do.                                                                             |

## 3. Rules and strategy (VC §3, §4)

| Topic                                 | VC                              | funl                                                                                                                                                                                |
| ------------------------------------- | ------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Rule order                            | Any order; confluent            | ⚠ A deterministic machine, leftmost first.                                                                                                                                          |
| Normalizing strategy                  | Conjectured for fair strategies | ⚠ Not normalizing: `loop[()]; fail` runs out of budget (example 50). See README, What the scheduler cannot find.                                                                    |
| Fork order (`choose`, the CX context) | Syntactic choice-free analysis  | ≈ A barrier before a fork, plus the check ahead: later fork-free work is tried on a scratch copy, so a fork that fails in every alternative is cut at once.                         |
| Unifying lambdas (§4.1.1)             | Stuck                           | ✅ Function with function waits. ⚠ Function with integer or tuple fails, where VC is stuck; this keeps failure independent of order. Programs VC calls well-behaved are unaffected. |
| Recursion (§4.1.2)                    | Allowed; skew confluence        | ✅ Through the bound variable.                                                                                                                                                      |
| Failure, stuck, divergence            | Distinct                        | ✅ Distinct, plus an exhausted step budget, and an error when a `check` gets the wrong number of results.                                                                           |

## 4. Extensions the paper sketches

| Paper                                       | funl                                                                                                                                                                                                                                                                                                    |
| ------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| §5.2 labeled choice, sorted results         | ✗                                                                                                                                                                                                                                                                                                       |
| §5.3 `split`, generalizing `one` and `all`  | ≈ not a construct, but choice, `all` and `for` thread the store as `split` does.                                                                                                                                                                                                                        |
| App. F references: `alloc`, `read`, `write` | ✅ Transactional: failure discards writes, `one` and `if` commit the winner's heap. ✅ Alternatives take turns with the heap, each running on the last success's, and `all` keeps its last success's heap. ✅ `for` runs each body before its condition's next success, as the `split` desugaring does. |
| §7 types as partial identity functions      | ✅ `int`, `tuple`, and any function that returns its argument or fails. As in Essential Verse, `int` and `tuple` return an unknown argument at once and only their check waits.                                                                                                                         |

## 5. Verse beyond VC (slides, lecture notes)

| Verse feature                                              | funl                                                                                                                                                                                                                                                                                                                                                                                  |
| ---------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `x: t` declarations, typed parameters                      | ✅ as Essential Verse's `x := :t`, binding the type's result. Parameters are terms matched against the argument (names, tuples, `x: t`, `:t`, `x := e`, integers). Binders scope over their whole block, as in Essential Verse. ⚠ Inside an operator they need parentheses.                                                                                                           |
| `var` and `set`                                            | ✅ on references. ⚠ No `var x:int`, no `set x += 1`; a var cannot be passed by reference.                                                                                                                                                                                                                                                                                             |
| Static types and effects                                   | ≈ shapes and counts are inferred and shown (below); count effects are checked by verify as diagnostics, every function's (none written is `<succeeds>`, as in Verse): the Machine run on an unknown argument; a function it cannot decide is inconclusive (verify-machine.md). Heap effects are parsed, not checked. ⚠ Nothing is rejected before a run.                              |
| Function types `type{(:int) => :int}`, `type{t}`, `:t`     | ✅ as Essential Verse's MFUN: matching a function against a function term wraps it in a contract that checks each call's argument and result. Effects on function types are assumed by verify and checked where a known function meets them. ≈ Verify runs the Machine on skolems, as the authors' rewriter does; the departures are listed in verify-machine.md.                     |
| Inferred shapes and counts (layers a and b, shown only)    | ✅ our design, not from the references: shapes are unions of `int`, tuples, functions and references; counts are ranges (`fails`, `decides`, `succeeds`, `iterates`, `1..∞`). Shown for the Core view's highlighted node. ⚠ Not enforced, and follows evaluation order rather than suspension.                                                                                        |
| Calls `f[x]` and `f(x)`, `check<fx>`                       | ✅ as Essential Verse: `f[x]` is the plain call; `f(x)` is `check<succeeds>{f[x]}`, collecting the results like `all` and erroring unless there is exactly one. `check<succeeds/decides/fails/iterates>{e}` too. ⚠ Checked at run time only; `alloc`, `read` and `write` are not wrapped.                                                                                             |
| Failure contexts, `<decides>` on functions, `?`            | ✅ `(p)<succeeds/decides/fails/iterates> => e`, checked by verify for an unknown argument; a function with no count is `<succeeds>`, as in Verse. A finding names the step that failed, the arguments it happens on and an example call. A stuck run is a verdict of its own. ⚠ Only closures the program's run makes are verified, violations do not stop a run, and `?` is missing. |
| `for (x : xs)`                                             | ✗ declare an index instead.                                                                                                                                                                                                                                                                                                                                                           |
| Lenient evaluation                                         | ≈ suspension gives much of it; arguments are not thunks.                                                                                                                                                                                                                                                                                                                              |
| Strings, booleans, arrays, maps, classes, `a..b`, division | ✗                                                                                                                                                                                                                                                                                                                                                                                     |

## 6. funl only

Most of these serve the debugger:

- Step trace with source highlighting, and a Core view that maps source ranges onto the desugared program.
- Branch and search trees, call labels such as `fact[2] › for #1`, and a References table for each branch.
- Commit events for `if` and `for` that explain the decision.
- The check ahead of a fork, which lets `append` run backwards.
- Arithmetic and comparisons beyond `add` and `gt`.

## Largest gaps

Ranked by what each would teach about the semantics:

1. **Top-level `one` vs all answers.** A small difference from VC's program rule that is easy to miss; a toggle would show it.
2. **Fairness.** funl is not normalizing. A fair-scheduler option would show the trade-off of §3.7.
3. **References inside a verification.** Declared effects are checked by running the Machine on an unknown argument, but a reference operation there makes the verdict inconclusive (verify-machine.md, stage 4).
