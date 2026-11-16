# Roadmap

## Where funl stands

funl implements most of the Verse Calculus (ICFP'23, [paper](https://simon.peytonjones.org/verse-calculus/)) and follows
Essential Verse, the authors' calculus and rewriter, where the two differ: calls
`f[x]` and `f(x)`, `check<fx>`, matching for parameters and `x: t`, function
types as contracts, and verify as a mode of the Machine. VC Appendix F's
references and vars are funl's own extension of the rewriter, which has none.
[feature-map.md](feature-map.md) compares funl with both, construct by
construct, and lists the largest gaps; [departures.md](departures.md) lists the
approved departures; [verify.md](verify.md) describes verify.

This page lists what is open.

## Recursive `<iterates>` functions

A recursive call to an `<iterates>` function is never taken by its declaration
(`iteratesRefusal` in `src/declaration.ts`), so the guide's generators in
Part I (`range`, `from`, `append`) are inconclusive. The authors' rewriter
does not define this case either: its Skolemise rule has
`Iterates -> error "reduceOfType:Iterates"` ("Not sure, probably impossible"),
so any rule here is funl's own.

Proposed rule: when the caller is the `<iterates>` function itself and no
search counts the call's results between the call and the function's results
(no check or `f(x)`, `one`, `all`, `for`, `if` condition), take the call as
`<decides>` is taken: no result, or one unknown result its range holds of.
This is sound because the function claims no count and each result runs
through the rest of the body on its own (state already gives the world up).
With a count in the way, it stays refused. Keep the rule that recursion needs
a range: with `: int` declared, `range` and `from` would be proved; `append`
has no list type, so it stays inconclusive unless the range requirement is
dropped for `<iterates>` (an unconstrained result, on which any computation
waits). Then update Part I's captions and snippets, Part III's recursion
section, and add an aside that the rule is funl's.

_Why it is sound, read coinductively._ An `<iterates>` function denotes a
possibly infinite stream of results (`from[n]` gives n, n+1, … forever).
"Every result is in the range" is a safety property of the stream, a greatest
fixed point, so it can be proved coinductively: assume it at the recursive
call, check the results the body gives directly, and the cycle closes, as in
the subtyping algorithm for recursive types (Pierce, _Types and Programming
Languages_, ch. 21: a goal met again in the assumption set is proved). The one
result skolem then stands for "any element of the stream", not for "the one
result". The induction that justifies taking recursive calls by their
declaration ([verify.md](verify.md)) also covers it, indexed by the steps until
a given result appears rather than until the run ends, but the coinductive
reading fits a generator that never ends. For `<succeeds>` and `<decides>` the
two readings justify the same rule and accept the same programs (both take
partial correctness, so `f(n: int)<succeeds>: int := f(n)` is proved, while
`f(n: any) := f(n)`, with no range, is inconclusive); nothing changes there.

It also explains the boundary of the rule. A count over the stream is not a
safety property: "all the results" of `from` never ends, and "at least one
result" is liveness. Coinduction proves neither, so a call whose results a
search counts stays refused.

_Further: productivity._ A recursive call guarded by a choice that offers a
result first, as in `n | from[n + 1]`, gives its next result after finitely
many steps. A guardedness check could prove liveness claims such as
"`one { from[1] }` succeeds". Research, not part of the rule above.

## References inside a verification

A reference operation inside a verification abandons its world, so the verdict
is inconclusive, and heap effects are parsed but not checked. A proposed design
is in [verify.md](verify.md#open-questions-and-known-limits).

## Other differences not yet decided

These differ from Essential Verse and have no decision yet
([departures.md](departures.md)):

- **A skolem applied as a function that is not a type.** The authors'
  rewriter gives a fresh skolem as the result (`VSkolApply`); funl's verify
  does not model the call, so `f(t: any, x: any)<decides> := t[x]` is
  inconclusive. A call to a type is taken as `<decides>` (approved,
  [departures.md](departures.md#type-is-a-built-in-type)).

## Remaining sugar

Verse sugar that funl does not parse: ranges `a..b`, `set x += 1`, and options
(`?t` as a 0-or-1 tuple, and `e?`). Each lowers to existing core and can be
added on its own. Other syntax gaps are listed in
[feature-map.md](feature-map.md).
