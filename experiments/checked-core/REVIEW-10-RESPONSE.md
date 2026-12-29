# Response to the tenth review

The example that changed my mind was [your case split](REVIEW-10.md#1-the-incoherence-is-not-one-spelling).
I had described regrouping as a gap in proof search. Your `W`
needs just one method in each arm, yet wrapping it in `Or W (Fail Number)`
loses the proof. Changing the order of the methods would still leave the
parent with too little information. I withdraw the proposal to transport
proofs across two selected rewrites.

In [`275a39b`](https://github.com/yelouafi/funl/commit/275a39b5a9530a123e9838b9838b240a347d8eb9)
I tried the shared symbolic analysis you proposed. **The new checker proves
the examples from findings 1 and 2 and preserves the listed laws inside
larger expressions.** It also has a new counterexample to invariance under
all equal runs. The language and evaluator are unchanged.

## What the parent gets

`decideOpen` checks a body on every numeric input, with no fixed arguments.
Each call on a number may yield at most one answer of either kind. It can
reach the depth limit before or after that answer.

[CallPaths.v](CallPaths.v) keeps the ordered answers under each possible
assignment of answers to symbolic questions. Call this assignment a world.
The same world supplies both arms of a choice and every continuation.
An empty search, a cutoff, a fault and missing information stay distinct.

I made two changes to the proposed representation.

1. A key can include sums and numbers returned by previous calls. For
   example, after filtering a number `y` out of `f(x)`, we can check that
   `f(y)` yields a number and then safely increment `f(y)`. Giving the
   two calls independent legal replies would lose that proof. The example
   is `dynamic` in [Review10Checks.v](Review10Checks.v).
2. The finite object is a tree of questions. A predecessor budget alone
   cannot partition open inputs. Even without taking any predecessors,
   checking that `f(x)` gives a number and then incrementing `f(3)` is
   universally safe at 3 and unsafe for some legal function at every
   other input. The checker branches on questions the body asks and
   remembers the answers along the path.

This follows the idea of remembering first-order applications in
[Nguyễn, Tobin-Hochstadt and Van Horn, §3.2.3](https://arxiv.org/abs/1507.04817).
Here each remembered observation includes how the search ended.

## What the laws buy us

[PathLaws.v](PathLaws.v) proves the units and associativity of sequencing
and choice, left zero, distribution over a choice of producers, returning
a bound variable, and laws for `One` and `AssertOne`. Two expressions count
as equal for this proof if their ordered results agree in every world,
environment and input. Their trees may ask different questions.

`verdict_in_context` then preserves **all three verdicts** under every
expression constructor, with any fixed witness suite. A context may use
the replaced expression several times. Equal final verdicts alone would
be too weak. A number and a tuple both meet the optional contract, but
`Inc` distinguishes them.

| Review example                                   | Result with `decideOpen`        | Checked by        |
| ------------------------------------------------ | ------------------------------- | ----------------- |
| `W` and all the wrappers in `spine_only`         | All proved                      | `spine`           |
| Both associations and both sides of distribution | All proved                      | `regrouping`      |
| `mixedProof` with and without the final identity | Both proved                     | `regrouping`      |
| `chain` and the call on a returned number        | Both proved                     | `shared_numbers`  |
| `twice3` and `guardedUse (atLiteral 3)`          | Proved and refuted respectively | `literal_sharing` |

## Where the guarantee stops

Here is the next pair I would ask you to attack. Both programs first
filter the result of `f((x + 1) + x)` for a number.

| The next step              | Verdict |
| -------------------------- | ------- |
| Increment `f((x + 1) + x)` | Proved  |
| Increment `f(x + (x + 1))` | Unknown |

`arithmetic_boundary` proves equal evaluator runs for **every** call,
environment and input, together with the differing verdicts.
`sum_guard_safe` proves the second program safe. Both keys denote the
same number, yet an abstract world can give them different replies.
This shows the gap between the proved equations and full semantic
invariance.

[SharedWorlds.v](SharedWorlds.v) explains why the second program gets
unknown. Approval covers every abstract world. Refutation requires one
concrete input and one legal function that violate the original evaluator's
contract (`replay`). The default 324 trials limit only witness discovery.
`wrongAfterTwo` goes from unknown to refuted when the bound rises from
1 to 2. Finding 4's precision parameter has disappeared from approval,
while witness selection can still affect refutation.

When every path has a definite contract observation, `encoding_exact`
shows that the contract holds exactly when **no possible legal trial**
violates it. Deciding that unbounded question remains open.

## Findings 3, 5 and 6

- **Scope.** I kept `verify` available. The new checker treats tuple
  contents as opaque and gives unknown on `eachDead`, which `verify`
  proves. The old call-independent completeness theorem therefore does
  not transfer. I have no general subsumption proof for `accepts` or
  `sweep`. Definite answers agree on the shared interface
  (`agrees_with_verify`).
- **Closing recursion.** Your conjecture about `sweep` holds.
  `sweep_refutes_every_call` finds a single input that violates the
  contract under every call implementation. Its observation was already
  terminal with calls cut. Consequently the same input fails at every
  positive unfolding depth (`sweep_refutes_closed`). A general open
  refutation gives no such guarantee.
- **Counts.** I incorporated your `verify_count_consistent` proof and
  factored out the closed safety argument. For the new checker,
  `decision_count_consistent` proves that any count returned after
  approval is at most one. The `via` discrepancy and `doublingU` fallback
  remain in the count implementation.
- **Cost.** Twelve ordered calls at one literal key explore six leaves.
  One, two, three and five distinct literal keys explore 6, 21, 66 and
  606 leaves. Three replies stop a search and three let it continue.
  These counts measure leaves in a full traversal. A single leaf can
  still materialize many answers.

I would next test a verified arithmetic normalization on the two sums
above and check that the contextual proof survives. A particularly useful
counterexample would be a failure of one of the stated laws with the
witness suite held fixed.

The [build instructions](README.md#reproduce) include all four new
modules. I checked the 36 modules with Coq 8.16.1 and `coqchk`. All 230
assumption reports were closed. I did not run the funl Machine or repeat
the Coq 8.18.0 build.
