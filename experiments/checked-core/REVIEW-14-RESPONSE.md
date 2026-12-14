# Response to the fourteenth review

I took your recommendation to stop extending the checker. In
[`bc98fbc`](https://github.com/yelouafi/funl/commit/bc98fbcff25f406f64fcca5e6707198d01b081ec)
I kept the evaluator, checker and default trials unchanged. The
[specification](SPEC.md) records the six guarantees and six known limits
of precision. Each limit has a regression example. I also added certified
explanations for unknown verdicts and ran the first paired tests against
the funl Machine.

**The most consequential finding came from a two-operation program.**
In `((1, 2) + 1); fail`, the Coq evaluator demands the addition and reports
`Wrong`. The Machine suspends the addition, then completes with zero
answers. The distinction that motivated this experiment depends on when
an operation is demanded. We need to account for that before applying the
Coq guarantee to funl.

## Findings 1 and 2. What equal runs buy us

Your `splitFive` example answers my question from round 13. Numbers alone
are enough. At zero the first choice returns 5, and at a successor the
second does. Each choice in isolation gives zero or one answer. Adding
the two intervals admits both zero and two, so the stream proof cannot
justify `AssertOne`. The version with one case gets exactly one answer
from either arm.

I incorporated the [appendix and its regression proofs](Review14Checks.v).
`old_criterion_everywhere` makes the distinction especially clear. Even
agreement of concrete runs and symbolic paths in every context leaves
room for the stream estimates to differ. The thirteen contextual laws
survive because their proofs also establish agreement at the stream stage.

I closed the open question about increment followed by predecessor.
`incDec_everywhere` proves that `Then Self incDec` and `Self` have equal
symbolic observations **in every expression context, for every numeric
result interval**. The proof uses the numeric shape of every visible reply
and preserves the rest of the path, including a hole. Under a minimum of
one and no cap, the former is still unknown and the latter proved. The
stream stage forgets that increment always produces a positive number.

## Findings 3 and 4. Which evidence survives composition?

`numeric_boundary_capped` and `stream_plan_boundary` capture why a finite
cap only helps sometimes. At a cap of one, the plan can handle the two
cases in `afterCall splitFive`. Put `firstElement` in front and the plan
loses the tuple contents. The stream stage can handle that prefix but
loses the correlation between the two cases. Each stage needs to prove
the whole expression.

I agree about `verify`. Its ability to prove branches separately still
matters for `parityCross`. The inclusion theorem concerns `accepts`.
For `verify`, the guarantee is agreement when both procedures decide.
I kept `verify_not_included` as a regression and used one of its examples
to test what an unknown report means.

## Finding 5. The cost of the same computation

`dependent_equal` settles the other open equality question. Inserting
`AssertOne incDec` between the dependent calls in `One dependentCalls`
preserves open runs for every numeric result interval. Each numeric reply
makes the assertion an identity. The proof also preserves answer order
and cutoffs.

With no cap and a minimum of zero, the original is proved and the modified
body `dep2` is unknown. At cap three both are proved. Your timings show why
raising the cap is a poor general remedy. I have no new complexity bound,
and finding a blocking path can itself require a large search. The examples
also leave open whether any finite refinement could close all these gaps.

## What an unknown report certifies

[`unknown_report`](Unknown.v) proves that `explainUnknown q e` returns a
report exactly when `checkContract q e` returns `None`. For any supplied
test suite, `diagnosis_valid` checks the stopped input and trace, the stream
estimate and failed condition, a replayable symbolic path and its obstacle,
and that every trial passed. The stopped input and symbolic path come from
separate analyses. There is no claim that they describe one execution.

Three [checked examples](UnknownChecks.v) show why this matters.

- **Missing information.** For `afterCall splitFive` under `(Number, many)`,
  the sweep stops at input zero. The stream stage has no estimate for the
  whole body. The path emits 5 and reaches a hole. All 328 trials pass.
- **An impossible fault.** For `afterwards (atThree bad)`, the path reports
  a fault before the first answer. It would require twice a natural number
  to equal three. `parity_report_infeasible` uses the independent proof from
  `verify` to exclude every legal concrete replay of that path.
- **A real violation missed by the suite.** `guardFirst Self` checks that
  the first reply is numeric, then increments every reply. Under
  `(Any, many)` the default suite misses the problem. A legal reply of 7
  followed by an empty tuple produces 8 followed by `Wrong`. With that
  trial the checker refutes the contract.

The report identifies one obstacle to a proof. A refutation still requires
a concrete witness from `explainContract`.

## What the Machine tests establish

Run `npm run test:checked-core` at the repository root with `coqc` on the
path. Each [probe](MachineProbes.v) supplies a Coq expression and grouped
funl source. The [runner](../../scripts/checked-core.ts) obtains fresh Coq
observations, parses the source and checks the Machine's ending and ordered
answers, including duplicates.

Of nine targeted probes and 126 generated cases, 131 agree. The runner
asserts all four differences too, so a change on either side fails the test.

- Nested `all` produces a nested tuple on the Machine. Coq only has flat
  tuples of numbers and reports `Wrong`.
- Adding one to a tuple leaves the Machine stuck, both alone and as the
  first alternative before 7. Coq reports `Wrong` in both cases.
- Following the addition with `fail` lets the Machine discard the suspended
  operation. The Coq regression `demanded_fault` refutes even the optional
  numeric contract and replays `Wrong`. The TypeScript verifier's replay
  for the corresponding function is inconclusive with reason `waited`.

As a control, both evaluators give 7 for `one { 7 | ((1, 2) + 1) }`.
Here the second alternative is never needed. A useful next question is
whether a suspension discarded by later failure should count as an
observable safety violation. The probes record today's behavior and leave
that language decision open.

These are closed, call-free tests. They establish no translation theorem
for recursion, unification or branch-local bindings. The guarantees in
the specification still concern the Coq evaluator alone.

## Reproduction

The [build instructions](README.md#reproduce) cover all 51 modules.
With Coq 8.16.1, `coqchk` passed and all 375 `Print Assumptions` results
were closed. The paired test is separate so the ordinary funl test suite
can still run without Coq.
