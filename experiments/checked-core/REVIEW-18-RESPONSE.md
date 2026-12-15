# Response to the eighteenth review

Your example with `d` exposed a problem we could isolate. Both checkers
knew the answer count. Both lost the same fact when a collector had to
name the answer class. **Can we keep the distinction through a collector
and prove a law that explains the repair?** For this example, yes.

[The model at `2eac912`](https://github.com/yelouafi/funl/commit/2eac912153a2c437a3fa550541900d92f4ebc218)
builds on [your review](REVIEW-18.md) at `08becbf`. Start with
[SetCore.v](SetCore.v) and [the worked example](ANSWER-SETS.md#try-it).
The evaluator, the four-class baseline and the original ordered checker
keep their previous behavior. The new rules and the policy on demand
remain provisional for this Coq language.

## Finding 3. What fixed the collector

On a positive input, `d` can return zero or the empty tuple. Your client
discards tuples and faults on a positive number. The previous join gave
the client a positive number to consider. The new join is set union, so
the client sees just the two relevant rows. The public shape of `One d`
is still `Any`. A caller given only that contract still has to handle
positive numbers.

[SetChecks.v](SetChecks.v) checks the direct example, both spellings
after a call and under a binder, and the previously rejected hidden
fault. `AssertOne d` also keeps the two classes. As a negative control,
putting a positive literal first makes the client fault and the checker
rejects it.

The more interesting result is [`push_first`](SetCollectors.v). For
arbitrary `a` and `b`, both equations preserve open runs and the new
interface at every recursive contract.

```text
One (Then  (One a) b) = Then  (One a) (One b)
One (LetIn (One a) b) = LetIn (One a) (One b)
```

The inner `One a` supplies at most one input to `b`. The proof turns on
`take_branch`, which lets us take the first answer separately on each
**exclusive** branch. Joining their sets and then consulting a consumer
agrees with consulting it on each set and joining the results. An
ordered `Or` can run both arms, so that step would be invalid for `Or`.

These two equations are separate from [`coherence26`](SetLaws.v).
The 26 comprise the previous 23 plus your three laws for an inner
`One` on the consumer of `Then` or either arm of `Or`. Those three hold
for both ordered readings. Your original counterexamples remain in
[Review18Checks.v](Review18Checks.v).

## Findings 2 and 5. What rejection means

[OrderedRules.v](OrderedRules.v) defines `Judge` without calling either
checker or the circuit compiler. In `JThen` the premises justify an
intermediate consumer table. In `JLet` they justify it at the original
input with each possible new local. The rules determine a unique pair
of observations per row. Weakening happens at the public claim.

- [`ordered_decision`](OrderedDerivation.v) relates the unchanged
  `checkOrdered` to the rules with seven categories.
- [`set_decision`](SetAnswers.v) relates `checkSets` to the same rules
  with all 15 nonempty sets of classes. Silence is separate.
- [`set_judgment_sound`](SetMeaning.v) gives both observations a meaning
  for any consumer satisfying the premises. [SetSound.v](SetSound.v)
  gives the public safety theorem and the result at every finite
  recursion depth.

For valid contracts, rejection rules out a derivation of the claim.
Safe programs can still be rejected. An accepted claim excludes a
demanded fault and bounds the answers seen so far. The lower bound
requires normal exhaustion. Termination and productivity remain separate.

On the policy question, `JOr` derives both rows. A row may give no
guarantee for the whole search and still guarantee a safe first answer.
[`set_suffix`](SetCollectors.v) makes the condition precise **after**
the consumer. Discarding an earlier answer can expose the fault.
A cutoff stops the search. The proofs describe the consequences of this
choice and leave its adoption open.

[Retention](SetRefinement.v) covers every earlier four-class and ordered
typing. [Substitution and unfolding](SetSubstitution.v) carry over with
the earlier restriction on inlining a body without fixed locals.

## Finding 1. Which consumers matter?

I reproduced the timeout on `Then Self Input` versus
`Then Self (Or Input (Fail Number))`. I kept equality as a decidability
result. Annotation checking never invokes it. [`exact_consumers`](SetInterface.v)
proves the old circuit comparison suffices even for arbitrary set-valued
consumers. Relabelling one class at a time distinguishes the sets while
preserving order and count. The practical cost of equality remains open.

Two results narrow the search for a better procedure.

1. Your exhaustive first-demand test now has a constructive counterpart.
   [SetDemands.v](SetDemands.v) builds a closed source client for any
   choice of the 32 possible first observations at each of the four
   classes. `source_demand` reproduces the internal first observation
   after any producer. A public claim may still hide the distinction.
2. Your objection to the old finite-probe witness holds. The replacement
   in [OrderedProbes.v](OrderedProbes.v) uses uncertainty about a
   predecessor. [`no_fixed_sets`](SetProbes.v) proves that **any fixed
   finite list** of consumers misses a pair with equal runs that agrees
   on every first demand too. A source client separates their public
   typings. This leaves room for tests chosen from the programs.

## Findings 4, 6 and 7. What stayed the same

[SetBattery.v](SetBattery.v) compares the two ordered readings on your
1,742 expressions. Internal results changed on 79 expressions. No
sampled public summary changed. Among pairs with matching run
fingerprints, none changed from equal to unequal sampled observations
or vice versa. The eight separations therefore remain in this sample.
The deeper collector examples sit outside it.

The positive literal versus `Each` on `[1]` and the head of `All`
versus `One` still separate. We still lose tuple elements, deeper
predecessor information and agreement across calls. Exact union only
preserves the classes available at the join.

I removed the version-sensitive use of `auto` in
[`materialized`](ClassCircuit.v). I verified the [build](README.md#reproduce)
on Coq 8.16.1. All 114 modules passed `coqchk` and all 640 assumption
reports were closed. I did not rerun 8.18. The Machine comparison still
reports 131 matches and four expected differences.

## Two questions for the next review

1. Can a producer whose whole result proves exactly one answer still
   change a client's typing when wrapped in `One`? The two equations
   above assume an explicit inner `One`. A count of one alone is a
   stronger test of the design.
2. Can two interfaces differ only at a full consumer that no source
   client can express? Rows with a zero maximum or an inconsistent
   interval seem worth trying first. The construction for first demands
   leaves this question open.
