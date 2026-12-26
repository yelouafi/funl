# Rules whose equations wait

This is the next step after [first-order recursion](FIRST-ORDER.md). It
answers the owner's decisions on [Review 29](REVIEW-29.md), and it
starts from funl source instead of terms written by hand in Coq.

```text
ap(x: any, y: any, z: any) :=
  (x = (); y = z) | (exists a,t,r { x = (a,t); z = (a,r); ap[t,y,r] });
```

An author adds the directions this relation is used in:

```text
+tuple +tuple -tuple by 0 succeeds
-tuple -tuple +tuple by 2 iterates
```

The first line takes two tuples and gives one. It recurses on argument
0 and has exactly one answer. The second one takes the result apart and
can have any number of answers. The checker approves both, for tuples
of every length. A tuple is a flat list of natural numbers, written as
nested pairs, `(1,(2,()))`. A direction with one place more than the
parameters also describes the result, which comes last. Otherwise the
value of the relation is not promised, and a program that reads it is
refused.

## What approval means

[RuleSound.v](RuleSound.v) proves `promises_kept`, with no axiom. Take
an approved library, a direction it offers and any arguments of the
right kinds. Then

- the run ends, and it never faults, reaches the limit of the evaluator or leaves an
  equation waiting,
- it has as many answers as the direction declares: `succeeds` is
  exactly one, `decides` at most one and `iterates` any number,
- every place of every answer is known, with its declared kind and size.

[RuleRuns.v](RuleRuns.v) adds that an answer keeps the arguments it was
given (`arguments_kept`, for every rule) and that a larger budget changes
nothing (`budget_irrelevant`, for a relation whose directions all pass and
whose earlier definitions keep theirs, with a budget above the measure). The evaluator
never sees the promises (`declarations_erased`).

These theorems are about the evaluator of [RuleCore.v](RuleCore.v). There
is no proof about the translator or the Machine. They are compared by
[running programs](#compared-with-the-machine).

## The five decisions of Review 29

**1. Equations wait.** In the recursive case above, `z = (a,r)` comes
before `r` is known when joining. The evaluator parks it, and runs it
once the call has given `r`. When splitting it runs at once, and
`x = (a,t)` waits instead. Calls and choices are never moved, so the
order of answers is the order of the source. The evaluator decides by
looking at which variables are known, never at a direction. The checker
knows which variables are known too, so it parks the same equations.

**2. Counts.** `reverse` without its base case never answers. It is
refused with `succeeds`, and approved with `decides`. To count, the
checker has to see that `x = ()` and `x = (a,t)` exclude each other. At
a choice it looks at the variables tested on either side and judges the
choice once for the empty case (or zero) and once for the other. It
judges the work after the choice together with each branch.

**3. A known value at an output is a test.** For each declared direction
the checker tries the body again with some of the outputs known, and
offers the versions that pass. `succeeds` becomes `decides` there. So
`x = rev[x]` tests for a palindrome. The translator adds the result of a
function as a last argument, compared after the body has run, since the
Machine compares the two sides of `5 = f[x]` after the call. (Before a
choice, the Machine also tries the pending comparison and can skip the
choice. The model leaves that out, so it can refuse a program that ends
on the Machine.) A
known argument of a relation, as in `ap[x,y,z]`, is there from the
start, on the Machine and in Coq, and it can prune the search. The owner
approved "call, then compare" as the meaning. For an argument both
readings agree on every program of the
[random comparison](#compared-with-the-machine). There is no theorem
that says so in general.

**4. "Shorter" crosses an equation.** An equation between two known
values leaves both with everything known about either. The four
spellings of Review 29 are approved.

**5. One measure.** `interleave`, which exchanges its two inputs, is
still refused.

## A helper can promise a shorter result

```text
sel(x: any, rest: any) := exists a,t {
  x = (a,t); ((rest = t; a) | exists q { rest = (a,q); sel[t,q] }) };
perm(x: any) := (x = (); ()) | exists rest,a { a = sel[x,rest]; (a, perm[rest]) };

sel:  +tuple -tuple< -number by 0 iterates
perm: +tuple -tuple by 0 iterates
```

The call `perm[rest]` is accepted because `sel` promises, with `<`, that
`rest` is shorter than `x`. The checker verifies the claim inside `sel`.
Without it `perm` is refused.

In Coq a fact about a value has a kind, a form (empty, full or any) and
an optional distance `k` below the measure, meaning `size + k <= n`. An
output can promise any of these. The size of a number is the number
itself. No equation makes a number smaller yet, so recursion on `n - 1`
isn't available.

## Try it

From the root of the repository, with Coq 8.18.0:

```sh
proofdir=$(mktemp -d)
cp experiments/checked-core/FirstOrder*.v experiments/checked-core/Rule*.v "$proofdir/"
(
  set -e
  cd "$proofdir"
  for m in Core Checker Frames Sound Depth Bindings
  do
    coqc "FirstOrder$m.v"
  done
  for m in Core Checker Sound Runs Examples
  do
    coqc "Rule$m.v"
  done
)
node scripts/checked-rules.ts > "$proofdir/RuleProbes.v"
(cd "$proofdir" && coqc RuleProbes.v)
(cd "$proofdir" && coqchk -bytecode-compiler yes -silent RuleRuns RuleExamples RuleProbes)
node scripts/checked-rules-fuzz.ts "$proofdir" 1 1500
```

[RuleExamples.v](RuleExamples.v) has the programs written directly in
Coq, including the refused ones.

## Compared with the Machine

- [checked-rules.ts](../../scripts/checked-rules.ts) translates 17 funl
  programs. Coq must approve 12 and refuse 5. For the approved ones,
  3,208 complete Machine runs become equalities in Coq, with answers in
  order.
- [checked-rules-fuzz.ts](../../scripts/checked-rules-fuzz.ts) writes
  random relations and functions with calls to themselves and to
  `append`, in several directions. Coq says which ones it approves. The
  Machine must complete on those with the same answers in the same
  order, and passing a known output must give what a call followed by a
  comparison gives. Seeds 1 and 2 with 1,500 programs and seeds 3 to 5
  with 2,000 gave 686 approved programs, 27,816 runs and 5,100 answers,
  with no difference. Only 58 of the approved programs run backwards.

[The translator](../../scripts/rules/translate.ts) starts from the output
of funl's parser. It substitutes local names that equal another one and
drops a pair that nobody reads. No theorem covers it. It covers
natural numbers, empty tuples and pairs, equations, `+`, `x > 0`, choice,
`fail` and calls to the definitions of the program with parameters of type `any`. It
refuses everything else with a message.

## Boundaries

- An equation waits until one side is known. The Machine also unifies
  two tuples that are known in part. A program that needs this is
  refused.
- A call never waits. Its known arguments must fit a direction, and an
  unknown variable cannot appear twice among them.
- An equation between a number and a tuple only fails at run time, but
  the checker refuses it.
- The refusals have no explanation yet, and some are surprising. A
  branch `(t = (); a) | last[t]` isn't seen as one answer, because the
  checker doesn't know that `last[()]` fails. Writing that `t` is a pair
  before the call is enough. A test inside a helper doesn't separate two
  branches either.
- A known result of a function can't guide the calls in its body. So
  append written as a function, with `(a, ap[t,y])` as its value, is only
  approved forwards. The Machine can also run it backwards.
- `if`, `one`, `all`, `for`, function values, references, subtraction,
  comparisons other than with zero and negative numbers are missing.
