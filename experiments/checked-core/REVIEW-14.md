# Fourteenth review, of the model at b5b76f5

A check of [REVIEW-13-RESPONSE.md](REVIEW-13-RESPONSE.md), of the new
modules [StreamBounds.v](StreamBounds.v),
[StreamInclusion.v](StreamInclusion.v),
[PrefixCoverage.v](PrefixCoverage.v) and
[Review13Checks.v](Review13Checks.v), and of the changes to
[ContractCheck.v](ContractCheck.v) and [ContractLaws.v](ContractLaws.v).
The language is still held fixed. The question is unchanged: is the core
sound, and do expressions that run identically get the same verdict?
[REVIEW.md](REVIEW.md) to [REVIEW-13.md](REVIEW-13.md) cover the earlier
models.

This review ends with a recommendation to stop extending the checker.
The reasons are in "Where the core stands".

Every Coq claim below that is not already in the model is a `Lemma`,
`Theorem` or `Example` in the appendix, compiled against the forty-seven
model modules.

## Verified

- The forty-seven modules and the appendices of REVIEW-8, REVIEW-9,
  REVIEW-10 and REVIEW-12 compile under Coq 8.16.1. `coqchk -silent` passes
  on each. All 370 `Print Assumptions` report `Closed under the global
  context`: 344 in the modules and 26 in the appendices. There is no
  `Admitted` and no axiom.
- **The appendix of REVIEW-13 fails at one item, as intended.**
  `unbounded_regression` asserted `None` for bodies that are now proved.
  The other items compile unchanged. `r13_flips` records the change. No
  definite result was lost.
- The modules also compile under Coq 8.18.0. The appendix below was
  compiled under 8.18.0 only.

## What holds

- **The unbounded tail is closed.** `Self`, `Or Self Self`,
  `Then Self Inc` and the other bodies of REVIEW-13 are proved under
  unbounded contracts. `self_approved` covers `Self` for every shape and
  interval.
- **`accepts` is subsumed, by a theorem.** `stream_includes`:
  `accepts Number q e = true -> streamProof q e = true`, for every
  contract, with no other hypothesis. For a numeric input with no fixed
  arguments, `accepts` can be retired.
- **The guarantee theorem has thirteen fields.** Two are new:
  `includes_intervals` (the inclusion above, stated for `checkContract`)
  and `includes_prefix` (every definite verdict of the checker of
  REVIEW-13 is kept). Nine are unchanged. `unknown_exact` and
  `covered_exact` gained the conjunct `streamProof q e = false`, which is
  the correct statement for a stronger checker.
- **The thirteen laws still hold for the whole procedure**, in every
  context (`contextual_laws`).
- **The new stage is an abstract interpretation.** It is the interval
  analysis of `accepts` over the same domain, written so that the
  consumer of a `Then` is passed to the producer, with one more element
  for an arm that gives nothing. `One`, `All` and `AssertOne` reset the
  consumer and multiply afterwards. `Cases` takes the hull of its arms. It
  is not a recogniser of spellings.
- **It only proves.** A refutation still comes from the sweep or from a
  test (`refuter`).
- **No unsoundness was found.** `transfer_sound` and `stream_obligation`
  are general and closed. The probes in `refuter` agree with the count
  probes of REVIEW-13.
- **The response is candid.** It reports its own new pair with equal runs
  and different verdicts (`new_boundary`), strengthens `equivalentFor` so
  that the general rewrite theorem stays true, and shows with
  `no_accepts_selector` why it did not put `accepts` in front.
- **Several rewrites outside the thirteen laws are exact in the new
  stage**: `LetIn Self (Then (Var 0) Inc)` and `Then Self Inc`, a call
  with a zero added, `Then Self (Cases s Input Input)` and `Self`, and
  `merged` and `separate` (`cps_examples`, on five contracts).

## Findings

### 1. The author's question: yes, with numbers only

The response asks for a pair "using only numeric values, with no tuple
operations, where the old symbolic observations and concrete runs agree
but the new verdicts differ".

```coq
splitFive := Or (Cases s (Lit (Num 5)) N) (Cases s N (Lit (Num 5)))
plainFive := Cases s (Lit (Num 5)) (Lit (Num 5))
```

Each gives 5 on every number. `splitFive` gives it from the first choice
at zero and from the second otherwise.

- The two have equal runs and equal symbolic observations, for every
  contract and inside every context (`old_criterion_everywhere`).
- Under `(Number, many)`, `Then Self (AssertOne splitFive)` is unknown and
  `Then Self (AssertOne plainFive)` is proved.
- Under `(Number, B 1 None)`, `Then splitFive Self` is unknown and
  `Then plainFive Self` is proved (`numeric_boundary`).

The interval stage sees two cases that each give "zero or one" answer and
adds them to "at most two". It does not know that exactly one arm fires.
This is the limit of an interval domain, and it has nothing to do with
tuples.

### 2. Increment and predecessor, again

Under `(Number, B 1 None)`, `Then incDec Self` and `Then Self incDec` are
unknown and `Self` is proved. Under `(Number, many)`,
`Then Self (AssertOne incDec)` is unknown and `Then Self incDec` is proved.
The runs are equal under every legal call (`incDec_boundary`,
`incDec_after`).

### 3. The stages do not compose

- With a cap, the plan proves the bodies of finding 1
  (`numeric_boundary_capped`). So the pair of finding 1 disagrees only
  under an unbounded contract.
- Put a tuple step in front. Under `(Number, optional)`,
  `Then firstElement (Then Self (AssertOne splitFive))` is unknown and the
  form with `plainFive` is proved, with equal runs
  (`stream_plan_boundary`, `viaTuple_runs`). The stream stage would prove
  the part that the plan cannot see, and the plan would prove the part
  that the stream stage cannot count. No stage proves the whole.

This is the property of a sequence of methods that REVIEW-10 described.
Each stage proves a body or passes it on entire. A fact found by one
stage does not reach the next.

### 4. `verify` is not subsumed

`parityCross` and `afterwards (atThree bad)` are proved by `verify` and
unknown here. `A` and `E` of REVIEW-12 are still unknown against proved
(`verify_not_included`). The response claims agreement only.

### 5. Cost

Measured here with `vm_compute` under Coq 8.18.0, single runs.

- **The blow-up of REVIEW-13 is gone where the stream stage proves.**
  `One (Then Self (Then Inc Self))` at caps 3, 4, 5, 50 and none: 0.003 s
  for the five together. 200 nested cases and then `Self`: 0.002 s. The
  chain of 9 calls: under 0.001 s.
- **It remains where the stream stage does not prove.** Insert
  `AssertOne incDec` after the first call. The body takes 0.12 s at cap 3,
  1.2 s at cap 4 and 20 s at cap 5.
- **The same body has a verdict cliff.** With no cap it is unknown at
  once, and `One (Then Self (Then Inc Self))` is proved
  (`dependent_variant`). That the two have equal runs is believed and not
  proved here.

## Where the core stands

### What the checker is

`checkContract` is four methods in sequence. Each is sound. Each is
incomplete in a different way.

| Stage  | Knows                                      | Does not know                           |
| ------ | ------------------------------------------ | --------------------------------------- |
| Sweep  | Exact arithmetic on representative inputs  | Anything once a call is demanded        |
| Stream | Counts and shapes of a reply of any length | Which arm of a case was taken           |
| Plan   | Paths, shared calls, linear keys           | Replies beyond a window, tuple contents |
| Tests  | A real counterexample                      | It can only refute                      |

### What is true of it

For a numeric input and no fixed arguments, by `contract_guarantees`:

1. A definite answer is exact. Proved means safe at every depth.
2. A refutation comes with a test that fails.
3. Bodies with equal open runs never get opposite definite answers, and a
   refutation transfers between them.
4. Thirteen laws preserve all three verdicts in every context.
5. A body that demands no call is always decided.
6. Everything that `accepts` approved is proved.

This is a real result. Item 4 is the property that the TypeScript
verifier and the first Coq checkers lacked, and it survived four
extensions of the checker.

### What is not true of it

Equal runs do not give equal verdicts. The known boundaries between
proved and unknown are now six.

| Boundary                                      | First shown              |
| --------------------------------------------- | ------------------------ |
| Call arguments equal only by an earlier test  | REVIEW-12, `A`, `E`      |
| An arithmetic fact needed after a call        | REVIEW-13                |
| The length of a tuple through `All`           | response, `new_boundary` |
| Two cases on one number                       | finding 1                |
| Increment and predecessor under a lower bound | finding 2                |
| Proofs that only `verify` has                 | finding 4                |

### Why to stop here

Rounds 11 to 14 each closed the boundary of the round before and exposed
another. That is the expected course. Exact precision is not available in
general (it is believed undecidable once recursion is closed, and that is
not proved here), and for open bodies each stage is a different finite
abstraction. A reduced product of the stream and the
plan would close findings 1 to 3 where the plan's window is finite. A
finer shape for numbers would close findings 1 and 2 and then meet parity
and sums. That no finite refinement closes the list is argued here and
not proved.

The lesson of REVIEW-7 was that a verifier is predictable when its
rejections can be explained, and that exact precision is not required
for that. The checker has that property now, if the six boundaries are
written down. One more stage would add precision and one more boundary.

### What to do in its place

1. **Write the specification.** The six items above, the scope, and the
   six boundaries, each with a one-line cause and an example from the
   review appendices as a regression test.
2. **Explain an unknown.** Report which stage stopped: an inconclusive
   sweep, an interval too wide, a path that fails or a hole, or tests
   that all pass. `unknown_exact` already holds that information.
3. **Test against the Machine.** Every result of fourteen rounds is about
   the Coq model. No program has been run on both the model and the funl
   Machine. This is the largest gap that remains, and the checker cannot
   close it.

These are recommendations. The decision is the author's and the user's.

## Still open from the earlier reviews

- Tuple inputs and fixed arguments are outside `checkContract`. `verify`
  remains for them.
- Progress has several partial judgments and no single one.
- Exact counts: the `via` leak and the fallback on `doublingU` remain.
- Size facts are lost through `All`. Fixed-argument and output sizes are
  untracked.
- The checkers disagree on dead code.

## Not checked

- The funl Machine was not run.
- That no finite refinement of the stream domain closes the list of
  boundaries.
- That `Then Self incDec` and `Self` have equal symbolic observations in
  every context. `incDec_boundary` proves it for `Then incDec Self` on the
  initial input.
- That the two bodies of `dependent_variant` have equal runs.
- `accepted_result` and `prefix_self_unbounded` were read and not probed.
- The timings are single runs on one machine.

## Appendix: checks

After building the forty-seven modules, `coqc -Q . "" Review14.v` on the
following.

```coq
Require Import Core Erasure Sizes Relational Review7Checks Review8Checks Symbolic Safety Review9Checks CallPaths SharedWorlds
  PathLaws Review10Checks Feasibility Review11Checks ContractPaths ContractCheck ContractLaws
  Review12Checks StreamBounds StreamInclusion PrefixCoverage Review13Checks.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Definition qm := (Number, many).
Definition q1 := (Number, B 1 None).

(* ---- 1. Numeric-only answer to the author's challenge. ---- *)
Definition splitFive := Or (Cases s (Lit (Num 5)) N) (Cases s N (Lit (Num 5))).
Definition plainFive := Cases s (Lit (Num 5)) (Lit (Num 5)).

Lemma five_runs : runsSame splitFive plainFive.
Proof. intros call env [[|n]|xs]; reflexivity. Qed.
Lemma five_paths q : sameUsing (lookupFor q) splitFive plainFive.
Proof.
  intros ctx [k|] w; [|reflexivity].
  destruct k as [|[|m]|k|k|i j|k]; cbn; try reflexivity;
    destruct (w _) eqn:W; cbn; rewrite ?W; reflexivity.
Qed.

(* Both old components of equivalentFor hold in every context. *)
Theorem old_criterion_everywhere q c : context c ->
  runsSame (c splitFive) (c plainFive) /\
  sameUsing (lookupFor q) (c splitFive) (c plainFive).
Proof.
  intro C. split; [apply runs_context; auto using five_runs|].
  apply in_context_with; auto using five_paths.
Qed.
Lemma equal_all q c : context c -> allRunsEqual q (c splitFive) (c plainFive).
Proof. intros C call n _. apply runs_context; auto using five_runs. Qed.

Definition afterCall := fun e => Then Self (AssertOne e).
Definition beforeCall := fun e => Then e Self.
(* No tuple operation anywhere; same runs; same old observations. *)
Theorem numeric_boundary :
  context afterCall /\ context beforeCall /\
  streamProof qm (afterCall splitFive) = false /\
  prefixContract qm (afterCall splitFive) = None /\
  prefixContract qm (afterCall plainFive) = None /\
  checkContract qm (afterCall splitFive) = None /\
  checkContract qm (afterCall plainFive) = Some true /\
  prefixContract q1 (beforeCall splitFive) = None /\
  prefixContract q1 (beforeCall plainFive) = None /\
  checkContract q1 (beforeCall splitFive) = None /\
  checkContract q1 (beforeCall plainFive) = Some true.
Proof.
  split; [unfold afterCall; repeat constructor|].
  split; [unfold beforeCall; repeat constructor|].
  vm_compute. repeat split.
Qed.
(* Finite caps are rescued by the plan; and the pair is decided alone by the sweep. *)
Example numeric_boundary_capped :
  forallb (fun q => match checkContract q (afterCall splitFive), checkContract q (afterCall plainFive),
                         checkContract q (beforeCall splitFive), checkContract q (beforeCall plainFive) with
                    | Some true, Some true, Some true, Some true => negb (streamProof q (afterCall splitFive))
                    | _,_,_,_ => false end)
    [(Number,optional); (Number,single); (Number,B 0 (Some 3)); (Number,B 1 (Some 3))] = true /\
  sweep qm (AssertOne splitFive) = Some true /\ streamProof qm (AssertOne splitFive) = false.
Proof. vm_compute. repeat split. Qed.

(* The reviewer-suggested family: Inc then predecessor. *)
Lemma incDec_id call env n : evalIn call env incDec (Num n) = ret (Num n).
Proof. reflexivity. Qed.
Theorem incDec_boundary :
  allRunsEqual q1 (Then incDec Self) Self /\
  samePlan (compileWith (lookupFor q1) (Then incDec Self) [] (Scalar Initial))
           (compileWith (lookupFor q1) Self [] (Scalar Initial)) /\
  checkContract q1 (Then incDec Self) = None /\ checkContract q1 Self = Some true /\
  checkContract q1 (Then Self incDec) = None /\
  checkContract qm (Then Self (AssertOne incDec)) = None /\
  checkContract qm (Then Self incDec) = Some true.
Proof.
  split.
  { intros call n _. cbn [evalIn]. rewrite incDec_id. cbn [ret bind]. apply append_done. }
  split.
  { intro w. unfold incDec. cbn [compileWith]. rewrite !view_pipe. cbn.
    rewrite ?view_pipe. cbn. rewrite ?concat_unit. reflexivity. }
  vm_compute. repeat split.
Qed.
Lemma safe_id (g : value -> trace) t :
  (forall n, g (Num n) = ret (Num n)) -> safe Number t -> bind t g = t.
Proof.
  intro G. induction t as [| | |v r IH]; cbn [bind safe]; auto; try contradiction.
  intros [H S]. destruct v as [n|xs]; [|contradiction]. rewrite G, (IH S). reflexivity.
Qed.
Theorem incDec_after :
  allRunsEqual q1 (Then Self incDec) Self /\ allRunsEqual qm (Then Self (AssertOne incDec)) Self.
Proof.
  split; intros call n L; cbn [evalIn]; destruct (L (Num n) I) as [S _];
    apply safe_id; auto; intro m; reflexivity.
Qed.

(* CPS makes these rewrites exact in the stream stage (not among the 13 laws). *)
Example cps_examples :
  forallb (fun q =>
    Bool.eqb (streamProof q (LetIn Self (Then (Var 0) Inc))) (streamProof q (Then Self Inc)) &&
    Bool.eqb (streamProof q (LetIn (Lit (Num 0)) (Then Self (AddVar 0)))) (streamProof q Self) &&
    Bool.eqb (streamProof q (Then Self (Cases s Input Input))) (streamProof q Self) &&
    Bool.eqb (streamProof q merged) (streamProof q separate))
   [qm; q1; (Number,optional); (Number,single); (Number,B 0 (Some 3))] = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- 2. The stream stage only proves; refutation still comes from trials. ---- *)
Example refuter :
  streamProof (Any,many) (Then Self Inc) = false /\
  sweep (Any,many) (Then Self Inc) = None /\
  checkContract (Any,many) (Then Self Inc) = Some false /\
  streamProof (Number, B 2 None) (One Self) = false /\
  checkContract (Number, B 2 None) (One Self) = Some false /\
  streamProof (Number, single) (Then Self Self) = true /\
  streamProof (Number, B 0 (Some 2)) (Then Self Self) = false /\
  checkContract (Number, B 0 (Some 2)) (Then Self Self) = Some false /\
  streamProof (Number, B 1 None) (Or Self Self) = true /\
  streamProof (Tuple, many) (Then Self (All Each)) = true /\
  streamProof (Tuple, many) (Then Self (Then (All Each) Each)) = false /\
  streamProof (Number, B 1 None) (Then Self (One (Or Input Self))) = true /\
  streamProof (Number, B 1 None) (Then Self (One (Or Self Input))) = true.
Proof. vm_compute. repeat split. Qed.

(* ---- 3. verify proves, checkContract unknown. ---- *)
Example verify_not_included :
  V parityCross = Some true /\ checkContract s parityCross = None /\
  V (afterwards (atThree bad)) = Some true /\ checkContract s (afterwards (atThree bad)) = None /\
  checkContract s A = None /\ checkContract s A' = Some true /\
  checkContract s E = None /\ checkContract s E' = Some true.
Proof. vm_compute. repeat split. Qed.

(* ---- 4. Round-13 items, restated against this commit. ---- *)
Example r13_flips :
  forallb (fun q => forallb (fun e =>
    match checkContract q e with Some true => true | _ => false end)
      [Self; Or Self Self; Or Input Self; Then Self Input; Or Self (Fail Number)])
    [(Number,many); (Number, B 1 None); (Any,many)] = true /\
  checkContract (Number,many) (Then Self Inc) = Some true /\
  checkContract (Number,many) (Then Self Self) = Some true /\
  coveredFor (Number,many) Self = false.
Proof. vm_compute. repeat split. Qed.

(* ---- 5. Stream/plan boundary at a finite cap: each stage proves one
   member; neither proves the composite. ---- *)
Definition viaTuple := fun e => Then firstElement (afterCall e).
Example stream_plan_boundary :
  checkContract capOne (afterCall splitFive) = Some true /\
  streamProof capOne (afterCall splitFive) = false /\
  checkContract capOne (afterCall plainFive) = Some true /\
  checkContract capOne (viaTuple splitFive) = None /\
  checkContract capOne (viaTuple plainFive) = Some true /\
  checkContract (Number,single) (viaTuple plainFive) = None /\
  checkContract (Number,single) (afterCall plainFive) = Some true.
Proof. vm_compute. repeat split. Qed.
Lemma viaTuple_runs q : context viaTuple /\ allRunsEqual q (viaTuple splitFive) (viaTuple plainFive).
Proof.
  assert (C : context viaTuple) by (unfold viaTuple, afterCall; repeat constructor).
  split; [exact C|now apply equal_all].
Qed.

Print Assumptions old_criterion_everywhere.
Print Assumptions numeric_boundary.
Print Assumptions incDec_boundary.
Print Assumptions incDec_after.
Print Assumptions contract_guarantees.
Print Assumptions stream_includes.
Print Assumptions stream_obligation.

(* ---- 6. A verdict cliff beside the cost cliff. ---- *)
Definition dep2 := One (Then Self (Then (AssertOne incDec) (Then Inc Self))).
Example dependent_variant :
  checkContract (Number, B 0 None) dep2 = None /\
  checkContract (Number, B 0 None) (One dependentCalls) = Some true /\
  checkContract (Number, B 0 (Some 3)) dep2 = Some true.
Proof. vm_compute. repeat split. Qed.
```
