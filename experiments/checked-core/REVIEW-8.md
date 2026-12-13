# Eighth review, of the model at 437e4c2

A check of the filter coherence experiment ([ShapeCounts.v](ShapeCounts.v),
[FilterCoherence.v](FilterCoherence.v), [FilterChecks.v](FilterChecks.v),
[FILTER-COHERENCE.md](FILTER-COHERENCE.md)) and of
[REVIEW-7-RESPONSE.md](REVIEW-7-RESPONSE.md) with
[Review7Checks.v](Review7Checks.v). The language is still held fixed. The
question is the same as in the seventh review: is the core sound, and do
expressions that run identically get the same verdict?
[REVIEW.md](REVIEW.md) to [REVIEW-7.md](REVIEW-7.md) cover the earlier
models.

Every Coq claim below that is not already in the model is a `Lemma`,
`Theorem` or `Example` in the appendix, compiled against the twenty-one
model modules.

## Verified

- The twenty-one modules compile under Coq 8.16.1 and 8.18.0.
  `coqchk -silent` passes on each. Every `Print Assumptions` reports
  `Closed under the global context`. There is no `Admitted` and no axiom.
- The appendix of REVIEW-7 still compiles against this commit.
- A full build of the modules and the appendix below takes under a minute
  under Coq 8.18.0.

## Corrections to REVIEW-7

The response is right on both points.

- Section C said that counts are coherent on the sample. They are not.
  `merged` and `separate` run identically (`same_filter`) and `countAt`
  gives them different intervals. At the declaration `oneNumber` it rejects
  one and accepts the other (`different_counts`). The sample was too small.
- Site B listed `One (Then Inc Self)` as a spelling of the identity step. It
  is not one.

## The exact statements

The experiment is a real result. Its statements say what they appear to say.

- `verdict_exact` is an equivalence. `verdict` returns `Some true` exactly
  when the expression is in the supported fragment and every input of the
  declared shape gives a complete run that meets the declaration.
- `semantic_coherence`: two supported expressions that run identically at
  depth 1 have the same profile, and so the same verdict at every
  declaration.
- The impossibility result is not a straw man. The old `inferIn` report
  satisfies the hypotheses of `no_distributive_report`
  (`old_design_instance`). So the incoherence found in round 7 is forced by
  what the old report keeps, not by a bug in it.
- The new checker is conservative over the old ones on the fragment. These
  two theorems are not in the model and are proved in the appendix:
  - `accepts_verdict`: `supported e` and `accepts d q e` give
    `verdict d q [] e = Some true`.
  - `countAt_verdict`: `supported e` and a `countAt` result at every rank
    give `verdict d q [] e = Some true`.
  - The inclusion is strict. `merged` at `oneNumber` passes `verdict` and
    fails both `accepts` and `countAt` (`strict`).

## Findings

### 1. The checker is exact because it runs the program

`profile_is_run` proves that, for a supported expression, `profile e ctx t`
is the observation of one evaluator run on one witness value per kind:
`Num 0` for a number and `Tup []` for a tuple. The fragment has no
construct that looks inside a number or a tuple, so two witnesses cover
every input.

This explains both the exactness and its limit. The method stops at the
first construct whose behaviour depends on the value: `Cases`,
`TupleCases`, `Each`, and `Self`. Those are the constructs where the
earlier rounds found the confusing rejections. The experiment shows what
an abstract value must keep (a count per kind of answer, not one merged
shape and one interval). It does not yet show how to keep it across a size
split or a recursive call.

### 2. `None` leaks between expressions that run identically

`verdict` has three results. `None` means unsupported. From the
programmer's side `None` is a verdict too, and it is not invariant:

```coq
verdict Any (Any,single) [] (One Input) = None
verdict Any (Any,single) [] Input       = Some true
verdict Any (Number,zero) [] (Then (Fail Number) Self) = None
verdict Any (Number,zero) [] (Fail Number)             = Some true
```

Each pair runs identically for every interpretation of `Self`
(`one_leak`, `dead_self_leak`). `sameProfile` demands equal support flags,
so the coherence theorems are silent on such pairs. The response says this
itself: "Two unsupported results do not count as evidence of useful
agreement." The consequence to keep in view is that coherence is proved
inside the fragment and fails at its edge. `One` is the cheapest case to
close, because `One` of a supported expression is still value-independent.

### 3. The guard rule `repeatable` is not coherent

`repeatable` takes its lower bound from the old inference, so it inherits
the incoherence of that inference:

```coq
repeatable Number (Number,many) [] merged   = false
repeatable Number (Number,many) [] separate = true
```

The two guards run identically (`repeatable_incoherent`). `productive`
rejects `Or g Self` for both. The response says the rule "covers all eight
spellings in the review". That is true (`all_eight`) and it is a statement
about eight expressions. The fix is available inside this commit: take the
lower bound from the exact profile. On the supported fragment the rule
would then be coherent by `semantic_coherence`.

### 4. `repeatable` covers one recursion scheme

- The rule applies to `Or g Self` only. Such a stream repeats the answers
  of `g` on the same input (`repeats_only`). It is a real case and a narrow
  one.
- `productive` and `repeatable` are incomparable on the sample.
  `productive` accepts one of the eight guards and `repeatable` accepts all
  eight (`productive_on_samples`). No theorem relates the two. A program
  now has two productivity judgments with different verdicts.
- The declaration's lower bound is not checked by the stream.
  `repeatable Number (Number, B 5 None) [] Input = true`
  (`repeatable_misc`). This is the self-justifying lower bound of plain
  `accepts`, noted since the second review, now reachable through a second
  rule.

### 5. The checkers disagree on dead code, in both directions

```coq
deadVar := Then (Lit (Tup [])) (Then FilterNum (Var 5))
verdict Number (Number,zero) [] deadVar  = Some true
accepts Number (Number,zero) deadVar     = false
countAt Number (Number,zero) [] deadVar 0 = None
```

`deadInc` behaves the same way (`dead_code`). The exact checker accepts an
unbound variable and an ill-typed `Inc` on a path that never runs.
FILTER-COHERENCE.md states it: "There is no whole-body scope guarantee on
unreachable paths." Round 6 found the opposite case in `countAt`
(`scope_and_counts`).

Both behaviours are defensible. What is missing is one stated rule. Either
well-scopedness is a separate syntactic judgment that every checker
requires, or reachability is part of every checker. At present the answer
depends on which checker is asked.

### 6. Assertions are verdict-neutral in one direction only

- Removing an assertion keeps acceptance: `assert_removal` proves
  `verdict (AssertOne e) = Some true -> verdict e = Some true`.
- Inserting one can flip the verdict, and correctly so.
  `AssertOne (Or Input Input)` is `Some false` and its run is `Wrong`
  (`assert_insertion_breaks`).

This is the right behaviour for a checked annotation. It is recorded
because the erasure story of the first rounds reads as if assertions were
free in both directions.

### 7. Profiles are coarser than runs

`or_swap` proves `sameProfile (Or a b) (Or b a)` for all `a` and `b`. The
runs differ (`swap_changes_run`). So equal profiles do not imply equal
runs. This is harmless for count declarations and it is the response's own
example. It matters once a declaration can speak about order, for example
the first answer of `One`.

### 8. `blocked`

`blocked` is rejected by `productive`, `total`, `countAt` at rank 1, and
`repeatable` on its arm. Plain `accepts` accepts it, as partial
correctness allows. The run at input 2 and depth 6 is `Cut`
(`blocked_status`). That it yields nothing at every positive input is shown
by computation on samples, not by a theorem.

### Wording

- "A small exact checker" (FILTER-COHERENCE.md) is accurate with the
  fragment named next to it. The fragment has no `One`, no case form, no
  `Each` and no recursion.
- "It also tells us what information a checker must preserve to rule out
  that whole class of surprises" (response). It shows what is necessary on
  literal trees under `FilterNum`. Sufficiency is proved for the fragment
  only.
- "works for an important restricted case" (response, on `repeatable`).
  Finding 3 shows that the restricted case is not closed under the laws of
  the evaluator.

## The direction

The goal on the table is a sound core with predictable rejections, with no
new language features. Measured against that goal the commit adds two
more judgments (`verdict`, `repeatable`) beside `accepts`, `total`,
`countAt` and `productive`. Each is sound. Findings 3 and 5 are
disagreements between them. More checkers will produce more of these.

A consolidation would serve the goal better than another experiment:

1. **One abstract domain.** Take the profile (a count per kind of answer,
   per kind of input) as the only abstract value. Prove the evaluator laws
   on the domain once. Coherence then follows for every judgment computed
   from it.
2. **Approximation at named points only.** Inside the fragment the
   profile is exact. Outside it, approximate in two places and nowhere
   else: at `Self`, using the declaration, and at `Cases`, `TupleCases` and
   `Each`, using the size abstraction that already exists. A rejection can
   then always be traced to one of those points.
3. **The old checks as projections.** `accepts_verdict` and
   `countAt_verdict` already show the inclusion on the fragment. Define the
   interval check as a projection of the profile and retire the separate
   inference.
4. **One productivity rule.** Let the guard condition read its lower bound
   from the profile, and state how it relates to `productive`.
5. **One scope rule**, as in finding 5.
6. **A predictability theorem to aim for.** A candidate: the verdict of a
   body that mentions `Self` equals the exact verdict of that body against
   every behaviour of `Self` that meets the declaration. Such a statement
   says precisely when a rejection can happen, which is the property the
   project has been missing.

These six points are proposals. None is formalised here, and the candidate
theorem may be false as stated.

## Still open from the earlier reviews

- No tuple filter for an `Any` input.
- `productive` does not model `One` cutting demand or a map over a recursive
  stream.
- Size facts are lost through `All`.
- Fixed-argument and output sizes are untracked.
- Lower bounds under plain `accepts` are self-justifying, by design.
- No differential test against the Machine.

## Not checked

- The funl Machine was not run.
- No theorem covers fixed arguments of shape `Any` in the exact checker.
- That `blocked` yields nothing at every positive input is unproved.
- Whether `productive` implies `repeatable` on `Or g Self` is unproved in
  either direction beyond the sample.
- Comparisons with prior work in this and earlier reviews are from memory.

## Appendix: checks

After building the twenty-one modules, `coqc -Q . "" Review8.v` on the
following.

```coq
Require Import Core Erasure Sizes Termination Productivity Checks Branching ShapeCounts FilterCoherence Review7Checks.
From Coq Require Import List Bool Arith Lia.
Import ListNotations.

(* 1. profile is the evaluator run on one witness per kind. *)
Theorem profile_is_run e : supported e = true -> forall ctx t,
  profile e ctx t = observe (evalIn (fun _ => Cut) (map witness ctx) e (witness t)).
Proof.
  intros S ctx t. now rewrite (profile_exact e S), witness_env, witness_kind.
Qed.

(* 2. Some/None leaks between expressions with identical runs. *)
Example one_leak :
  (forall call env x, evalIn call env (One Input) x = evalIn call env Input x) /\
  verdict Any (Any,single) [] (One Input) = None /\
  verdict Any (Any,single) [] Input = Some true.
Proof. repeat split; reflexivity. Qed.
Example dead_self_leak :
  (forall call env x, evalIn call env (Then (Fail Number) Self) x = evalIn call env (Fail Number) x) /\
  verdict Any (Number,zero) [] (Then (Fail Number) Self) = None /\
  verdict Any (Number,zero) [] (Fail Number) = Some true.
Proof. repeat split; reflexivity. Qed.
(* sameProfile is not semantic: it also demands equal support flags,
   and same_then etc. therefore say nothing here. *)

(* 3. Dead code: exact checker accepts what both older checkers reject. *)
Definition deadVar := Then (Lit (Tup [])) (Then FilterNum (Var 5)).
Definition deadInc := Then (Lit (Tup [])) (Then FilterNum (Then (Lit (Tup [])) Inc)).
Example dead_code :
  verdict Number (Number,zero) [] deadVar = Some true /\
  accepts Number (Number,zero) deadVar = false /\
  countAt Number (Number,zero) [] deadVar 0 = None /\
  verdict Number (Number,zero) [] deadInc = Some true /\
  accepts Number (Number,zero) deadInc = false /\
  countAt Number (Number,zero) [] deadInc 0 = None.
Proof. repeat split; reflexivity. Qed.

(* 4. Conservativity: old acceptance implies new acceptance on the fragment. *)
Lemma supported_guarded e : supported e = true -> guarded Exhaust e = true.
Proof.
  induction e; simpl; intro S; try discriminate; auto;
    try (apply andb_true_iff in S as [A B]; rewrite IHe1, ?IHe2 by assumption; simpl; auto).
  destruct (emits e1); simpl; auto.
Qed.
Lemma supported_finished e : supported e = true ->
  forall call env x, finished (evalIn call env e x).
Proof.
  intros S call env x.
  exact (guarded_sound 0 call (fun _ => or_intror (Nat.le_0_l _)) e Exhaust env x
           (supported_guarded e S)).
Qed.
Theorem accepts_verdict d q e : supported e = true ->
  accepts d q e = true -> verdict d q [] e = Some true.
Proof.
  intros S A. apply (verdict_exact d q [] e 0). split; [exact S|].
  intros x X. pose proof (sound d q e A 1 x X) as M. split; [|exact M].
  destruct M as [Sf _]. apply (safe_finished _ _ Sf).
  apply supported_finished, S.
Qed.
Theorem countAt_verdict d q e : supported e = true ->
  (forall r, exists b, countAt d q [] e r = Some b) -> verdict d q [] e = Some true.
Proof.
  intros S A. apply (verdict_exact d q [] e 0). split; [exact S|].
  intros x X. destruct (A (rank x)) as [b E].
  destruct (countAt_sound d q [] [] e (Forall2_nil _) _ _ E x 1 X eq_refl) as [M _].
  split; [|exact M]. destruct M as [Sf _]. apply (safe_finished _ _ Sf).
  apply supported_finished, S.
Qed.
Example strict :
  verdict Number oneNumber [] merged = Some true /\
  accepts Number oneNumber merged = false /\
  countAt Number oneNumber [] merged 0 = None.
Proof. repeat split; reflexivity. Qed.

Theorem assert_removal d q ctx e :
  verdict d q ctx (AssertOne e) = Some true -> verdict d q ctx e = Some true.
Proof.
  unfold verdict. cbn [supported]. destruct (supported e); [|discriminate].
  intro H. inversion H as [K]. rewrite K. f_equal.
  assert (L : forall t, satisfies q (profile (AssertOne e) ctx t) = true ->
                        satisfies q (profile e ctx t) = true).
  { intros t. cbn [profile]. destruct (profile e ctx t) as [c|]; cbn [assertSingle]; auto.
    destruct (cardinal c =? 1); auto. cbn [satisfies]. discriminate. }
  destruct d; cbn [checkKinds] in *; try (apply L; exact K).
  apply andb_true_iff in K as [K1 K2]. apply andb_true_iff. split; apply L; assumption.
Qed.
Example assert_insertion_breaks :
  verdict Number (Number,many) [] (Or Input Input) = Some true /\
  verdict Number (Number,many) [] (AssertOne (Or Input Input)) = Some false /\
  run 2 (AssertOne (Or Input Input)) (Num 0) = Wrong.
Proof. repeat split; reflexivity. Qed.
Example nesting :
  verdict Number (Tuple,single) [] (All (All Input)) = Some false /\
  run 1 (All (All Input)) (Num 0) = Wrong /\
  verdict Number (Number,single) [] (AssertOne (AssertOne Input)) = Some true.
Proof. repeat split; reflexivity. Qed.

Theorem or_swap a b : sameProfile (Or a b) (Or b a).
Proof.
  split; [cbn [supported]; apply andb_comm|].
  intros ctx t. cbn [profile].
  destruct (profile a ctx t) as [[n m]|], (profile b ctx t) as [[u v]|]; try reflexivity.
  unfold combineCounts, addCounts. simpl. f_equal. f_equal; lia.
Qed.
Example swap_changes_run :
  run 1 numFirst (Num 0) <> run 1 tupleFirst (Num 0).
Proof. discriminate. Qed.

Definition oldReport e := option_map snd (inferIn Number (Number,many) [] e Number).
Definition oldFilter (s : option spec) : option bounds :=
  match s with
  | Some (u,c) => Some (times c (match u with Number => single | Tuple => zero | Any => optional end))
  | None => None
  end.
Theorem old_design_instance :
  ~ (forall a b, literals a -> literals b ->
      oldReport (filtered (Or a b)) = oldReport (Or (filtered a) (filtered b))).
Proof.
  apply (no_distributive_report (coarse Number (Number,many) [] Number) oldReport oldFilter).
  - exists Any. split; [simpl; tauto|reflexivity].
  - exists Any. split; [simpl; tauto|reflexivity].
  - intro e. unfold oldReport, coarse, filtered. cbn [inferIn inferNode].
    destruct (inferIn Number (Number,many) [] e Number) as [[[| |] c]|]; reflexivity.
  - split; reflexivity.
  - intros a b i j. unfold oldReport. cbn [inferIn inferNode].
    destruct (inferIn Number (Number,many) [] a Number) as [[u c]|]; try discriminate.
    destruct (inferIn Number (Number,many) [] b Number) as [[v e]|]; try discriminate.
    simpl. intros X Y. inversion X; inversion Y; reflexivity.
Qed.

Example repeatable_incoherent :
  (forall fixed fuel x, runIn fixed fuel merged x = runIn fixed fuel separate x) /\
  repeatable Number (Number,many) [] merged = false /\
  repeatable Number (Number,many) [] separate = true /\
  productive Number (Number,many) (Or merged Self) = false /\
  productive Number (Number,many) (Or separate Self) = false.
Proof. split; [exact same_filter|repeat split; reflexivity]. Qed.
Example productive_on_samples :
  map (fun g => productive Number (Number,many) (Or g Self)) sample_guards =
  [true;false;false;false;false;false;false;false].
Proof. reflexivity. Qed.
Example repeatable_misc :
  repeatable Number (Number, B 5 None) [] Input = true /\
  repeatable Any (Any,many) [] Input = true /\
  repeatable Any (Number,many) [] FilterNum = false /\
  repeatable Number (Number,many) [] (Lit (Num 3)) = true.
Proof. repeat split; reflexivity. Qed.
(* Or g Self only ever repeats g's answers on the same input. *)
Example repeats_only x :
  run 3 (Or Input Self) (Num x) = Give (Num x) (Give (Num x) (Give (Num x) Cut)).
Proof. reflexivity. Qed.
Example blocked_status :
  productive Number (Number,many) blocked = false /\
  total Number (Number,many) blocked = false /\
  countAt Number (Number,many) [] blocked 1 = None /\
  run 3 blocked (Num 0) = Give (Num 0) (Give (Num 0) (Give (Num 0) Cut)) /\
  run 6 blocked (Num 2) = Cut.
Proof. repeat split; reflexivity. Qed.
Print Assumptions accepts_verdict.
Print Assumptions countAt_verdict.
Print Assumptions old_design_instance.
Print Assumptions assert_removal.
```
