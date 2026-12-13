# Ninth review, of the model at 7cc96e0

A check of [REVIEW-8-RESPONSE.md](REVIEW-8-RESPONSE.md) and of the seven
new modules: [Relational.v](Relational.v), [Batches.v](Batches.v),
[Projections.v](Projections.v), [Review8Checks.v](Review8Checks.v),
[RankedCalls.v](RankedCalls.v), [RankBoundary.v](RankBoundary.v) and
[RankedChecks.v](RankedChecks.v). The language is still held fixed. The
question is unchanged: is the core sound, and do expressions that run
identically get the same verdict? [REVIEW.md](REVIEW.md) to
[REVIEW-8.md](REVIEW-8.md) cover the earlier models.

Every Coq claim below that is not already in the model is a `Lemma`,
`Theorem` or `Example` in the appendix, compiled against the twenty-eight
model modules.

## Verified

- The twenty-eight modules and the appendix of REVIEW-8 compile under Coq
  8.16.1. `coqchk -silent` passes on each. Every `Print Assumptions`
  reports `Closed under the global context`. There is no `Admitted` and no
  axiom.
- The modules also compile under Coq 8.18.0. The appendix below was
  compiled under 8.18.0 only.
- The evaluator and the older judgments are unchanged, as the response
  says.

## What holds

- **The response is accurate about its restrictions.** It also withdraws
  the two overstatements named in REVIEW-8. Each headline theorem says what
  the prose says. The restrictions are listed under finding 3.
- **No unsoundness was found.** Each new analysis has a general soundness
  theorem over every construct: `analyze_sound`, `open_sound` and
  `closed_safe`, `ranked_sound`, `measure_sound`.
- **The sharing assumption is true of the evaluator at one unfolding
  level.** `run (S k) e x = evalIn (run k e) [] e x` holds by computation
  (`sharing_per_level`). Across levels the same argument gets different
  searches (`levels_differ`). The ranked table is not affected, because a
  missing row is `Unknown` and never a reply. No case was found where
  sharing gives a wrong result.
- **`Relational.v` is a single ordered domain.** It keeps the order of
  answers and separates exhaustion, a depth limit, a fault and missing
  information. `Projections.v` recovers the round-8 profile from it. This
  is the first point of the direction proposed in REVIEW-8.
- **Laws on the domain, beyond those in the model.** `equivalent` is the
  model's relation: equal analyses for every call table. The appendix
  proves:
  - associativity of `Then` and of `Or` (`assoc_laws`);
  - `One (One e)`, `AssertOne (AssertOne e)`, `One (AssertOne e)` and
    `LetIn e (Var 0)` each reduce as expected (`idempotence`);
  - `equivalent` is a congruence for `Then`, `Or`, `LetIn`, `One`, `All`,
    `AssertOne` and `Cases` (`congruence`).
- **The pairs from REVIEW-8 now agree** under `openCheck`: `One Input` and
  `Input`, `Then (Fail Number) Self` and `Fail Number`, `merged` and
  `separate` (`earlier_pairs`). The order of a choice is observed
  (`swap_distinguished`).

## Findings

Two definite results of sound analyses cannot contradict each other. Every
incoherence below is a definite result on one side and an unknown on the
other.

### 1. Unknown still leaks between identical runs, with no call involved

The response documents one leak, a call that does not decrease
(`equal_runs_different_precision`). There are three more, and none of them
contains `Self`.

```coq
constCases := Cases signature (Lit (Num 0)) (Lit (Num 0))
openCheck 0 constCases    = None        batchSize Number constCases    = Undetermined
openCheck 0 (Lit (Num 0)) = Some true   batchSize Number (Lit (Num 0)) = Batch 1

incDec := Then Inc (Cases signature (Fail Number) Input)
openCheck 0 incDec = None
openCheck 0 Input  = Some true

eachDead := Or Input (Then (Lit (Tup [])) Each)
countRow Any eachDead 4 = Undetermined
countRow Any Input 4    = Batch 1
```

- `constCases` runs as `Lit (Num 0)` on every number (`case_leak`).
- `incDec` runs as `Input` on every number (`arithmetic_leak`).
- `eachDead` runs as `Input` on every input. The old `accepts` and
  `countAt` both pass it (`each_leak`).

The causes are a case on a number of unknown magnitude, arithmetic on such
a number, and any `Each`. The first two are avoidable in the present
language: analyse both arms of the case and join the results.

### 2. `accepts` already proves the open property

`universal e` is the property that the open check decides: the body meets
the optional contract for every function that meets it.

- `accepts_universal`: `accepts Number signature e = true -> universal e`.
- So neither `openCheck` nor `openAt` can refute a body that `accepts`
  passes (`accepts_not_refuted`, `accepts_not_refuted_at`).
- The open check returns `None` on bodies that `accepts` passes: `Then
  Self (Then FilterNum Self)`, `Then Inc Self`, `constCases`, `incDec`
  (`accepted_but_open_unknown`).
- In the other direction the open check passes `merged`, which `accepts`
  rejects (`merged_table`).

The two judgments answer one question with different blind spots. `accepts`
covers all inputs and arguments of unknown magnitude. The open check knows
that two calls on the same argument agree. They should be one judgment.

### 3. The scope of "exact"

Each statement is correct. The scope is narrower than the word suggests.

- `openAt_exact` and `openAt_witness` cover one numeric input, no fixed
  arguments and the one contract `(Any, optional)`. They apply when the
  result is definite. No theorem says when it is.
- The tracked arguments are supplied by the caller. `openAt [] Self 3 =
  None` and `openAt [3] Self 3 = Some true` (`keys_needed`).
- `ranked_exact` compares with an evaluator that cuts every call whose
  argument is not strictly smaller. It characterises the approximation. It
  is not exactness against `run`. `unknown_iff_cut` is for output shape
  `Any`.
- `ranked_exact` and `unknown_iff_cut` exclude `Each` and `TupleCases`.
- `verdict_projection` is for domain `Number`, the optional contract and an
  empty context.
- `repeated_size` needs a guard that never demands `Self`.
- `one_rank_suffices` is true and close to trivial. Its fragment has no
  construct that depends on the rank.
- `openAt_congruent` and `ranked_congruent` take `equivalent` as their
  hypothesis, not equal runs. The response says so.

### 4. What a refutation and an acceptance mean

- `probe` is refuted by the open check at every input from 2 up, and its
  run returns 1 there (`refuted_yet_fine`).
- `guardedUse Self` passes the open check and its run is `Cut` at every
  depth (`accepted_yet_stuck`).

The response states both. The consequence for a user is that `Some false`
means "not correct for every implementation of the calls". It does not
mean "wrong". A rejection of this kind needs that wording wherever it is
shown.

### 5. The judgments have multiplied

Twelve judgments now coexist: `accepts`, `total`, `productive`, the size
curve, `Certified`, `countAt`, `verdict`, `repeatable`, `openCheck`,
`openAt`, `ranked` with `countRow`, and `batchSize`. None was retired. The
response says "Retiring the older checkers would be premature."

- `repeatable` and `batchSize` are incomparable. Each passes a guard that
  the other leaves undecided (`progress_incomparable`).
- `probe`, `upward`, `via 0` and `merged` each get a different mix of
  verdicts across the judgments (`probe_table`, `upward_table`,
  `via_table`, `merged_table`).
- Only `accepts`, `total`, `productive` and `verdict` give a result for
  all inputs without help. The new analyses give one row per input. A
  result for all inputs needs a recurrence proof supplied by hand
  (`solve_rows`).

### 6. Cost

- A ranked row holds every answer. For `doubling := Cases (Number,many)
  (Lit (Num 0)) (Or Self Self)` the row at `n` has `2 ^ n` entries
  (`doubling_rows`). `accepts` passes the same body at once
  (`doubling_old`).
- Measured here with `vm_compute` under Coq 8.18.0: input 14 takes 0.21 s,
  input 15 takes 0.33 s, and input 16 fails.
- Linear recursion is cheap: `countdown` at 800 takes 0.014 s.
- `openAt` enumerates six replies per key. On `probe`, five keys take
  0.006 s and seven keys take 0.38 s.

## The direction

The round moved toward one domain. It also added four entry points and
kept all the old ones. Measured against the goal, a core that is sound
with predictable rejections, the new domain is the right base and the next
step is to finish it. It is not yet time to extend it.

The response proposes "a checked termination measure that places both 0
and 2 before 1". I would not take that step now.

- A measure supplied by the programmer is a new annotation and a new
  proof obligation. In effect it extends the language.
- It addresses the one leak that is undecidable in general.
- It leaves the three leaks of finding 1 in place.

Four steps would serve the goal better, with the language fixed:

1. **Split a case on an unknown number.** Analyse both arms and join.
   This closes `case_leak` and `arithmetic_leak`. It also gives the new
   domain a verdict for all inputs on bodies with `Cases`, which it lacks.
2. **One theorem that names the approximation points.** The result is
   unknown only at a call that does not decrease, at `Each` or
   `TupleCases`, or at an untracked argument. A rejection can then always
   be traced to one of them.
3. **One judgment.** Prove that `accepts` is a projection of the unified
   analysis, or the converse, and remove what is subsumed.
   `accepts_universal` is a start.
4. **Counts without sequences.** Let the count projection carry counts.
   Finding 6 then goes away.

These are proposals. None is formalised here. Step 1 may cost precision
elsewhere, and that is not examined.

## Still open from the earlier reviews

- No tuple filter for an `Any` input.
- `productive` does not model `One` cutting demand or a map over a recursive
  stream.
- Size facts are lost through `All`.
- Fixed-argument and output sizes are untracked.
- Lower bounds under plain `accepts` are self-justifying, by design.
- The checkers still disagree on dead code. The response records that a
  scope policy needs a separate decision.
- No differential test against the Machine.

## Not checked

- The funl Machine was not run.
- That `openAt` is `None` for `Then Self (Then FilterNum Self)` under
  every key list. It is shown for `[0;1;2]`.
- Laws of `All`, for example over a reordered choice.
- That no pair related by an evaluator law leaks outside the points named
  in step 2.
- The timings are single runs on one machine.

## Appendix: checks

After building the twenty-eight modules, `coqc -Q . "" Review9.v` on the
following.

```coq
Require Import Core Erasure Sizes Termination Productivity Checks Branching ShapeCounts FilterCoherence Review7Checks Relational Batches Projections Review8Checks RankedCalls RankBoundary RankedChecks.
From Coq Require Import List Bool Arith Lia.
Import ListNotations.

(* ---- 2. Sharing: one call function per unfolding level. ---- *)
Example sharing_per_level k e x : run (S k) e x = evalIn (run k e) [] e x.
Proof. reflexivity. Qed.
(* Across levels the same argument gets different searches; the
   analyses survive only because a missing row is Unknown, not a reply. *)
Example levels_differ :
  run 1 (via 0) (Num 1) = Cut /\ run 2 (via 0) (Num 1) = ret (Num 0).
Proof. split; reflexivity. Qed.

(* ---- 1/4. The old acceptance check is ALSO a universal statement,
   so openCheck/openAt can never refute an accepted body, and they are
   strictly less complete than accepts on bodies with unknown keys. ---- *)
Theorem accepts_universal e : accepts Number signature e = true -> universal e.
Proof.
  intros A call L x X. unfold accepts, acceptsIn in A.
  apply andb_true_iff in A as [_ A].
  destruct (inferIn Number signature [] e Number) as [[u c]|] eqn:E; try discriminate.
  unfold meets. apply (widen u (fst signature) c (snd signature)); [exact A|].
  exact (infer_sound Number signature call L e [] [] Number u c x (Forall2_nil _) E X).
Qed.
Corollary accepts_not_refuted k e :
  accepts Number signature e = true -> openCheck k e <> Some false.
Proof.
  intros A H. pose proof (open_exact k e false H) as [_ F].
  specialize (F (accepts_universal e A)). discriminate.
Qed.
Corollary accepts_not_refuted_at keys e n :
  accepts Number signature e = true -> openAt keys e n <> Some false.
Proof.
  intros A H. pose proof (openAt_exact keys e n false H) as [_ F].
  assert (U : universalAt e n) by (intros call L; exact (accepts_universal e A call L (Num n) I)).
  specialize (F U). discriminate.
Qed.

Definition chain := Then Self (Then FilterNum Self).
Definition constCases := Cases signature (Lit (Num 0)) (Lit (Num 0)).
Definition incDec := Then Inc (Cases signature (Fail Number) Input).
Example accepted_but_open_unknown :
  accepts Number signature chain = true /\ openCheck 0 chain = None /\
  openAt [0;1;2] chain 0 = None /\
  accepts Number signature (Then Inc Self) = true /\ openCheck 0 (Then Inc Self) = None /\
  accepts Number signature constCases = true /\ openCheck 0 constCases = None /\
  accepts Number signature incDec = true /\ openCheck 0 incDec = None.
Proof. repeat split; reflexivity. Qed.
(* Keys are not inferred: with no key even Self alone is undecided. *)
Example keys_needed :
  openAt [] Self 3 = None /\ openAt [3] Self 3 = Some true /\ openCheck 0 Self = Some true.
Proof. repeat split; reflexivity. Qed.

(* ---- 3. Coherence. Laws that DO hold for [equivalent]. ---- *)
Theorem assoc_laws a b c :
  equivalent (Then (Then a b) c) (Then a (Then b c)) /\
  equivalent (Or (Or a b) c) (Or a (Or b c)).
Proof.
  split; intros calls ctx t; cbn [analyze]; [apply sequence_assoc|apply choice_assoc].
Qed.
Lemma takeFirst_idem a : takeFirst (takeFirst a) = takeFirst a.
Proof. destruct a; reflexivity. Qed.
Lemma exactlyOne_idem a : exactlyOne (exactlyOne a) = exactlyOne a.
Proof. destruct a as [| | | |t [| | | |u r]]; reflexivity. Qed.
Theorem idempotence e :
  equivalent (One (One e)) (One e) /\ equivalent (AssertOne (AssertOne e)) (AssertOne e) /\
  equivalent (One (AssertOne e)) (AssertOne e) /\ equivalent (LetIn e (Var 0)) e.
Proof.
  repeat split; intros calls ctx t; cbn [analyze].
  - apply takeFirst_idem.
  - apply exactlyOne_idem.
  - destruct (analyze calls e ctx t) as [| | | |u [| | | |v r]]; reflexivity.
  - change (sequence (analyze calls e ctx t) unitEffect = analyze calls e ctx t).
    apply sequence_unit.
Qed.
(* [equivalent] is a congruence for the operators (not in the files). *)
Theorem congruence a a' b b' q : equivalent a a' -> equivalent b b' ->
  equivalent (Then a b) (Then a' b') /\ equivalent (Or a b) (Or a' b') /\
  equivalent (LetIn a b) (LetIn a' b') /\ equivalent (One a) (One a') /\
  equivalent (All a) (All a') /\ equivalent (AssertOne a) (AssertOne a') /\
  equivalent (Cases q a b) (Cases q a' b').
Proof.
  intros A B. repeat split; intros calls ctx t; cbn [analyze]; rewrite ?A, ?B; auto.
  - apply sequence_ext. intro u. apply B.
  - apply sequence_ext. intro u. apply B.
  - destruct t as [|[|k]| |]; auto.
Qed.
(* Order is kept: swap is not an equivalence, unlike sameProfile. *)
Example swap_distinguished :
  ranked (Or (Lit (Num 1)) (Lit (Tup []))) 0 <> ranked (Or (Lit (Tup [])) (Lit (Num 1))) 0.
Proof. discriminate. Qed.
(* Earlier counterexample pairs. *)
Example earlier_pairs :
  openCheck 0 (One Input) = openCheck 0 Input /\
  openCheck 0 (Then (Fail Number) Self) = openCheck 0 (Fail Number) /\
  openCheck 0 merged = openCheck 0 separate /\
  openCheck 0 (Then (Lit (Tup [])) (Then FilterNum (Var 5))) = Some true /\
  openCheck 0 (Then (Lit (Tup [])) (Then FilterNum (Then (Lit (Tup [])) Inc))) = Some true.
Proof. repeat split; reflexivity. Qed.

(* Remaining leaks with NO recursive call involved. *)
(* (i) a numeric case whose arms agree, on a symbolic input *)
Example case_leak :
  (forall call env n, evalIn call env constCases (Num n) = evalIn call env (Lit (Num 0)) (Num n)) /\
  openCheck 0 constCases = None /\ openCheck 0 (Lit (Num 0)) = Some true /\
  batchSize Number constCases = Undetermined /\ batchSize Number (Lit (Num 0)) = Batch 1.
Proof. split; [intros call env [|n]; reflexivity|repeat split; reflexivity]. Qed.
(* (ii) increment then predecessor: identity on numbers *)
Example arithmetic_leak :
  (forall call env n, evalIn call env incDec (Num n) = evalIn call env Input (Num n)) /\
  openCheck 0 incDec = None /\ openCheck 0 Input = Some true.
Proof. split; [intros; reflexivity|split; reflexivity]. Qed.
(* (iii) an Each that receives the empty tuple, in the CLOSED analysis *)
Definition eachDead := Or Input (Then (Lit (Tup [])) Each).
Example each_leak :
  (forall call env x, evalIn call env eachDead x = evalIn call env Input x) /\
  (forall n, ranked eachDead n = Yield (Constant n) Unknown) /\
  (forall n, ranked Input n = unitEffect (Constant n)) /\
  countRow Any eachDead 4 = Undetermined /\ countRow Any Input 4 = Batch 1 /\
  accepts Number (Number,many) eachDead = true /\
  countAt Number (Number,many) [] eachDead 4 = Some (B 1 None).
Proof.
  split; [intros; reflexivity|].
  split; [intro n; rewrite ranked_equation; reflexivity|].
  split; [intro n; rewrite ranked_equation; reflexivity|].
  repeat split; reflexivity.
Qed.

(* ---- 4. Judgments that disagree. ---- *)
(* repeatable and batchSize are incomparable. *)
Definition caseGuard := Cases oneNumber (Lit (Num 0)) (Lit (Num 0)).
Example progress_incomparable :
  repeatable Number (Number,many) [] caseGuard = true /\ batchSize Number caseGuard = Undetermined /\
  repeatable Number (Number,many) [] widenedGuard = false /\ batchSize Number widenedGuard = Batch 1.
Proof. repeat split; reflexivity. Qed.
(* probe: every older judgment rejects, the closed rows decide. *)
Example probe_table :
  accepts Number signature probe = false /\ total Number signature probe = false /\
  countAt Number signature [] probe 2 = None /\ productive Number signature probe = false /\
  openAt [1;0] probe 2 = Some false /\ countRow Any probe 2 = Batch 1.
Proof. repeat split; reflexivity. Qed.
(* upward: accepted (safe at every input and depth), open check passes
   at input 0 with key 1, closed rows unknown, no totality anywhere. *)
Example upward_table :
  accepts Number signature upward = true /\ openAt [1] upward 0 = Some true /\
  countRow Any upward 0 = Undetermined /\ total Number signature upward = false /\
  countAt Number signature [] upward 0 = None.
Proof. repeat split; reflexivity. Qed.
(* via 0: the only judgment that proves exhaustion at 1 is the new one. *)
Example via_table :
  accepts Number signature (via 0) = true /\ accepts Number signature (via 2) = true /\
  total Number signature (via 0) = false /\ countAt Number signature [] (via 0) 1 = None /\
  countRow Any (via 0) 1 = Batch 1 /\ openAt [0] (via 0) 1 = Some true /\ openAt [2] (via 2) 1 = Some true.
Proof. repeat split; reflexivity. Qed.
(* merged under the optional numeric interface. *)
Example merged_table :
  accepts Number signature merged = false /\ countAt Number signature [] merged 0 = None /\
  verdict Number signature [] merged = Some true /\ openCheck 0 merged = Some true.
Proof. repeat split; reflexivity. Qed.
(* An open refutation says nothing about the closed program: probe is
   refuted at every n >= 2 and its closed run returns 1 there. *)
Theorem refuted_yet_fine n d : S (S n) < d ->
  openAt [S n;0] probe (S (S n)) = Some false /\ run d probe (Num (S (S n))) = ret (Num 1).
Proof. intro D. split; [exact (proj1 (distinct_keys n))|exact (probe_closed _ _ D)]. Qed.
(* An open acceptance says nothing about termination. *)
Example accepted_yet_stuck k x :
  openCheck 0 (guardedUse Self) = Some true /\ run k (guardedUse Self) x = Cut.
Proof. split; [reflexivity|apply closed_guarded_cut]. Qed.

(* ---- 5. Cost: the closed rows materialise every answer. ---- *)
Definition doubling := Cases (Number,many) (Lit (Num 0)) (Or Self Self).
Fixpoint zeros k := match k with 0 => Ended | S j => Yield (Constant 0) (zeros j) end.
Lemma choice_zeros a b : choice (zeros a) (zeros b) = zeros (a + b).
Proof. induction a; simpl; congruence. Qed.
Theorem doubling_rows n : ranked doubling n = zeros (2 ^ n).
Proof.
  revert n. apply solve_rows. intros [|n]; [reflexivity|].
  unfold row, doubling. cbn [analyze keyed]. unfold below.
  rewrite (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r n)).
  rewrite choice_zeros. f_equal. simpl. lia.
Qed.
(* The old interval checker answers the same question in constant space. *)
Example doubling_old : accepts Number (Number,many) doubling = true.
Proof. reflexivity. Qed.

Print Assumptions accepts_universal.
Print Assumptions accepts_not_refuted_at.
Print Assumptions assoc_laws.
Print Assumptions idempotence.
Print Assumptions congruence.
Print Assumptions refuted_yet_fine.
Print Assumptions doubling_rows.
```
