# Fifth review, of the model at a27d851

A check of the refinement step in `40a2dd1` and of
[REVIEW-4-RESPONSE.md](REVIEW-4-RESPONSE.md): [Refinement.v](Refinement.v),
[RefinementChecks.v](RefinementChecks.v), [Compatibility.v](Compatibility.v),
the table in [Sizes.v](Sizes.v), the changed [Erasure.v](Erasure.v) and the
README. The browser verifier commit `b5f6479` is outside this review.
[REVIEW.md](REVIEW.md) to [REVIEW-4.md](REVIEW-4.md) cover the earlier models.

Every Coq claim below is an `Example`, `Lemma` or `Theorem` in the appendix,
compiled against the thirteen modules. Timings are from
`Time Eval vm_compute` under Coq 8.18.0 and are not part of the appendix.

## Verified

- All thirteen modules and the response's appendix compile under Coq 8.16.1
  and 8.18.0. `coqchk -silent` passes on each. Every `Print Assumptions`
  reports `Closed under the global context`. There is no `Admitted` and no
  axiom.
- No counterexample to `verified_sound` or `certified_sound` was found. The
  theorems state what the response says.
- The appendix of REVIEW-4 still compiles against this commit.
- The three-row entry-point table, `emptyOnly`, `badBase`,
  `AssertOne (Fail Number)`, `external_assertion` and the table and cost
  paragraphs match their theorems.
- `rejoin` in the response is honest and proved for every split at
  sufficient depth.
- The table removes the exponential cost. For `noAnswers`, `indexCounts` at
  rank 22 took 0.007 s where `referenceCounts` took 4.7 s. Rank 2000 took
  0.10 s. `checkedCount` on `recursiveSeven` at rank 400 took 0.017 s.
- `Compatibility.v` is honest. `total_preserved` and `productive_preserved`
  go one way, from the old rules to the new. The `Old` module's `decreasing`
  and `source` are textually the definitions of the model at `fb82d20`.
- The passage in `rows_sound` that the response flags is checked by Coq, and
  its hypotheses match what `refine_sound` needs. The probe `later` puts an
  assertion in a `Then` continuation after `Self`, reading a local that
  holds the original input. It verifies through rank 40, the ordinary check
  rejects it, and it runs correctly.

## Exact statements

- `row d q ctx body r` is a boolean. It requires structural descent, a
  valid declaration and well-formedness, runs `refine` at the concrete rank
  r, and checks that the result fits the declaration.
- `verifyThrough ... r` is a boolean: `totalIn` passes, or `row` is true at
  every rank from 0 to r.
- `checkedCount ... r` returns the meet of the declared interval and
  `indexCounts r` when `verifyThrough ... r` holds.
- `Certified` is a `Prop`: `totalIn = true \/ forall r, row ... r = true`.
  The right disjunct is a proof a person supplies.
- There is no computable judgment for all ranks. `AssertOne zeroEach` is
  accepted by computation up to a given rank, and for all ranks by the Coq
  proof `stronger_assert`.
- The declaration is checked against the refined count, so a declaration
  the ordinary `accepts` rejects can be certified.
- `Certified` is never weaker than totality:
  `certified_descends : Certified d q ctx b -> descends (compileSizes ctx b) = true`.

## Findings

### 1. Erasing an assertion can lose the certificate

Recursive calls consult the raw curve, not the refined count. An assertion
therefore acts as a hint to the table.

```coq
Definition hinted := TupleCases N1 (AssertOne (Or (Lit (Num 7)) FilterNum)) Self.
Theorem hinted_certified : Certified Tuple atLeast1 [] hinted.
erase hinted = TupleCases N1 (Or (Lit (Num 7)) FilterNum) Self
row Tuple atLeast1 [] (erase hinted) 1 = false
~ Certified Tuple atLeast1 [] (erase hinted)
Lemma erased_fine xs : forall n, length xs < n ->
  run n (erase hinted) (Tup xs) = ret (Num 7).
```

The refined traversal knows that `FilterNum` on a tuple yields nothing, so
the empty arm is exactly one. The raw curve says [1,2]. With the assertion
the table holds [1,1]. Without it the table holds [1,2] and the recursive
arm no longer fits. The erased program is correct. `erase_accepts` has no
refined analogue.

The response says "whether the refined checker accepts the erased syntax is
a separate question". The answer is no.

### 2. A true annotation can be rejected

```coq
Definition tight := TupleCases N1 (Or (Lit (Num 7)) Each) (Var 0).
verifyThrough Tuple N1 [] tight 0 = true
row Tuple N1 [] tight 1 = false
Lemma tight_fine xs n : run (S n) tight (Tup xs) = run (S n) zeroEach (Tup xs).
```

`tight` is `zeroEach` with its inner annotation changed from [1,∞] to
[1,1]. Both arms are checked at every rank, including ranks where an arm is
unreachable. At rank 1 the empty arm cannot run, and its count [2,2] must
still fit the annotation. `zeroEach` certifies only because its annotation
is loose.

### 3. An assertion inside the case arm is rejected

```coq
Definition inside := TupleCases loose (AssertOne (Or (Lit (Num 7)) Each)) (Var 0).
row Tuple N1 [] inside 0 = true
row Tuple N1 [] inside 1 = false
```

The cause is that of finding 2. Rank sensitivity lives only in `branch` at
the case node and not in its children. The assertion must sit outside the
`TupleCases` to be certified.

### 4. An unreachable recursive arm decides acceptance

```coq
Definition base0 := Cases N1 (Lit (Num 0)) Self.
row Number opt [] base0 0 = false
accepts Number N1 base0 = true
```

At rank 0 the `Self` arm has count [0,0], which does not fit [1,1]. With a
declared lower bound of 1 the same arm gets the inverted interval [1,0],
which fits anything. Whether row 0 passes thus depends on an inverted
interval at an unreachable node. `checked_count_consistent` excludes that at
the top level only, as its comment says.

### 5. The reported count discards the intersection made at each node

```coq
Definition twice := Then FilterNum (Or Input Input).
checkedCount Number (Number,many) [] twice 3 = Some (B 0 (Some 2))
accepts Number (Number, B 2 (Some 2)) twice = true
```

`refine` computes [2,2] internally. `checkedCount` returns the declaration
met with the raw curve, which is [0,2].

### 6. The universal level is a manual proof, and not a short one under recursion

The certificate for `hinted` needed a closed form by `index_unique`, a
table fact by `tabulate_correct` and `index_correct`, and a guided rewrite
inside the unfolded `row`. The pattern `intros [|n]; cbn; rewrite ...` used
for `recursive_certificate` failed on `hinted` and on `later`. There is no
`refine_local` lemma, the analogue of `step_local`, to make such proofs
routine.

### 7. Wording

- "The refined traversal intersects the bounds at each checked node before
  passing the result to its parent." True for `Or`, `Then`, `LetIn`, `One`
  and `AssertOne`. At `Cases` and `TupleCases` the parent receives the
  annotation met with the raw curve. At `Self` it receives the declaration
  met with the raw table. The final report drops the node results
  (findings 1 and 5).
- "by considering zero and an arbitrary successor". True for
  `stronger_fit`, `stronger_assert` and `recursive_certificate`. It does not
  generalise (finding 6).
- "rules out an empty interval in a successful answer". At the top level
  only (finding 4).
- "It can use a count proof to justify a declaration or an assertion." Only
  when the annotation is loose and the assertion is outside the case split
  (findings 2 and 3).
- "A definition can consume an encoded split supplied as its input."
  `rejoin` strips the prefix tags up to the first zero. It tests the
  encoding, not the use of two components. The response says composition
  remains open.

### 8. The table and the reference differ outside descent

```coq
indexCounts (compileSizes [] (Or Self (Lit (Num 1)))) 3 = B 1 None
referenceCounts (compileSizes [] (Or Self (Lit (Num 1)))) 3 = B 4 None
```

This is harmless, since every use is gated by descent, and `index_correct`
states that hypothesis.

## The direction

- **The three levels are principled as a description.** The bounded check
  is a real guarantee and not testing, because each row covers infinitely
  many values. The universal level is currently manual proof.
- **One cause, one fix.** Findings 2, 3, 4 and 6 share a cause. `row` runs
  at a concrete rank and checks both arms without knowing which is live. A
  symbolic row would
  1. split the rank into "equals d" and "greater than d" at each case node
     whose gap is `Exact d`,
  2. check each arm under its own constraint only, and
  3. close the recursive case with the declared curve, or one the user
     states, as the induction hypothesis in place of the computed table.

  Finitely many symbolic cases then decide every rank for bodies whose gaps
  are exact, which covers every example so far. Feeding the refined count
  into the table, in place of the raw curve, fixes finding 1. This is a
  proposal and was not formalised.

- **Pairs and modes.** Not blocked, and not advanced by this step. The size
  and count machinery still has one index and no output sizes.
- **Suggested order.** The pair value first (REVIEW-4, first suggestion),
  then the symbolic row. Both are small, and the second removes the manual
  level.

## Still open from the earlier reviews

- No tuple filter for an `Any` input.
- `productive` does not model `One` cutting demand or a map over a recursive
  stream.
- `Fail` widens joins and erases size facts. This is documented.
- Literal, fixed-argument and output sizes are untracked. This is documented.
- One definition, one changing argument, no pair shape.
- Lower bounds under plain `accepts` are self-justifying, by design.
- No differential test against the Machine.

## Not checked

- The funl Machine was not run.
- An assertion under `One` or `All`, with `AtLeast` gaps, and with fixed
  arguments beyond `suffix_in_scope` got no dedicated test. Those cases rest
  on the closed proofs.
- That refinement never rejects at a single row what `total` accepts is
  argued from monotonicity and not proved. `verifyThrough` short-circuits on
  `totalIn`, so the public check is unaffected.
- The symbolic row is not formalised.

## Appendix: checks

After building the thirteen modules, `coqc -Q . "" Review5.v` on the
following.

```coq
Require Import Core Erasure Termination Productivity Checks Tuples SizeChecks Splits Refinement RefinementChecks Compatibility.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
Definition N1 := oneNumber.
Definition opt := (Number, optional).

(* ---- 1. the annotation must be loose: stating the truth is rejected ---- *)
Definition tight := TupleCases N1 (Or (Lit (Num 7)) Each) (Var 0).
Example tight_rejected :
  verifyThrough Tuple N1 [] tight 0 = true /\ row Tuple N1 [] tight 1 = false
  /\ ~ Certified Tuple N1 [] tight.
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  intro C. pose proof (proj1 (certified_through _ _ _ _) C 1) as H. discriminate.
Qed.
Lemma tight_fine xs n : run (S n) tight (Tup xs) = run (S n) zeroEach (Tup xs).
Proof. destruct xs; reflexivity. Qed.
(* ---- an assertion inside the arm that carries the size fact is rejected ---- *)
Definition inside := TupleCases loose (AssertOne (Or (Lit (Num 7)) Each)) (Var 0).
Example inside_rejected :
  row Tuple N1 [] inside 0 = true /\ row Tuple N1 [] inside 1 = false
  /\ ~ Certified Tuple N1 [] inside.
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  intro C. pose proof (proj1 (certified_through _ _ _ _) C 1) as H. discriminate.
Qed.
Lemma inside_fine xs n : run (S n) inside (Tup xs) = run (S n) zeroEach (Tup xs).
Proof. destruct xs; reflexivity. Qed.

(* ---- 2. recursion consults the raw curve, so an assertion works as a hint
        and erasing it loses the certificate ---- *)
Definition atLeast1 := (Number, B 1 None).
Definition hinted := TupleCases N1 (AssertOne (Or (Lit (Num 7)) FilterNum)) Self.
Lemma hinted_curve r : indexCounts (compileSizes [] hinted) r = single.
Proof.
  apply (index_unique [] hinted eq_refl (fun _ => single)). intros [|n]; reflexivity.
Qed.
Lemma hinted_table m : tabulate (compileSizes [] hinted) (S m) m = single.
Proof.
  rewrite (tabulate_correct [] hinted eq_refl (S m) m (Nat.lt_succ_diag_r _)).
  rewrite <- (index_correct [] hinted eq_refl). apply hinted_curve.
Qed.
Example hinted_finite : verifyThrough Tuple atLeast1 [] hinted 40 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hinted_certified : Certified Tuple atLeast1 [] hinted.
Proof.
  right. intros [|n]; [reflexivity|]. destruct n as [|m]; [reflexivity|].
  pose proof (hinted_table (S m)) as T.
  unfold row. cbn [andb]. cbn -[tabulate Nat.eqb Nat.leb Nat.sub].
  cbn [Nat.sub] in *.
  repeat match goal with |- context [tabulate ?a (S (S m)) ?i] =>
    change (tabulate a (S (S m)) i) with (tabulate (compileSizes [] hinted) (S (S m)) (S m)) end.
  rewrite T. cbn. reflexivity.
Qed.
Example hinted_old : accepts Tuple atLeast1 hinted = false.
Proof. reflexivity. Qed.
Example erased_lost :
  erase hinted = TupleCases N1 (Or (Lit (Num 7)) FilterNum) Self /\
  row Tuple atLeast1 [] (erase hinted) 0 = true /\
  row Tuple atLeast1 [] (erase hinted) 1 = false /\
  ~ Certified Tuple atLeast1 [] (erase hinted).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intro C. pose proof (proj1 (certified_through _ _ _ _) C 1) as H. discriminate.
Qed.
Lemma erased_fine xs : forall n, length xs < n -> run n (erase hinted) (Tup xs) = ret (Num 7).
Proof.
  induction xs as [|h xs IH]; intros [|n] H; simpl in H; try lia; [reflexivity|].
  change (run n (erase hinted) (Tup xs) = ret (Num 7)). apply IH. lia.
Qed.
(* an unreachable recursive arm must still fit its annotation, with count zero *)
Definition base0 := Cases N1 (Lit (Num 0)) Self.
Example unreachable_arm :
  row Number opt [] base0 0 = false /\ accepts Number opt base0 = false /\
  accepts Number N1 base0 = true.
Proof. repeat split; reflexivity. Qed.

(* ---- 3. the reported count is declaration /\ raw curve, not the refined node count ---- *)
Definition twice := Then FilterNum (Or Input Input).
Example reported_loose :
  checkedCount Number (Number,many) [] twice 3 = Some (B 0 (Some 2))
  /\ accepts Number (Number, B 2 (Some 2)) twice = true.
Proof. split; reflexivity. Qed.

(* ---- 4. accepted by refinement, rejected by the old check; assertion in a
        continuation after Self with a local holding the original input ---- *)
Definition later :=
  LetIn Input (TupleCases loose (Lit (Num 7))
    (Then Self (Then (Var 1) (AssertOne zeroEach)))).
Example later_finite : verifyThrough Tuple N1 [] later 40 = true.
Proof. vm_compute. reflexivity. Qed.
Example later_old : accepts Tuple N1 later = false.
Proof. reflexivity. Qed.
Example later_run : run 4 later (Tup [4;5;6]) = ret (Num 4).
Proof. reflexivity. Qed.

(* ---- 5. table vs reference outside descent ---- *)
Example table_differs :
  indexCounts (compileSizes [] (Or Self (Lit (Num 1)))) 3 = B 1 None /\
  referenceCounts (compileSizes [] (Or Self (Lit (Num 1)))) 3 = B 4 None.
Proof. split; reflexivity. Qed.

(* ---- 6. non-total bodies are never certified, whatever the proof ---- *)
Lemma certified_descends d q ctx b : Certified d q ctx b -> descends (compileSizes ctx b) = true.
Proof.
  intros [T|R].
  - apply andb_true_iff in T. tauto.
  - specialize (R 0). unfold row in R. rewrite !andb_true_iff in R. tauto.
Qed.
```
