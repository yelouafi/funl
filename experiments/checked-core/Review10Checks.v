(* Executable comparisons with REVIEW-10, all under Number -> (Any, optional).
   Every positive result covers every input, including every numeric payload. *)
Require Import Core Erasure Termination ShapeCounts Relational Review8Checks RankedChecks
  Symbolic Safety BinaryCounts Review9Checks
  CallPaths SharedWorlds PathLaws.
From Coq Require Import List Bool Arith Lia NArith.
Import ListNotations.

Definition guarded := guardedUse Self.
Definition splitGuard := Cases signature guarded guarded.
Definition predecessor := Cases signature (Fail Number) Input.
Definition proveAll es := forallb (fun e =>
  match decideOpen e with Some true => true | _ => false end) es.

Example spine :
  verify 0 Number signature [] (Then splitGuard Input) = None /\
  proveAll [ splitGuard; Then Input splitGuard; Then splitGuard Input;
    Or splitGuard (Fail Number); Or (Fail Number) splitGuard;
    LetIn splitGuard (Var 0); One splitGuard; One (One splitGuard) ] = true.
Proof. vm_compute. auto. Qed.

Example regrouping :
  proveAll [mixedProof; Then mixedProof Input;
    Then (Then Inc predecessor) guarded; Then Inc (Then predecessor guarded);
    Then (Or incDec (Fail Number)) guarded;
    Or (Then incDec guarded) (Then (Fail Number) guarded)] = true.
Proof. vm_compute. reflexivity. Qed.

(* A number returned by a call may itself be a key of unknown magnitude. *)
Definition dynamic := Then (Then Self FilterNum) guarded.
Definition twiceInput := LetIn Input (AddVar 0).
Example shared_numbers :
  verify 0 Number signature [] dynamic = None /\
  proveAll [chain; dynamic; Then twiceInput guarded;
    guardedUse (Then incDec Self); guardedUse (Then plusZero Self);
    Then Inc requirePred; Then Self (One (Or Input Input))] = true.
Proof. vm_compute. auto. Qed.
Corollary dynamic_all_depths d : legal (run d dynamic).
Proof. apply (decision_closed defaults). vm_compute. reflexivity. Qed.

Example different_keys :
  decideOpen (guardedUse atZero) = Some false /\
  decideOpen (guardedUse (atLiteral 3)) = Some false /\
  decideOpen (guardedUse (Then Inc Self)) = Some false /\
  decideOpen (Then plusZero requirePred) = Some false.
Proof. vm_compute. auto. Qed.

Example demanded_observations :
  decideOpen (Or Self Self) = Some false /\
  decideOpen (One (Or Self Self)) = Some true /\
  decideOpen (All (Then Self FilterNum)) = Some true /\
  decideOpen (All Self) = Some false /\
  decideOpen (AssertOne Self) = Some false /\
  decideOpen (Fail Tuple) = Some true /\
  decideOpen (Then (Lit (Tup [])) Inc) = Some false.
Proof. vm_compute. repeat split. Qed.

(* The function tested at zero may be wholly different at one. *)
Example replay_input :
  option_map input (witness defaults (program (guardedUse atZero))) = Some 1.
Proof. vm_compute. reflexivity. Qed.

(* Evidence must survive under nested binders, cases and consumers. *)
Example nested trials a b c :
  let wrap := fun e => All (LetIn Self (Cases signature (One e) (AssertOne e))) in
  decideWith trials (wrap (Then (Or a b) c)) =
  decideWith trials (wrap (Or (Then a c) (Then b c))).
Proof.
  intro wrap. apply (verdict_in_context _ _ _ wrap); [apply path_distribution|].
  unfold wrap. repeat constructor.
Qed.

(* A split and a call use the same zero test. Reconstructing a
   successor in the positive arm also recovers the same address. *)
Definition rebuild := Cases signature (Lit (Num 0)) Inc.
Example split_aliases :
  decideOpen (Cases signature (guardedUse atZero) guarded) = Some true /\
  decideOpen (guardedUse (Then rebuild Self)) = Some true.
Proof. vm_compute. auto. Qed.

(* The positive and negative searches have different limitations. *)
Definition wrongAfterTwo :=
  Cases signature (Fail Number)
    (Cases signature (Fail Number) (Then (Lit (Tup [])) Inc)).
Example witness_limit :
  decideWith (trialsThrough 1) wrongAfterTwo = None /\
  decideOpen wrongAfterTwo = Some false /\
  decideOpen probe = Some false /\
  decideOpen eachDead = None /\ verify 0 Number signature [] eachDead = Some true.
Proof. vm_compute. repeat split. Qed.

(* Two arithmetically equal keys that the original representation can
   separate. An infeasible bad path must never become a refutation. *)
Definition leftSum := LetIn Input (Then Inc (AddVar 0)).
Definition rightSum := LetIn Inc (AddVar 0).
Definition sumGuard :=
  LetIn (Then leftSum (Then Self FilterNum)) (Then rightSum (Then Self Inc)).
Lemma sum_guard_safe : universal sumGuard.
Proof.
  intros call L [n|xs] X; [|contradiction].
  cbn [sumGuard leftSum rightSum evalIn addLocal nth_error ret bind append].
  rewrite (Nat.add_comm n (S n)).
  pose proof (repeated_safe _ L (Num (S n + n)) I) as H.
  unfold guardedUse in H. cbn [evalIn] in H.
  assert (U : forall s, append s Done = s) by (induction s; simpl; congruence).
  rewrite U. destruct (call (Num (S n + n))) as [| | |[m|xs] r]; try exact H.
  cbn [bind append ret]. now rewrite U.
Qed.
Example normalized_sums :
  covered sumGuard = true /\ decideOpen sumGuard = Some true /\
  covered eachDead = false /\ covered dynamic = true.
Proof. vm_compute. auto. Qed.

(* Count the leaves of the same traversal used by proves. *)
Fixpoint requests (step : nat -> nat) depth :=
  match depth with
  | 0 => Fail Number
  | S k => Or (Then (Lit (Num (step k))) Self) (requests step k)
  end.
Definition leafCount step d := leaves (program (requests step d)).
Example repeated_vs_distinct :
  leafCount (fun _ => 0) 12 = 6 /\
  leafCount (fun n => n) 1 = 6 /\
  leafCount (fun n => n) 2 = 21 /\
  leafCount (fun n => n) 3 = 66 /\
  leafCount (fun n => n) 5 = 606.
Proof. vm_compute. repeat split. Qed.

Theorem agrees_with_verify trials anchor e b c :
  decideWith trials e = Some b ->
  verify anchor Number signature [] e = Some c -> b = c.
Proof.
  intros A B. apply Bool.eq_true_iff_eq.
  rewrite (decision_exact _ _ _ A). exact (iff_sym (safety_exact _ _ _ _ B)).
Qed.

(* Finding 4. Both occurrences use the same literal, outside the
   default range of exceptional keys used for finding witnesses. *)
Definition twice3 := LetIn (Then (atLiteral 3) FilterNum) (Then (atLiteral 3) Inc).
Example literal_sharing :
  decideOpen twice3 = Some true /\
  decideOpen (guardedUse (atLiteral 3)) = Some false.
Proof. vm_compute. auto. Qed.

(* The raw plans distinguish equal runs. Refinement recovers this equality. *)
Definition sameSum :=
  LetIn (Then leftSum (Then Self FilterNum)) (Then leftSum (Then Self Inc)).
Theorem arithmetic_boundary :
  (forall call env x, evalIn call env sameSum x = evalIn call env sumGuard x) /\
  decidePlan defaults (rawProgram sameSum) = Some true /\
  decidePlan defaults (rawProgram sumGuard) = None /\
  decideOpen sameSum = Some true /\ decideOpen sumGuard = Some true.
Proof.
  split.
  - intros call env [n|xs]; [|reflexivity].
    cbn [sameSum sumGuard leftSum rightSum evalIn addLocal nth_error ret append bind].
    now rewrite (Nat.add_comm n (S n)).
  - vm_compute. auto.
Qed.

(* Finding 5. Factor the review's count consistency proof through the
   closed safety property shared by the two checkers. *)
Lemma closed_count_consistent q u e n i :
  (forall d, meets q (run d e (Num n))) -> count u e n = Count i ->
  lo (snd q) <= N.to_nat i /\ capped (hi (snd q)) (N.to_nat i).
Proof.
  intros M Ct. specialize (M (S n)).
  destruct (count_total u e n i Ct (S n)) as [[_ [Lo Hi]] Cm].
  specialize (Cm (Nat.lt_succ_diag_r n)).
  destruct M as [_ [L H]]. specialize (L Cm). specialize (Lo Cm).
  unfold Sizes.exactly in Lo, Hi. simpl in Lo, Hi.
  assert (E : size (run (S n) e (Num n)) = N.to_nat i) by lia.
  rewrite <- E. split; assumption.
Qed.
Theorem verify_count_consistent anchor q u e n i :
  verify anchor Number q [] e = Some true -> count u e n = Count i ->
  lo (snd q) <= N.to_nat i /\ capped (hi (snd q)) (N.to_nat i).
Proof.
  intro V. apply closed_count_consistent. intro d.
  exact (verify_closed _ _ _ _ _ V [] (Forall2_nil _) d (Num n) I).
Qed.
Theorem decision_count_consistent trials u e n i :
  decideWith trials e = Some true -> count u e n = Count i -> N.to_nat i <= 1.
Proof.
  intros V C. exact (proj2 (closed_count_consistent signature u e n i
    (fun d => decision_closed _ _ V d (Num n) I) C)).
Qed.

(* The review also asked whether a sweep refutation survives closing. *)
Lemma finished_unchanged s t : finished s -> extendsTrace s t -> s = t.
Proof. intros F E. induction E; simpl in *; try contradiction; auto. f_equal. tauto. Qed.

(* A sweep refutation has a single input that fails under every call
   implementation, since the failing observation is already terminal. *)
Theorem sweep_refutes_every_call q e : sweep q e = Some false ->
  exists n, n <= budget e /\ forall call, ~ meets q (evalIn call [] e (Num n)).
Proof.
  unfold sweep. rewrite through_false. intros [n [L F]].
  exists n. split; [exact L|]. intro call. unfold inspectPrefix in F.
  destruct (terminal _) eqn:T; try discriminate. apply terminal_spec in T.
  rewrite <- (finished_unchanged _ _ T (eval_mono e stop call (fun _ => fill _) [] _)).
  intro M. assert (Y : satisfies q (observe (prefix e n)) = true).
  { apply satisfies_spec. split; [eapply safe_finished; [exact (proj1 M)|exact T]|exact M]. }
  congruence.
Qed.
Corollary sweep_refutes_closed q e : sweep q e = Some false ->
  exists n, n <= budget e /\ forall d, ~ meets q (run (S d) e (Num n)).
Proof.
  intro F. destruct (sweep_refutes_every_call _ _ F) as [n [L A]].
  exists n. split; [exact L|]. intro d. exact (A (run d e)).
Qed.

Print Assumptions spine.
Print Assumptions regrouping.
Print Assumptions shared_numbers.
Print Assumptions dynamic_all_depths.
Print Assumptions different_keys.
Print Assumptions demanded_observations.
Print Assumptions replay_input.
Print Assumptions nested.
Print Assumptions split_aliases.
Print Assumptions witness_limit.
Print Assumptions sum_guard_safe.
Print Assumptions normalized_sums.
Print Assumptions repeated_vs_distinct.
Print Assumptions agrees_with_verify.
Print Assumptions literal_sharing.
Print Assumptions arithmetic_boundary.
Print Assumptions verify_count_consistent.
Print Assumptions decision_count_consistent.
Print Assumptions sweep_refutes_every_call.
Print Assumptions sweep_refutes_closed.
