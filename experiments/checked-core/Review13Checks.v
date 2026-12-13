(* Review 13 results on the baseline and the strengthened checker. *)
Require Import Core Relational Review8Checks Symbolic Safety Review9Checks CallPaths SharedWorlds
  PathLaws Review10Checks Feasibility Review11Checks ContractPaths ContractCheck ContractLaws
  Review12Checks StreamBounds StreamInclusion PrefixCoverage.
From Coq Require Import List Arith Bool Lia NArith.
Import ListNotations.

(* ---- 1. The pipeline is a congruence for the 13 laws, not for equal
   open runs. The sweep's extra arithmetic does not survive a context
   that demands a call. ---- *)
Definition afterwards := fun e => Then e Self.
Theorem stage_boundary :
  allRunsEqual s (atThree bad) (atThree Input) /\
  (forall n, prefix (atThree bad) n = prefix (atThree Input) n) /\
  context afterwards /\
  checkContract s (atThree bad) = Some true /\ checkContract s (atThree Input) = Some true /\
  checkContract s (afterwards (atThree bad)) = None /\
  checkContract s (afterwards (atThree Input)) = Some true /\
  coveredFor s (afterwards (atThree bad)) = true /\
  V (afterwards (atThree bad)) = Some true.
Proof.
  assert (R : forall call n, evalIn call [] (atThree bad) (Num n) = evalIn call [] (atThree Input) (Num n)).
  { intros call n. cbn [atThree twiceInput evalIn addLocal nth_error ret bind append].
    destruct (n+n) as [|[|[|[|k]]]] eqn:Q; try reflexivity; lia. }
  split; [intros call n _; apply R|]. split; [intro n; apply R|].
  split; [unfold afterwards; repeat constructor|]. vm_compute. repeat split.
Qed.

(* Replay finding 1 against the exact procedure reviewed. *)
Definition unbounded := [(Number,many); (Number, B 1 None); (Any,many)].
Definition passThrough := [Self; Or Self Self; Or Input Self; Then Self Input; Or Self (Fail Number)].
Example unbounded_regression :
  forallb (fun q => forallb (fun e =>
    match prefixContract q e with None => accepts Number q e | _ => false end) passThrough) unbounded = true /\
  prefixContract (Number,many) (Then Self Inc) = None /\ accepts Number (Number,many) (Then Self Inc) = true /\
  prefixContract (Number,many) (Then Self Self) = None /\ accepts Number (Number,many) (Then Self Self) = true /\
  coveredFor (Number,many) Self = false.
Proof. vm_compute. repeat split. Qed.
(* With a finite cap the same bodies are decided. *)
Example bounded_ok :
  checkContract (Number,single) Self = Some true /\ checkContract (Number,optional) Self = Some true /\
  checkContract (Number, B 2 (Some 2)) Self = Some true /\
  checkContract (Number,single) (Or Self Self) = Some false /\
  checkContract (Number, B 0 (Some 3)) Self = Some true.
Proof. vm_compute. repeat split. Qed.
(* The review’s non-refutation lemma now follows from inclusion too. *)
Theorem accepted_never_refuted q e :
  accepts Number q e = true -> checkContract q e <> Some false.
Proof.
  intros A H.
  pose proof (agrees_verify q (examplesFor q) 0 e false true H
    (verify_includes 0 Number q [] e A)). discriminate.
Qed.

(* ---- 2. Soundness probes on counts and later answers. ---- *)
Example count_probes :
  checkContract (Number, B 2 (Some 2)) (Then Self Self) = Some false /\
  checkContract (Number, B 0 (Some 4)) (Then Self Self) = Some false /\
  checkContract (Number, single) (Then Self Self) = Some true /\
  checkContract (Tuple, single) (All Self) = Some false /\
  checkContract (Number, B 1 None) (One (Or Self (Lit (Num 0)))) = Some true /\
  checkContract (Number, B 1 None) (One Self) = Some true /\
  checkContract (Number, B 2 None) (One Self) = Some false /\
  checkContract (Number, B 3 (Some 3)) (Or (One Self) (Or (One Self) (One Self))) = Some true /\
  checkContract (Any, B 0 (Some 2)) (LetIn (All Self) (Then Self Inc)) = Some false.
Proof. vm_compute. repeat split. Qed.
(* The last refutation is genuine: All faults on a tuple answer. *)
Example all_faults :
  let call := fun _ : value => ret (Tup []) in
  legalFor (Any, B 0 (Some 2)) call /\
  evalIn call [] (LetIn (All Self) (Then Self Inc)) (Num 0) = Wrong.
Proof.
  split; [|reflexivity]. intros x _. unfold meets, good, counted; simpl. intuition lia.
Qed.

(* ---- 3. Positions: (argument, position) is shared across repeats. ---- *)
Definition firstNumber := One (Then Self FilterNum).
Example positions_shared :
  checkContract (Any, B 0 (Some 2)) (LetIn firstNumber (Then firstNumber Inc)) = Some true /\
  coveredFor (Any, B 0 (Some 2)) (LetIn firstNumber (Then firstNumber Inc)) = true.
Proof. vm_compute. repeat split. Qed.

Print Assumptions stage_boundary.
Print Assumptions accepted_never_refuted.

Definition capOne := (Number, optional).
Definition throughTuple := Then firstElement Self.
Definition extra := Or throughTuple (Fail Tuple).

(* A singleton tuple followed by taking its first number returns the input.
   This proof doesn't even need the call implementation to be legal. *)
Theorem same_on_numbers call n :
  evalIn call [] throughTuple (Num n) = evalIn call [] Self (Num n).
Proof. cbn [throughTuple firstElement evalIn bind first items ret collect append]. apply append_done. Qed.

Example capped_gap :
  accepts Number capOne throughTuple = true /\
  sweep capOne throughTuple = None /\
  coveredFor capOne throughTuple = false /\
  prefixContract capOne throughTuple = None /\
  prefixContract capOne Self = Some true /\
  accepts Number capOne extra = false /\
  prefixContract capOne extra = None /\
  law extra throughTuple.
Proof. split; [reflexivity|]. repeat split; try reflexivity; constructor. Qed.

(* Any combination restricted to the two existing sources of approval
   loses even a unit law at a finite cap. *)
Theorem no_accepts_selector (d : expr -> option bool) :
  (forall e, accepts Number capOne e = true -> d e = Some true) ->
  (forall e, accepts Number capOne e = false -> prefixContract capOne e = None -> d e = None) ->
  ~ (forall e, d (Or e (Fail Tuple)) = d e).
Proof.
  intros A N R. specialize (R throughTuple). fold extra in R.
  rewrite (A throughTuple eq_refl), (N extra eq_refl eq_refl) in R. discriminate.
Qed.
Print Assumptions same_on_numbers.
Print Assumptions capped_gap.
Print Assumptions no_accepts_selector.

(* Both contextualized bodies in finding 2 have equal open runs
   and both plans are covered. *)
Example stage_pair :
  allRunsEqual signature (afterwards (atThree bad)) (afterwards (atThree Input)) /\
  coveredFor signature (afterwards (atThree Input)) = true.
Proof.
  split; [|reflexivity]. intros call n L.
  cbn [afterwards evalIn]. now rewrite (proj1 parity_boundary call n L).
Qed.
Print Assumptions stage_pair.

(* Count leaves of full exploration. This measures the symbolic
   search tree, not execution time and not the concrete evaluator. *)
Definition pathsAt := explore (fun _ => 1%N) N.add.
Lemma paths_branch (a : query bool) f g :
  (forall b m, pathsAt m (f b) = pathsAt m (g b)) ->
  forall m, pathsAt m (branch a f) = pathsAt m (branch a g).
Proof.
  unfold pathsAt. intro E. induction a as [b|j k IH]; intro m; simpl; auto.
  destruct (m j); now rewrite !IH.
Qed.
Lemma paths_lift h a : forall m,
  pathsAt m (refinePlan (liftPath h a)) = pathsAt m (refinePlan a).
Proof.
  unfold liftPath. induction a as [p|j k IH]; intro m; [reflexivity|].
  cbn [follow refinePlan]. apply paths_branch. exact IH.
Qed.
Definition work a := pathsAt blank a.
Theorem one_does_not_prune r e :
  work (planFor r (One e)) = work (planFor r e).
Proof. apply paths_lift. Qed.
Definition dependentCalls := Then Self (Then Inc Self).
Definition cost n := work (planFor (Number, B 0 (Some n)) (One dependentCalls)).
Example dependent_cost :
  map cost [1;2;3;4] = [36%N;304%N;3044%N;37964%N].
Proof. vm_compute. reflexivity. Qed.
Print Assumptions one_does_not_prune.
Print Assumptions dependent_cost.

(* The new approvals come from the stream proof, even where no finite
   window can cover the reply. No valid-count hypothesis is required. *)
Theorem self_approved t b :
  streamProof (t,b) Self = true /\ checkContract (t,b) Self = Some true.
Proof.
  assert (P : streamProof (t,b) Self = true).
  { change (fits (t,times b single) (t,b) = true).
    rewrite Review7Checks.times_single. unfold fits; simpl.
    rewrite Erasure.subcount_refl. destruct t; reflexivity. }
  split; [exact P|now apply stream_approval].
Qed.

Example unbounded_recovered :
  forallb (fun q => forallb (fun e =>
    match checkContract q e with Some true => true | _ => false end) passThrough) unbounded = true /\
  checkContract (Number,many) (Then Self Inc) = Some true /\
  checkContract (Number,many) (Then Self Self) = Some true /\
  checkContract (Tuple,many) (Then Self (All Each)) = Some true.
Proof. vm_compute. repeat split. Qed.

(* The last approval requires more than the two old methods together. *)
Example capped_recovered :
  checkContract capOne throughTuple = Some true /\
  checkContract capOne extra = Some true /\
  streamProof capOne extra = true.
Proof. vm_compute. repeat split. Qed.

(* The first answer can be numeric while a later one is a tuple.
   In particular, the stream proof never approves an unseen bad tail. *)
Definition unboundedMixed := sample (Any,many) 0 (fun _ => Give (Num 7) (ret (Tup []))).
Example unsafe_tail :
  checkContract (Any,many) (guardFirst (One Self)) = Some true /\
  streamProof (Any,many) (guardFirst Self) = false /\
  checkContract (Any,many) (guardFirst Self) = None /\
  checkWith [unboundedMixed] (guardFirst Self) = Some false /\
  evalIn (method unboundedMixed) [] (guardFirst Self) (Num 0) = Give (Num 8) Wrong.
Proof. vm_compute. repeat split. Qed.

(* The stream proof bypasses the expensive tree for the whole family. *)
Theorem dependent_fast h :
  let r := (Number,B 0 h) in
  streamProof r (One dependentCalls) = true /\
  checkContract r (One dependentCalls) = Some true.
Proof.
  cbn zeta. assert (P : streamProof (Number,B 0 h) (One dependentCalls) = true).
  { destruct h as [[|n]|]; reflexivity. }
  split; [exact P|now apply stream_approval].
Qed.
Example large_cap :
  checkContract (Number,B 0 (Some 50)) (One dependentCalls) = Some true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions count_probes.
Print Assumptions all_faults.
Print Assumptions positions_shared.
Print Assumptions self_approved.
Print Assumptions unbounded_recovered.
Print Assumptions capped_recovered.
Print Assumptions unsafe_tail.
Print Assumptions dependent_fast.
Print Assumptions large_cap.

(* The stronger proof observes information the prefix plan discards.
   Replacing One Each by Each on a singleton never changes the run.
   It loses the interval proof. Equality of the old two observations
   alone therefore no longer suffices for general contextual rewrites. *)
Definition throughAll := Then (Then (All Input) Each) Self.
Theorem new_boundary :
  runsSame throughTuple throughAll /\
  sameUsing (lookupFor capOne) throughTuple throughAll /\
  prefixContract capOne throughTuple = None /\
  prefixContract capOne throughAll = None /\
  checkContract capOne throughTuple = Some true /\
  checkContract capOne throughAll = None.
Proof.
  split; [intros call env [n|xs]; reflexivity|].
  split; [intros env [k|] w; reflexivity|].
  vm_compute. repeat split.
Qed.
Print Assumptions new_boundary.
