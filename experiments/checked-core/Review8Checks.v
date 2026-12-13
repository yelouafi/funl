(* Checks for REVIEW-8 and examples for the shared effect analysis. *)
Require Import Core Erasure Sizes Termination Productivity Checks Branching
  ShapeCounts FilterCoherence Review7Checks Relational Batches Projections.
From Coq Require Import List Bool Arith Lia.
Import ListNotations.

(* The two progress checks are comparable on their common scheme. *)
Lemma atom_count d q ctx g u a :
  emits g = true -> inferIn d q ctx g d = Some (u,a) ->
  guarded Exhaust g = true /\ a = single.
Proof.
  destruct g; simpl; try discriminate; intros _ E;
    repeat match type of E with
    | context [match ?x with _ => _ end] => destruct x
    end; inversion E; auto.
Qed.

Theorem productive_repeatable d q ctx g :
  productiveIn d q ctx (Or g Self) = true -> repeatable d q ctx g = true.
Proof.
  unfold productiveIn, repeatable. rewrite !andb_true_iff. intros [A P].
  split; [exact A|].
  unfold compileSizes in P. simpl in P. rewrite andb_false_r in P. simpl in P.
  destruct (emits g) eqn:E; [|rewrite andb_false_r in P; discriminate].
  unfold acceptsIn in A. apply andb_true_iff in A as [_ A].
  cbn [inferIn inferNode] in A. unfold emitsHere.
  destruct (inferIn d q ctx g d) as [[u b]|] eqn:B; try discriminate.
  destruct (atom_count _ _ _ _ _ _ E B) as [F ->]. now rewrite F.
Qed.

Example strict_on_repetition :
  repeatable Number (Number,many) [] (Then Input Input) = true /\
  productive Number (Number,many) (Or (Then Input Input) Self) = false.
Proof. split; reflexivity. Qed.

Theorem repeatable_meets_lower d q ctx fixed g :
  Forall2 has ctx fixed -> repeatable d q ctx g = true ->
  forall x, has d x -> lo (snd q) <= size (runIn fixed (lo (snd q)) (Or g Self) x).
Proof. intros V A x H. exact (repeatable_progress _ _ _ _ _ V A x H _). Qed.

Theorem all_positive_blocked n k : run k blocked (Num (S n)) = Cut.
Proof.
  revert n. induction k as [|k IH]; intros n; [reflexivity|].
  change (append (bind (collect (run k blocked (Num n))) (fun _ => ret (Num 0)))
                 (run k blocked (Num (S n))) = Cut).
  destruct n; [rewrite collect_never_done|rewrite IH]; reflexivity.
Qed.

(* Merely swapping the lower-bound test in repeatable still leaves the
   old shape/acceptance gate. Both guard profiles are exactly numeric. *)
Definition widenedGuard := Or Input (Fail Tuple).
Example lower_alone_insufficient :
  sameProfile widenedGuard Input /\
  verdict Number (Number,single) [] widenedGuard = Some true /\
  accepts Number (Number,many) (Or widenedGuard Self) = false /\
  repeatable Number (Number,many) [] Input = true.
Proof. split; [apply or_right_unit|repeat split; reflexivity]. Qed.

(* A challenge to the proposed exactness criterion for an open body.
   Calls are functions, so two requests at the same input must agree.
   A result may be a number, a tuple, or no answer. Partial prefixes
   ending in Cut are permitted too. *)

(* LetIn leaves the original input in place for the second expression.
   The first call has to produce a number before we reach the second. *)
Definition guardedUse e := LetIn (Then Self FilterNum) (Then e Inc).
Definition atZero := Then (Lit (Num 0)) Self.

Theorem repeated_safe : universal (guardedUse Self).
Proof.
  intros call L x X. specialize (L x X).
  unfold guardedUse. cbn [evalIn].
  destruct (call x) as [| | |[n|xs] [| | |v rest]];
    unfold meets, signature, good, counted, optional in *; simpl in *; intuition lia.
Qed.

Definition distinguish x :=
  match x with Num 0 => ret (Tup []) | _ => ret (Num 1) end.
Lemma legal_distinguish : legal distinguish.
Proof.
  intros [[|n]|xs] H; unfold meets, signature, good, counted, optional; simpl; intuition lia.
Qed.
Theorem changed_unsafe : ~ universal (guardedUse atZero).
Proof.
  intro S. specialize (S distinguish legal_distinguish (Num 1) I).
  change (good Any optional Wrong) in S. exact (proj1 S).
Qed.

(* At each input, both possible second calls have precisely the same
   set of traces across legal functions. Abstracting these sets separately
   loses the dependence on the function already used in the first call. *)
Definition possible e x s := exists call, legal call /\ evalIn call [] e x = s.
Lemma second_calls_match x s : has Number x ->
  (possible Self x s <-> possible atZero x s).
Proof.
  intro X. assert (Z : forall call, evalIn call [] atZero x = call (Num 0)).
  { intro call. change (append (call (Num 0)) Done = call (Num 0)).
    induction (call (Num 0)); simpl; congruence. }
  split; intros [call [H E]].
  - exists (fun _ => call x). split; [intros y Y; exact (H x X)|now rewrite Z].
  - rewrite Z in E. exists (fun _ => call (Num 0)).
    split; [intros y Y; exact (H (Num 0) I)|exact E].
Qed.

Theorem independent_observations_insufficient {A : Type}
  (summary : expr -> A) (checkContext : A -> bool) :
  (forall e f, (forall x s, has Number x ->
      (possible e x s <-> possible f x s)) -> summary e = summary f) ->
  ~ (forall e, checkContext (summary e) = true <-> universal (guardedUse e)).
Proof.
  intros Ext Exact. apply changed_unsafe. apply (proj1 (Exact atZero)).
  rewrite <- (Ext Self atZero second_calls_match).
  exact (proj2 (Exact Self) repeated_safe).
Qed.

Example old_rejection :
  accepts Number signature (guardedUse Self) = false /\
  accepts Number signature (guardedUse atZero) = false.
Proof. split; reflexivity. Qed.

(* Fixed arguments can be polymorphic in kind. Quantify independently
   over the two representative kinds for each Any slot. *)
Fixpoint everyKind (ctx : list shape) (test : list kind -> bool) :=
  match ctx with
  | [] => test []
  | s :: rest => checkKinds s (fun t => everyKind rest (fun ts => test (t :: ts)))
  end.

Lemma everyKind_spec ctx : forall test,
  everyKind ctx test = true <->
  forall fixed, Forall2 has ctx fixed -> test (map kindOf fixed) = true.
Proof.
  induction ctx as [|s ctx IH]; intro test; cbn [everyKind].
  - split; [intros E fixed V; now inversion V|intro H; exact (H [] (Forall2_nil _))].
  - rewrite kinds_spec. split.
    + intros H fixed V. inversion V as [|a y xs ys Y Rest]; subst.
      exact (proj1 (IH _) (H y Y) ys Rest).
    + intros H x X. apply (proj2 (IH _)). intros env V. apply (H (x::env)). now constructor.
Qed.

Definition verified d q e ts :=
  match verdict d q ts e with Some true => true | _ => false end.
Lemma verified_spec d q e ts :
  verified d q e ts = true <-> verdict d q ts e = Some true.
Proof. unfold verified. destruct (verdict d q ts e) as [[|]|]; intuition discriminate. Qed.

Theorem fixed_exact d q ctx e n :
  everyKind ctx (verified d q e) = true <->
  forall fixed, Forall2 has ctx fixed ->
    supported e = true /\
    forall x, has d x -> complete (runIn fixed (S n) e x) /\ meets q (runIn fixed (S n) e x).
Proof.
  rewrite everyKind_spec. split; intros H fixed V; specialize (H fixed V).
  - apply (proj1 (verdict_exact d q fixed e n)). now apply verified_spec.
  - apply verified_spec. now apply (proj2 (verdict_exact d q fixed e n)).
Qed.

(* Strengthen countAt_verdict: a single success at ANY rank suffices
   for the supported fragment, including arbitrary fixed arguments.
   Reduce to rank zero and use a witness of each input kind. *)
Theorem one_rank_suffices d q ctx body r b :
  supported body = true -> countAt d q ctx body r = Some b ->
  everyKind ctx (verified d q body) = true.
Proof.
  intros S H. destruct (countAt_through _ _ _ _ _ _ H 0 (Nat.le_0_l _)) as [a A].
  apply everyKind_spec. intros fixed V. apply verified_spec.
  unfold verdict. rewrite S. f_equal. apply kinds_spec. intros x X.
  set (w := witness (kindOf x)).
  assert (W : has d w) by (unfold w; destruct x,d; exact X).
  assert (R : rank w = 0) by (unfold w; destruct x; reflexivity).
  destruct (countAt_sound _ _ _ _ _ V _ _ A w 1 W R) as [M [_ C]].
  assert (E : satisfies q (observe (runIn fixed 1 body w)) = true).
  { apply satisfies_spec. split; [apply C; lia|exact M]. }
  cbn [runIn] in E. rewrite (profile_exact _ S) in E.
  unfold w in E. now rewrite witness_kind in E.
Qed.

Print Assumptions productive_repeatable.
Print Assumptions strict_on_repetition.
Print Assumptions repeatable_meets_lower.
Print Assumptions all_positive_blocked.
Print Assumptions lower_alone_insufficient.
Print Assumptions repeated_safe.
Print Assumptions changed_unsafe.
Print Assumptions independent_observations_insufficient.
Print Assumptions fixed_exact.
Print Assumptions one_rank_suffices.

(* All three spellings call the same function on the same value.
   The second argument to LetIn sees the binding and the original input. *)
Example shared_key :
  openCheck 0 (guardedUse Self) = Some true /\
  openCheck 0 (guardedUse (Then Input Self)) = Some true /\
  openCheck 0 (guardedUse (LetIn Input (Then (Var 0) Self))) = Some true /\
  openCheck 0 (guardedUse atZero) = Some false.
Proof. repeat split; reflexivity. Qed.

Example concrete_violation :
  legal (realize 0 NumberDone TupleDone) /\
  evalIn (realize 0 NumberDone TupleDone) [] (guardedUse atZero) (Num 1) = Wrong.
Proof. split; [apply realize_legal|reflexivity]. Qed.

(* A counterexample to the interface is not a fault in the closed
   definition. Neither body gets past the very first recursive call. *)
Theorem closed_guarded_cut e k x : run k (guardedUse e) x = Cut.
Proof.
  induction k; [reflexivity|].
  change (bind (bind (run k (guardedUse e) x)
    (evalIn (run k (guardedUse e)) [] FilterNum))
    (fun v => evalIn (run k (guardedUse e)) [v] (Then e Inc) x) = Cut).
  now rewrite IHk.
Qed.

(* Once numeric constants survive arithmetic, both forms check. *)
Definition computedZero :=
  LetIn (Lit (Num 0)) (Then (Lit (Num 0)) (Then (AddVar 0) Self)).
Example computed_constant :
  (forall call env x, evalIn call env computedZero x = evalIn call env atZero x) /\
  openCheck 0 computedZero = Some true /\ openCheck 0 atZero = Some true.
Proof.
  split; [|split; reflexivity].
  intros call env x. simpl. induction (call (Num 0)); simpl; congruence.
Qed.

(* An unsplit Entry still loses its identity under arithmetic. *)
Definition computedEntry := LetIn (Lit (Num 0)) (Then (AddVar 0) Self).
Example origin_loss k :
  (forall call env n, evalIn call env computedEntry (Num n) = call (Num n)) /\
  openCheck k computedEntry = None /\ openCheck k Self = Some true.
Proof.
  split; [|split; reflexivity].
  intros call env n. simpl. rewrite Nat.add_0_r.
  induction (call (Num n)); simpl; congruence.
Qed.

(* Demand, order, and scope. There is no global scope claim. *)
Definition mixed := Or (Lit (Num 0)) (Lit (Tup [])).
Example first_observes_order :
  openCheck 0 (Then (One mixed) Inc) = Some true /\
  openCheck 0 (Then (One (Or (Lit (Tup [])) (Lit (Num 0)))) Inc) = Some false /\
  openCheck 0 (AssertOne mixed) = Some false.
Proof. repeat split; reflexivity. Qed.
Example prefix_and_failure :
  openCheck 0 (One Input) = openCheck 0 Input /\
  openCheck 0 (Then (Fail Number) Self) = Some true /\
  openCheck 0 (One (Or Input Each)) = Some true /\
  openCheck 0 (Then (Fail Tuple) (Var 5)) = Some true /\
  openCheck 0 (Then (Var 5) (Fail Tuple)) = Some false /\
  openCheck 0 (Or Input (Or Input Each)) = Some false /\
  openCheck 0 (One Each) = None.
Proof. repeat split; reflexivity. Qed.

Example guard_comparison :
  batchSize Number merged = Batch 1 /\
  batchSize Number separate = Batch 1 /\
  batchSize Number widenedGuard = Batch 1 /\
  batchSize Number (One (Or Input Self)) = Batch 1 /\
  batchSize Number (Or Input Self) = NoBatch /\
  batchSize Number (Fail Any) = Batch 0 /\
  batchSize Number collector = Undetermined /\
  batchSize Number (Or Input Input) = Batch 2.
Proof. repeat split; reflexivity. Qed.
Example eight_batches :
  map (batchSize Number) sample_guards = repeat (Batch 1) 8.
Proof. reflexivity. Qed.

Theorem merged_stream n k :
  safe Number (run k (Or merged Self) (Num n)) /\
  size (run k (Or merged Self) (Num n)) = k.
Proof.
  pose proof (repeated_size Number merged 1 eq_refl n k) as H. now rewrite Nat.mul_1_r in H.
Qed.

Print Assumptions shared_key.
Print Assumptions closed_guarded_cut.
Print Assumptions origin_loss.
Print Assumptions merged_stream.

(* The second key is a precision choice. No literal is privileged. *)
Definition atLiteral k := Then (Lit (Num k)) Self.
Theorem chosen_key k :
  openCheck k (guardedUse Self) = Some true /\
  openCheck k (guardedUse (atLiteral k)) = Some false /\
  openCheck (S k) (guardedUse (atLiteral k)) = None.
Proof.
  assert (D : (k =? S k) = false) by (apply Nat.eqb_neq; lia).
  unfold openCheck, everyReply, guardedUse, atLiteral, replies.
  unfold table. cbn [fold_right analyze sequence choice unitEffect]. rewrite Nat.eqb_refl, D.
  repeat split; reflexivity.
Qed.
Print Assumptions chosen_key.
