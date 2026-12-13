(* Numeric arguments are the keys, regardless of how they were computed.
   This is the same ordered analysis with two different sources of
   information about calls. *)
Require Import Core Erasure Sizes Refinement Relational Batches.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Definition keyed (f : nat -> effect) t :=
  match t with Constant k => f k | _ => Unknown end.
Definition row e n f := analyze (keyed f) e [] (Constant n).

(* Entry is unused here. Fix its interpretation uniformly so earlier
   results can be reused across ranks without changing their meaning. *)
Lemma row_sound e n f call :
  (forall k, models 0 (f k) (call (Num k))) ->
  models 0 (row e n f) (evalIn call [] e (Num n)).
Proof.
  intro H. unfold row. apply analyze_sound; [|constructor|reflexivity].
  intros t v T. destruct t,v; simpl in *; try contradiction; subst; auto; constructor.
Qed.

(* First question. What if all we know is the optional call contract?
   The finite list selects which arguments to track. Repeated keys
   still have one value. Unselected calls have an unknown effect. *)
Definition assignment := nat -> option reply.
Definition assign k r (f : assignment) : assignment :=
  fun j => if j =? k then Some r else f j.
Definition consult (f : assignment) k :=
  match f k with Some r => observation r | None => Unknown end.
Fixpoint assignments (keys : list nat) (test : assignment -> option bool) :=
  match keys with
  | [] => test (fun _ => None)
  | k :: rest => everyReply (fun r => assignments rest (fun f => test (assign k r f)))
  end.

Lemma assignments_cover keys call : legal call ->
  forall test, assignments keys test = Some true ->
    exists f, test f = Some true /\ forall k, models 0 (consult f k) (call (Num k)).
Proof.
  intro L. induction keys as [|k rest IH]; intros test E.
  - exists (fun _ => None). split; [exact E|intro j; constructor].
  - cbn [assignments] in E. rewrite every_true in E.
    destruct (cover 0 _ (L (Num k) I)) as [r R].
    destruct (IH _ (E r)) as [f [T M]].
    exists (assign k r f). split; [exact T|]. intro j.
    unfold consult, assign. destruct (j =? k) eqn:D; [|apply M].
    apply Nat.eqb_eq in D. now subst.
Qed.

Lemma assignments_witness keys : forall test,
  assignments keys test = Some false -> exists f, test f = Some false.
Proof.
  induction keys as [|k rest IH]; intros test E.
  - now exists (fun _ => None).
  - cbn [assignments] in E. apply every_false in E as [r R].
    destruct (IH _ R) as [f F]. now exists (assign k r f).
Qed.

Definition implement (f : assignment) x :=
  match x with
  | Num k => match f k with Some r => representative r | None => Done end
  | Tup _ => Done
  end.
Lemma implement_legal f : legal (implement f).
Proof.
  intros [k|xs] T; [|contradiction]. simpl. destruct (f k).
  - apply representative_legal.
  - exact (representative_legal Empty).
Qed.
Lemma implement_models f k : models 0 (consult f k) (implement f (Num k)).
Proof. unfold consult, implement. destruct (f k); [apply representative_models|constructor]. Qed.

Definition openAt keys e n :=
  assignments keys (fun f => within (row e n (consult f))).
Definition universalAt e n :=
  forall call, legal call -> meets signature (evalIn call [] e (Num n)).

Theorem openAt_witness keys e n : openAt keys e n = Some false ->
  exists call, legal call /\ ~ meets signature (evalIn call [] e (Num n)).
Proof.
  unfold openAt. intro E. destruct (assignments_witness keys _ E) as [f T].
  exists (implement f). split; [apply implement_legal|]. intro M.
  pose proof (proj2 (within_spec _ _ _ _ (row_sound e n _ _ (implement_models f)) T) M).
  discriminate.
Qed.

Theorem openAt_exact keys e n b :
  openAt keys e n = Some b -> (b = true <-> universalAt e n).
Proof.
  unfold openAt. destruct b; intro E.
  - split; [|reflexivity]. intros _ call L.
    destruct (assignments_cover keys call L _ E) as [f [T M]].
    exact (proj1 (within_spec _ _ _ _ (row_sound e n _ _ M) T) eq_refl).
  - split; [discriminate|]. intro U.
    destruct (openAt_witness keys e n E) as [call [L M]]. exfalso. exact (M (U _ L)).
Qed.

Theorem keys_agree left right e n b c :
  openAt left e n = Some b -> openAt right e n = Some c -> b = c.
Proof.
  intros L R. pose proof (openAt_exact _ _ _ _ L). pose proof (openAt_exact _ _ _ _ R).
  destruct b,c; intuition discriminate.
Qed.

(* Second question. What follows from the actual recursive definition?
   Start with no information. Publish row n only after computing it
   against rows strictly below n. A missing row means Unknown, never
   failure, a fault or a promise that recursion will terminate. *)
Fixpoint history e n : nat -> effect :=
  match n with
  | 0 => fun _ => Unknown
  | S k => let prev := history e k in
           let next := row e k prev in
           fun j => if j =? k then next else prev j
  end.
Definition ranked e n := row e n (history e n).

Lemma history_sound e n : forall depth, n <= depth ->
  forall k, models 0 (history e n k) (run depth e (Num k)).
Proof.
  induction n as [|n IH]; intros depth D k; [constructor|].
  destruct depth as [|depth]; [lia|]. cbn [history]. destruct (k =? n) eqn:E.
  - apply Nat.eqb_eq in E. subst k. apply row_sound. apply IH. lia.
  - apply IH. lia.
Qed.
Theorem ranked_sound e n depth : n < depth ->
  models 0 (ranked e n) (run depth e (Num n)).
Proof.
  destruct depth as [|depth]; [lia|]. intro D. apply row_sound. apply history_sound. lia.
Qed.

(* Use the same measurement as for a repeating stream. An exact batch
   here certifies an exhausted computation at every sufficient depth. *)
Definition countRow u e n := measure u (ranked e n).
Theorem countRow_spec u e n depth : n < depth ->
  tallySpec u (run depth e (Num n)) (countRow u e n).
Proof. intro D. exact (measure_sound _ _ _ u (ranked_sound _ _ _ D)). Qed.

Theorem ranked_total u e n m : countRow u e n = Batch m ->
  forall depth, good u (exactly m) (run depth e (Num n)) /\
                (n < depth -> complete (run depth e (Num n))).
Proof.
  intros E depth.
  assert (G : forall d, n < d ->
    good u (exactly m) (run d e (Num n)) /\ complete (run d e (Num n))).
  { intros d D. pose proof (countRow_spec u e n d D) as H.
    rewrite E in H. destruct H as [C [A M]].
    split; [split; [exact A|unfold counted, exactly; simpl; lia]|exact C]. }
  split.
  - eapply good_prefix; [apply more_fuel_le with (m := S (n+depth)); lia|].
    apply G. lia.
  - intro D. apply G. exact D.
Qed.

(* Pointwise equality suffices. No functional extensionality axiom. *)
Lemma sequence_ext a k h : (forall t, k t = h t) -> sequence a k = sequence a h.
Proof. intro E. induction a; simpl; auto. now rewrite E, IHa. Qed.
Lemma analyze_ext calls calls' : (forall t, calls t = calls' t) ->
  forall e ctx t, analyze calls e ctx t = analyze calls' e ctx t.
Proof.
  intro E. induction e; intros ctx u; cbn [analyze]; try reflexivity;
    try solve [apply E | now rewrite IHe | now rewrite IHe1, IHe2 |
      rewrite IHe1; apply sequence_ext; auto].
  destruct u as [|[|k]| |]; auto.
Qed.
Lemma row_ext e n f g : (forall k, f k = g k) -> row e n f = row e n g.
Proof. intro H. apply analyze_ext. intros [|k| |]; auto. apply H. Qed.

(* The recurrence can be solved symbolically. A proof of its equation
   once for arbitrary n covers all ranks, with no finite test cutoff. *)
Definition below (answer : nat -> effect) n k :=
  if k <? n then answer k else Unknown.
Lemma history_lookup e n k : history e n k = below (ranked e) n k.
Proof.
  unfold below. induction n as [|n IH]; cbn [history].
  - destruct (Nat.ltb_spec k 0); [lia|reflexivity].
  - destruct (k =? n) eqn:E.
    + apply Nat.eqb_eq in E. subst. destruct (Nat.ltb_spec n (S n)); [reflexivity|lia].
    + apply Nat.eqb_neq in E. rewrite IH.
      destruct (Nat.ltb_spec k n), (Nat.ltb_spec k (S n)); auto; lia.
Qed.
Theorem ranked_equation e n : ranked e n = row e n (below (ranked e) n).
Proof. apply row_ext. intro k. apply history_lookup. Qed.

Theorem solve_rows e answer :
  (forall n, row e n (below answer n) = answer n) ->
  forall n, ranked e n = answer n.
Proof.
  intros H n. induction n using lt_wf_ind. rewrite ranked_equation, <- H.
  apply row_ext. intro k. unfold below. destruct (k <? n) eqn:E; auto.
  apply H0. now apply Nat.ltb_lt.
Qed.

Theorem ranked_congruent e f : equivalent e f -> forall n, ranked e n = ranked f n.
Proof.
  intros E. apply solve_rows. intro n. unfold row. rewrite E.
  symmetry. apply ranked_equation.
Qed.

Lemma assignments_ext keys : forall test test',
  (forall f, test f = test' f) -> assignments keys test = assignments keys test'.
Proof.
  induction keys as [|k rest IH]; intros test test' H; simpl; auto.
  apply every_ext. intro r. apply IH. auto.
Qed.
Theorem openAt_congruent keys e f n :
  equivalent e f -> openAt keys e n = openAt keys f n.
Proof.
  intro E. apply assignments_ext. intro a. unfold row. now rewrite E.
Qed.

(* A different kind of coherence. If both computations are decided,
   equality of concrete searches at depth n+1 forces equal tallies. *)
Theorem countRow_coherent u e f n :
  run (S n) e (Num n) = run (S n) f (Num n) ->
  countRow u e n <> Undetermined -> countRow u f n <> Undetermined ->
  countRow u e n = countRow u f n.
Proof.
  intros R D F. pose proof (countRow_spec u e n (S n) (Nat.lt_succ_diag_r n)) as A.
  pose proof (countRow_spec u f n (S n) (Nat.lt_succ_diag_r n)) as B.
  rewrite R in A. destruct (countRow u e n), (countRow u f n); simpl in *;
    intuition congruence.
Qed.

Print Assumptions openAt_witness.
Print Assumptions openAt_exact.
Print Assumptions keys_agree.
Print Assumptions ranked_sound.
Print Assumptions ranked_total.
Print Assumptions solve_rows.
Print Assumptions ranked_congruent.
Print Assumptions openAt_congruent.
Print Assumptions countRow_coherent.
