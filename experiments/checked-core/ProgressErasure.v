Require Import Core Erasure Termination Productivity.
From Coq Require Import List Bool.
Import ListNotations.

(* AssertOne preserves the operand's size relation and descent check.
   Its count transfer may differ after erasure. *)
Lemma erase_sizes e : forall ctx g,
  descends (analyze ctx g (erase e)) = descends (analyze ctx g e) /\
  output (analyze ctx g (erase e)) = output (analyze ctx g e).
Proof.
  induction e; intros ctx g; simpl; try (split; reflexivity);
    try solve [destruct (IHe ctx g); auto];
    rewrite (proj1 (IHe1 ctx g)), ?(proj2 (IHe1 ctx g)),
      (proj1 (IHe2 _ _)), ?(proj2 (IHe2 _ _)); auto.
Qed.

Lemma erase_descent ctx body :
  descends (compileSizes ctx (erase body)) = descends (compileSizes ctx body).
Proof. apply erase_sizes. Qed.

Theorem total_erase d q ctx b :
  totalIn d q ctx b = true -> totalIn d q ctx (erase b) = true.
Proof.
  unfold totalIn. rewrite !andb_true_iff. intros [A D]. split.
  - now apply erase_acceptsIn.
  - now rewrite erase_descent.
Qed.

Definition relaxed a b := a = Exhaust \/ a = b \/ b = After.
Lemma guard_step a p q : relaxed p q ->
 relaxed (if emits a then advance p else p)
         (if emits (erase a) then advance q else q).
Proof.
  destruct (emits a) eqn:E.
  - assert (emits (erase a) = true) as T by (destruct a; discriminate || reflexivity).
    rewrite T. destruct p,q; unfold relaxed; simpl; intuition congruence.
  - destruct (emits (erase a)),p,q; unfold relaxed; simpl; intuition congruence.
Qed.
Lemma guard_erase e : forall p q, relaxed p q ->
  guarded p e = true -> guarded q (erase e) = true.
Proof.
  induction e; intros p r R H; simpl in *; try reflexivity;
    try rewrite andb_true_iff in H; try rewrite andb_true_iff;
    try solve [eauto].
  - destruct H. split; eauto using guard_step.
  - destruct H. split; eauto. eapply IHe1; [|eassumption]. left; reflexivity.
  - eapply IHe; [|exact H]. left; reflexivity.
  - eapply IHe; [|exact H]. left; reflexivity.
  - destruct H. split; eauto.
  - destruct p,r; simpl in *; unfold relaxed in *; intuition congruence.
  - destruct H. split; eauto. eapply IHe1; [|eassumption]. left; reflexivity.
  - destruct H. split; eauto.
Qed.

Theorem productive_erase d q ctx b :
  productiveIn d q ctx b = true -> productiveIn d q ctx (erase b) = true.
Proof.
  unfold productiveIn. rewrite !andb_true_iff, !orb_true_iff.
  intros [A [H|H]]; split; try (apply erase_acceptsIn; assumption).
  - left. now rewrite erase_descent.
  - right. eapply guard_erase; [|exact H]. unfold relaxed; auto.
Qed.
Print Assumptions total_erase.
Print Assumptions productive_erase.
