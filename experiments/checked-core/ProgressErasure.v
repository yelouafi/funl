Require Import Core Erasure Termination Productivity.
From Coq Require Import List Bool.
Import ListNotations.

(* Erasure can expose a variable or an immediate answer. Its new
   source or phase can only strengthen the evidence available. *)
Definition better (a b : origin) := a = Unknown \/ a = b.
Definition stack_ok (c d : list origin) :=
  forall i, better (nth i c Unknown) (nth i d Unknown).
Lemma source_better c d o p a : stack_ok c d -> better o p ->
  better (source c o a) (source d p (erase a)).
Proof. intros S O. destruct a; simpl; auto; left; reflexivity. Qed.
Lemma step_better o p : better o p -> better (predecessor o) (predecessor p).
Proof. unfold better. intros [E|E]; subst; auto. Qed.
Lemma dec_erase e : forall c d o p, stack_ok c d -> better o p ->
  decreasing c o e = true -> decreasing d p (erase e) = true.
Proof.
  induction e; intros c d o p R B H; simpl in *; try reflexivity;
    try rewrite andb_true_iff in H; try rewrite andb_true_iff; try solve [eauto].
  - destruct H. split; eauto.
  - destruct H. split; eauto using source_better.
  - destruct H. split; eauto using step_better.
  - destruct B; subst; [discriminate|assumption].
  - destruct H as [U V]. split; [eauto|].
    eapply IHe2; [|exact B|exact V].
    intros [|i]; simpl; auto using source_better.
  - destruct H as [U V]. split; [eauto|].
    eapply IHe2; [|exact (step_better o p B)|exact V].
    intros [|i]; simpl; [left; reflexivity|auto].
Qed.

Theorem total_erase d q ctx b :
  totalIn d q ctx b = true -> totalIn d q ctx (erase b) = true.
Proof.
  unfold totalIn. rewrite !andb_true_iff. intros [A D]. split.
  - now apply erase_acceptsIn.
  - eapply dec_erase; [| |exact D]; unfold stack_ok, better; auto.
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
  - left. eapply dec_erase; [| |exact H]; unfold stack_ok, better; auto.
  - right. eapply guard_erase; [|exact H]. unfold relaxed; auto.
Qed.
Print Assumptions total_erase.
Print Assumptions productive_erase.
