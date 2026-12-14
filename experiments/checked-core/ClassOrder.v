(* Algebra of class effects. The order on consumers is pointwise because
   a joined input has no independently assignable entry. *)
Require Import Core Erasure Sizes BranchCompatibility StreamBounds StreamInclusion Classes.
From Coq Require Import Arith Bool Lia.

Lemma more_scale a b p r : subcount a b = true -> precise p r ->
  precise (scale a p) (scale b r).
Proof.
  destruct p,r; simpl; intuition (auto using times_sub).
  rewrite <- (times_zero a). now apply times_sub.
Qed.
Lemma more_feed p r k h : precise p r -> better k h -> precise (feed p k) (feed r h).
Proof.
  destruct p as [| |c a],r as [| |d b]; simpl; intros P K; try contradiction; auto.
  - destruct (over d h); simpl; auto.
    rewrite <- (zero_times b0). apply times_sub; auto using subcount_refl.
  - destruct P. apply more_scale; auto using more_over.
Qed.
Lemma more_together p r u v : precise p u -> precise r v ->
  precise (together p r) (together u v).
Proof.
  destruct p as [| |c a],r as [| |d b],u as [| |e i],v as [| |f j];
    simpl; intros A B; try contradiction; auto.
  - rewrite <- (plus_left zero). now apply plus_sub.
  - destruct B. split; [eauto using below_trans, merge_right|].
    rewrite <- (plus_left b). now apply plus_sub.
  - destruct A. split; [eauto using below_trans, merge_left|].
    rewrite <- (plus_right a). now apply plus_sub.
  - destruct A,B. split; auto using plus_sub.
    apply merge_below; eauto using below_trans, merge_left, merge_right.
Qed.
Lemma more_once p r : precise p r -> precise (once p) (once r).
Proof.
  destruct p,r; simpl; intuition (auto using take1_sub).
  change (subcount (take1 zero) (take1 b) = true). now apply take1_sub.
Qed.
Lemma more_ensure p r : precise p r -> precise (ensure p) (ensure r).
Proof.
  destruct r as [| |d b]; [destruct p; exact (fun _ => I)|destruct p; exact (fun _ => I)|].
  unfold ensure. destruct (subcount b single) eqn:B; [|exact (fun _ => I)].
  destruct p as [| |c a]; simpl; [contradiction| |].
  - intro A. discriminate (subcount_trans _ _ _ A B).
  - intros [C A]. rewrite (subcount_trans _ _ _ A B). split; auto using subcount_refl.
Qed.
Lemma more_gather p r : precise p r -> precise (gather p) (gather r).
Proof.
  destruct r as [| |d b]; [destruct p; simpl; auto|destruct p; simpl; try contradiction; auto using below_refl|].
  cbn [gather]. destruct (subtype (coarse d) Number) eqn:D.
  2: { exact (fun _ => I). }
  destruct p as [| |c a]; [contradiction| |].
  - intro A. assert (lo b = 0).
    { unfold subcount in A. apply andb_true_iff in A as [L _]. apply Nat.leb_le in L. simpl in L; lia. }
    rewrite H. split; [apply below_group|]; reflexivity.
  - intros [C A]. cbn [gather].
    assert (N : narrower (coarse c) Number).
    { apply below_group. eapply below_trans; [exact C|]. now apply below_group. }
    unfold narrower in N. rewrite N. split; [|apply subcount_refl].
    destruct (1 <=? lo b) eqn:B.
    + apply andb_true_iff in A as [L _]. apply Nat.leb_le in L. apply Nat.leb_le in B.
      rewrite (proj2 (Nat.leb_le 1 (lo a)) ltac:(lia)). apply below_refl.
    + destruct (1 <=? lo a); apply below_group; reflexivity.
Qed.
