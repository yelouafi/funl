(* Order on evidence. Silent is below any interval that contains zero.
   Unproved is top. Consumers are compared also at narrower input shapes. *)
Require Import Core Erasure Sizes Branching BranchCompatibility StreamBounds StreamInclusion Discipline.
From Coq Require Import Bool Arith.

Definition acceptsMore (k h : consumer) :=
  forall x y, narrower x y -> precise (k x) (h y).
Definition monotone k := acceptsMore k k.

Lemma precise_refl p : precise p p.
Proof.
  destruct p; simpl; auto. unfold fits; simpl. rewrite subcount_refl.
  now destruct t.
Qed.
Lemma emit_mono : monotone emit.
Proof.
  intros x y N. unfold precise, emit, certifies, fits. simpl. now rewrite N.
Qed.
Lemma precise_trans p r s : precise p r -> precise r s -> precise p s.
Proof.
  destruct s; simpl; auto; [now intros A ->|].
  destruct r as [| |u a]; simpl; try discriminate; [now intros ->|].
  unfold fits; simpl. rewrite andb_true_iff.
  destruct p; simpl; try discriminate; unfold fits; simpl; rewrite ?andb_true_iff;
    intuition (eauto using subcount_trans, narrower_trans).
  exact (narrower_trans _ _ _ H1 H).
Qed.
Lemma more_scale p r a b : precise p r -> subcount a b = true ->
  precise (scale a p) (scale b r).
Proof.
  destruct r; simpl; auto; [now intros ->|].
  intros H B. eapply cert_scale; eauto.
Qed.
Lemma more_feed p r k h : precise p r -> acceptsMore k h ->
  precise (feed p k) (feed r h).
Proof.
  destruct r as [| |t b]; simpl; auto; [now intros ->|].
  destruct p as [| |u a]; simpl; try discriminate.
  - intros B _. destruct (h t); simpl; auto.
    rewrite <- (zero_times b0). apply times_sub; auto using subcount_refl.
  - unfold fits; simpl. rewrite andb_true_iff. intros [N B] K.
    apply more_scale; auto.
Qed.
Lemma more_together p r u v : precise p u -> precise r v ->
  precise (together p r) (together u v).
Proof.
  intros A B. destruct u as [| |t b], v as [| |w c]; cbn [precise together] in *; auto.
  - now subst.
  - subst. destruct r; exact B.
  - subst. destruct p; exact A.
  - apply cert_together.
    + apply (precise_trans p (Stream t b) (Stream (join t w) b) A).
      unfold precise, certifies, fits. simpl. rewrite subcount_refl. now destruct t,w.
    + apply (precise_trans r (Stream w c) (Stream (join t w) c) B).
      unfold precise, certifies, fits. simpl. rewrite subcount_refl. now destruct t,w.
Qed.

Lemma more_either p r u v : precise p u -> precise r v ->
  precise (either p r) (either u v).
Proof.
  intros A B. destruct u as [| |t b], v as [| |w c]; cbn [precise either] in *; auto.
  - now subst.
  - subst. apply cert_either; [apply hull_left|eapply cert_widen; eauto using hull_right].
  - subst. apply cert_either; [eapply cert_widen; eauto using hull_left|apply hull_right].
  - apply cert_either.
    + apply (precise_trans p (Stream t b) (Stream (join t w) (hull b c)) A).
      unfold precise, certifies, fits. simpl. rewrite hull_left. now destruct t,w.
    + apply (precise_trans r (Stream w c) (Stream (join t w) (hull b c)) B).
      unfold precise, certifies, fits. simpl. rewrite hull_right. now destruct t,w.
Qed.
Lemma more_once p r : precise p r -> precise (once p) (once r).
Proof. destruct r; simpl; auto using cert_once. now intros ->. Qed.
Lemma more_ensure p r : precise p r -> precise (ensureOne p) (ensureOne r).
Proof.
  destruct r; simpl; auto. destruct (subcount b single) eqn:S; simpl; eauto using cert_ensure.
Qed.
Lemma more_gather p r : precise p r -> precise (gather p) (gather r).
Proof.
  destruct r as [| |[| |] b]; simpl; auto; [now intros ->|].
  intro A. now apply (cert_gather p b).
Qed.

(* Filtering an unknown shape may become a sure success or a sure miss. *)
Lemma keep_optional p r : precise p r -> precise p (scale optional r).
Proof.
  destruct r as [| |t [l [h|]]]; simpl; auto; intro P.
  all: eapply cert_widen; [|exact P]; unfold subcount; simpl; rewrite ?Nat.add_0_r, ?Nat.leb_refl; auto.
Qed.
Lemma drop_optional r : precise Silent (scale optional r).
Proof. destruct r as [| |t [l [h|]]]; reflexivity || exact I. Qed.
