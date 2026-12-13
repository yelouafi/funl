(* The new transformer includes the shape-and-interval checker. Prove
   this for arbitrary consumers and narrower bindings so the induction
   still applies after distributing a continuation over a choice. *)
Require Import Core Erasure Sizes BranchCompatibility Review7Checks StreamBounds.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Lemma single_times d : times single d = d.
Proof.
  destruct d as [n [m|]]; unfold times, single; simpl; now rewrite !Nat.add_0_r.
Qed.
Lemma zero_times d : times zero d = zero.
Proof. destruct d as [n [m|]]; reflexivity. Qed.
Lemma product_assoc a b c :
  upperProduct (upperProduct a b) c = upperProduct a (upperProduct b c).
Proof.
  destruct a as [[|a]|], b as [[|b]|], c as [[|c]|]; try reflexivity;
    cbn [upperProduct]; rewrite ?Nat.mul_0_r, ?Nat.mul_assoc; reflexivity.
Qed.
Lemma product_sum a b c :
  upperProduct (lift2 Nat.add a b) c =
  lift2 Nat.add (upperProduct a c) (upperProduct b c).
Proof.
  destruct a as [[|a]|], b as [[|b]|], c as [[|c]|]; try reflexivity;
    cbn [upperProduct lift2]; rewrite ?Nat.mul_0_r, ?Nat.mul_add_distr_r; reflexivity.
Qed.
Lemma times_assoc a b c : times (times a b) c = times a (times b c).
Proof. unfold times; simpl. now rewrite Nat.mul_assoc, product_assoc. Qed.
Lemma times_sum a b c : times (plus a b) c = plus (times a c) (times b c).
Proof. unfold times, plus; simpl. now rewrite Nat.mul_add_distr_r, product_sum. Qed.

Definition narrower x t := subtype x t = true.
Lemma narrower_refl t : narrower t t.
Proof. destruct t; reflexivity. Qed.
Lemma narrower_trans x t u : narrower x t -> narrower t u -> narrower x u.
Proof. unfold narrower. destruct x,t,u; simpl; intuition discriminate. Qed.
Lemma narrow_slot env ctx : Forall2 narrower env ctx ->
  forall i t, nth_error ctx i = Some t ->
  exists x, nth_error env i = Some x /\ narrower x t.
Proof.
  induction 1; intros [|i] u E; simpl in E; try discriminate.
  - inversion E; subst. simpl. eauto.
  - now apply IHForall2.
Qed.
Lemma cert_widen p t a b :
  subcount a b = true -> certifies p t a = true -> certifies p t b = true.
Proof.
  destruct p; simpl; try discriminate.
  - intros S H. eapply subcount_trans; eauto.
  - unfold fits; simpl. rewrite !andb_true_iff. intros S [X H].
    split; eauto using subcount_trans.
Qed.
Lemma cert_scale p t d c a :
  subcount c a = true -> certifies p t d = true ->
  certifies (scale c p) t (times a d) = true.
Proof.
  destruct p; simpl; try discriminate.
  - intros C S. rewrite <- (times_zero c). now apply times_sub.
  - unfold fits; simpl. rewrite !andb_true_iff. intros C [X S].
    split; auto using times_sub.
Qed.
Lemma join_below u v t : narrower u t -> narrower v t -> narrower (join u v) t.
Proof. unfold narrower. destruct u,v,t; simpl; intuition discriminate. Qed.
Lemma cert_together p r t a b :
  certifies p t a = true -> certifies r t b = true ->
  certifies (together p r) t (plus a b) = true.
Proof.
  destruct p as [| |u c], r as [| |v d]; simpl; try discriminate.
  - intros X Y. rewrite <- (plus_left zero). now apply plus_sub.
  - unfold fits; simpl. rewrite !andb_true_iff. intros X [V Y].
    rewrite <- (plus_left d). auto using plus_sub.
  - unfold fits; simpl. rewrite !andb_true_iff. intros [U X] Y.
    rewrite <- (plus_right c). auto using plus_sub.
  - unfold fits; simpl. rewrite !andb_true_iff. intros [U X] [V Y].
    split; [now apply join_below|now apply plus_sub].
Qed.
Lemma cert_either p r t b :
  certifies p t b = true -> certifies r t b = true ->
  certifies (either p r) t b = true.
Proof.
  destruct p, r; simpl; try discriminate; unfold fits; simpl; rewrite ?andb_true_iff;
    intuition (auto using hull_sub; now apply join_below).
Qed.

Definition consumes (k : consumer) u t d :=
  forall y, narrower y u -> certifies (k y) t d = true.
Lemma consumes_emit u : consumes emit u u single.
Proof. intros y Y. unfold emit, certifies, fits; simpl. now rewrite Y. Qed.
Lemma consumes_sub k u t d v :
  consumes k u t d -> narrower v u -> consumes k v t d.
Proof. intros K X y Y. apply K. eauto using narrower_trans. Qed.
Lemma cert_feed p u b k t d : certifies p u b = true -> consumes k u t d ->
  certifies (feed p k) t (times b d) = true.
Proof.
  destruct p; simpl; try discriminate.
  - intros S _. rewrite <- (zero_times d). apply times_sub; auto using subcount_refl.
  - unfold fits at 1; simpl. rewrite andb_true_iff. intros [T B] K.
    apply cert_scale; auto.
Qed.
Lemma cert_once p u b : certifies p u b = true -> certifies (once p) u (take1 b) = true.
Proof.
  destruct p; simpl; try discriminate.
  - intro S. exact (take1_sub _ _ S).
  - unfold fits; simpl. rewrite !andb_true_iff. intuition auto using take1_sub.
Qed.
Lemma cert_ensure p u b : certifies p u b = true -> subcount b single = true ->
  certifies (ensureOne p) u single = true.
Proof.
  destruct p; simpl; try discriminate.
  - intros S T. pose proof (subcount_trans _ _ _ S T). discriminate.
  - unfold fits; simpl. rewrite andb_true_iff. intros [X S] T.
    rewrite (subcount_trans _ _ _ S T). now apply consumes_emit.
Qed.
Lemma cert_gather p b : certifies p Number b = true ->
  certifies (gather p) Tuple single = true.
Proof. destruct p as [| |[| |] c]; simpl; auto; discriminate. Qed.

Section Inclusion.
Variable q : spec.
Local Notation inf := (inferIn Number q).
Local Notation tr := (transfer q).
Lemma transfer_includes e : forall ctx env i x u b k t d,
  Forall2 narrower env ctx -> narrower x i -> inf ctx e i = Some (u,b) ->
  consumes k u t d -> certifies (tr e env x k) t (times b d) = true.
Proof.
  induction e; try rename t into annotation; intros ctx env i x u b k t d V X E K; cbn [inferIn inferNode] in E;
    cbn [transfer].
  - inversion E; subst. rewrite single_times. auto.
  - inversion E; subst. rewrite single_times. apply K. apply narrower_refl.
  - inversion E; subst. rewrite zero_times. reflexivity.
  - inversion E; subst. specialize (K Number (narrower_refl _)).
    destruct i,x; try discriminate; rewrite ?single_times, ?zero_times; auto.
    + eapply cert_widen; [|exact K]. rewrite <- (single_times d) at 1.
      apply times_sub; [reflexivity|apply subcount_refl].
    + change (subcount zero (times optional d) = true).
      rewrite <- (zero_times d). apply times_sub; [reflexivity|apply subcount_refl].
    + apply cert_scale; auto using subcount_refl.
  - destruct i,x; inversion E; subst; try discriminate.
    rewrite single_times. apply K. reflexivity.
  - destruct i,x; inversion E; subst; try discriminate.
    apply cert_scale; [apply subcount_refl|apply K; reflexivity].
  - destruct (inf ctx e1 i) as [[v a]|] eqn:A; try discriminate.
    destruct (inf ctx e2 i) as [[w c]|] eqn:B; inversion E; subst.
    rewrite times_sum. apply cert_together.
    + eapply IHe1; [exact V|exact X|exact A|]. eapply consumes_sub; [exact K|].
      destruct v,w; reflexivity.
    + eapply IHe2; [exact V|exact X|exact B|]. eapply consumes_sub; [exact K|].
      destruct v,w; reflexivity.
  - destruct (inf ctx e1 i) as [[v a]|] eqn:A; try discriminate.
    destruct (inf ctx e2 v) as [[w c]|] eqn:B; inversion E; subst.
    rewrite times_assoc. eapply IHe1; [exact V|exact X|exact A|].
    intros y Y. eapply IHe2; eauto.
  - destruct (inf ctx e i) as [[v a]|] eqn:A; inversion E; subst.
    eapply cert_feed; [|exact K]. apply cert_once.
    specialize (IHe _ _ _ _ _ _ _ _ _ V X A (consumes_emit _)).
    now rewrite times_single in IHe.
  - destruct (inf ctx e i) as [[[| |] a]|] eqn:A; inversion E; subst.
    eapply cert_feed; [|exact K]. apply (cert_gather _ a).
    specialize (IHe _ _ _ _ _ _ _ _ _ V X A (consumes_emit _)).
    now rewrite times_single in IHe.
  - destruct (inf ctx e i) as [[v a]|] eqn:A; try discriminate.
    destruct (subcount a single) eqn:S; inversion E; subst.
    eapply cert_feed; [|exact K]. eapply cert_ensure; [|exact S].
    specialize (IHe _ _ _ _ _ _ _ _ _ V X A (consumes_emit _)).
    now rewrite times_single in IHe.
  - destruct (inf ctx e1 Number) as [[v a]|] eqn:A; try discriminate.
    destruct (inf ctx e2 Number) as [[w c]|] eqn:B; try discriminate.
    destruct (subtype i Number && fits (v,a) q0 && fits (w,c) q0) eqn:F;
      inversion E; subst.
    unfold fits in F. cbn [fst snd] in F. rewrite !andb_true_iff in F.
    destruct F as [[T [Y C]] [Z D]]. destruct x,i; try discriminate.
    apply cert_either.
    + eapply cert_widen; [apply times_sub; [exact C|apply subcount_refl]|].
      eapply IHe1; [exact V|apply narrower_refl|exact A|]. eapply consumes_sub; eauto.
    + eapply cert_widen; [apply times_sub; [exact D|apply subcount_refl]|].
      eapply IHe2; [exact V|apply narrower_refl|exact B|]. eapply consumes_sub; eauto.
  - destruct i,x; try discriminate. injection E as Q. rewrite Q.
    apply cert_scale; [apply subcount_refl|apply K; apply narrower_refl].
  - destruct (nth_error ctx index) as [v|] eqn:A; inversion E; subst.
    destruct (narrow_slot _ _ V _ _ A) as [y [Y T]]. rewrite Y, single_times. auto.
  - destruct i,x; try discriminate.
    destruct (nth_error ctx index) as [[| |]|] eqn:A; inversion E; subst.
    destruct (narrow_slot _ _ V _ _ A) as [[| |] [Y T]]; try discriminate.
    rewrite Y, single_times. apply K. reflexivity.
  - destruct (inf ctx e1 i) as [[v a]|] eqn:A; try discriminate.
    destruct (inf (v::ctx) e2 i) as [[w c]|] eqn:B; inversion E; subst.
    rewrite times_assoc. eapply IHe1; [exact V|exact X|exact A|].
    intros y Y. eapply IHe2; [constructor; eauto|exact X|exact B|exact K].
  - destruct (inf ctx e1 Tuple) as [[v a]|] eqn:A; try discriminate.
    destruct (inf (Number::ctx) e2 Tuple) as [[w c]|] eqn:B; try discriminate.
    destruct (subtype i Tuple && fits (v,a) q0 && fits (w,c) q0) eqn:F;
      inversion E; subst.
    unfold fits in F. cbn [fst snd] in F. rewrite !andb_true_iff in F.
    destruct F as [[T [Y C]] [Z D]]. destruct x,i; try discriminate.
    apply cert_either.
    + eapply cert_widen; [apply times_sub; [exact C|apply subcount_refl]|].
      eapply IHe1; [exact V|apply narrower_refl|exact A|]. eapply consumes_sub; eauto.
    + eapply cert_widen; [apply times_sub; [exact D|apply subcount_refl]|].
      eapply IHe2; [constructor; [apply narrower_refl|exact V]|apply narrower_refl|exact B|].
      eapply consumes_sub; eauto.
  - destruct i,x; try discriminate.
    destruct (nth_error ctx index) as [[| |]|] eqn:A; inversion E; subst.
    destruct (narrow_slot _ _ V _ _ A) as [[| |] [Y T]]; try discriminate.
    rewrite Y, single_times. apply K. reflexivity.
Qed.
End Inclusion.

Theorem stream_includes q e : accepts Number q e = true -> streamProof q e = true.
Proof.
  unfold accepts, acceptsIn, streamProof. rewrite andb_true_iff. intros [_ A].
  destruct (inferIn Number q [] e Number) as [[u b]|] eqn:E; try discriminate.
  unfold fits in A. cbn [fst snd] in A. rewrite andb_true_iff in A. destruct A as [T C].
  assert (K : consumes emit u (fst q) single).
  { eapply consumes_sub; [apply consumes_emit|exact T]. }
  pose proof (transfer_includes q e [] [] _ _ _ _ _ _ _
    (Forall2_nil _) (narrower_refl _) E K) as R.
  rewrite times_single in R. eapply cert_widen; eauto.
Qed.

Print Assumptions transfer_includes.
Print Assumptions stream_includes.
