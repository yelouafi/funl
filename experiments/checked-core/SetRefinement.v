(* Changing the join at a collector cannot invalidate a prior typing.
   The comparison holds at arbitrary consumers, including under binders. *)
Require Import Erasure Sizes StreamBounds StreamInclusion Review15Checks.
Require Export SetAnswers.
From Coq Require Import List Bool.
Import ListNotations.

Lemma first_canonical h : canonical (frontEffect h).
Proof. destruct h as [| |c []]; cbn; intuition discriminate. Qed.
Lemma take_normal a : normalized (takeSet a).
Proof. apply deliver_normal. rewrite first_project. apply first_canonical. Qed.
Lemma assert_normal a : normalized (assertSet a).
Proof. apply deliver_normal. rewrite assert_project. apply canonical_ensure. Qed.
Lemma set_normal q e : forall G x, normalized (setCircuit q e G x).
Proof.
  induction e; intros G x; try solve [match goal with |- normalized (setCircuit q ?a _ _) => exact (ordered_normal q a G x) end].
  all: cbn [setCircuit].
  all: try solve [apply take_normal | apply assert_normal | apply feed_normal, canonical_gather].
  all: try solve [split; auto | apply wire_normal; auto].
  all: try solve [destruct x; unfold tupleBranch; cbn [normalized]; auto].
Qed.
Lemma take_refines a b : improves a b -> improves (takeSet a) (firstCircuit b).
Proof.
  intro H. apply refines_contract; [apply take_normal|apply first_canonical|].
  unfold takeSet. rewrite deliver_round, first_project,head_as. apply (proj2 H).
  intro x. apply precise_refl.
Qed.
Lemma assert_refines a b : improves a b ->
  improves (assertSet a) (feedCircuit (ensure (evalCircuit b emit))).
Proof.
  intro H. apply refines_contract; [apply assert_normal|apply canonical_ensure|].
  unfold assertSet. rewrite deliver_round,assert_project,full_as.
  apply more_ensure, improves_full, H.
Qed.
Lemma gather_refines a b : improves a b ->
  improves (feedCircuit (gather (evalCircuit a emit))) (feedCircuit (gather (evalCircuit b emit))).
Proof. intro H. apply improves_feed; try apply canonical_gather. apply more_gather,improves_full,H. Qed.
Theorem set_refines q e : forall G x, improves (setCircuit q e G x) (ordered q e G x).
Proof.
  induction e; intros G x; try solve [apply improves_refl, ordered_normal].
  all: cbn [setCircuit ordered].
  - apply improves_both; auto.
  - apply improves_wire; auto.
  - apply take_refines; auto.
  - unfold collectRows. rewrite !read_row. apply gather_refines; auto.
  - unfold collectRows. rewrite read_row. apply assert_refines; auto.
  - destruct x; auto using improves_bad, improves_branch.
  - apply improves_wire; auto.
  - destruct x; unfold tupleBranch; auto using improves_bad, improves_branch.
Qed.
Theorem set_retains q G x e r : OrderedTyped q G x e r -> SetTyped q G x e r.
Proof.
  rewrite set_rules. intros H D a V W.
  exact (precise_trans _ _ _ (improves_full _ _ (set_refines q e D a)) (H D a V W)).
Qed.
Corollary set_retains_baseline q G x e r : Typed q G x e r -> SetTyped q G x e r.
Proof. intro H. apply set_retains, ordered_retains, H. Qed.
Corollary set_retains_checks q G x e r :
    checkOrdered q G x e r = true -> checkSets q G x e r = true.
Proof. rewrite checkOrdered_exact,set_decision. intuition auto using set_retains. Qed.
Print Assumptions set_refines.
Print Assumptions set_retains.
Print Assumptions set_retains_baseline.
Print Assumptions set_retains_checks.
