(* Contextual rewrites preserve whole-stream bounds, ordered symbolic
   paths and the concrete traces used for the sweep and replay. *)
Require Import Core Relational Symbolic Safety Review7Checks FilterCoherence
  CallPaths SharedWorlds PathLaws ContractPaths ContractCheck StreamBounds.
From Coq Require Import List Bool.
Import ListNotations.

Definition runsSame e f := forall call env x, evalIn call env e x = evalIn call env f x.
Definition equivalentFor q e f :=
  sameUsing (lookupFor q) e f /\ runsSame e f /\ sameStream q e f.

Lemma stream_context q e f c : sameStream q e f -> context c ->
  sameStream q (c e) (c f).
Proof.
  unfold sameStream. intros E C. induction C; intros env x k; cbn [transfer];
    try reflexivity; try apply E; try solve [now rewrite IHC];
    try solve [now rewrite IHC1, IHC2].
  - rewrite IHC1. apply transfer_ext. intro y. apply IHC2.
  - rewrite IHC1. apply transfer_ext. intro y. apply IHC2.
Qed.
Lemma bind_extensional s k h : (forall x, k x = h x) -> bind s k = bind s h.
Proof. intro K. induction s; simpl; congruence. Qed.
Lemma runs_context e f c : runsSame e f -> context c -> runsSame (c e) (c f).
Proof.
  unfold runsSame. intros E C. induction C; intros call env x; cbn [evalIn]; auto;
    try solve [rewrite IHC; reflexivity].
  - now rewrite IHC1, IHC2.
  - rewrite IHC1. apply bind_extensional. auto.
  - rewrite IHC1. apply bind_extensional. auto.
  - destruct x as [[|n]|xs]; auto.
  - destruct x as [n|[|v xs]]; auto.
Qed.
Theorem check_same q (tests : list (testCase q)) e f :
  equivalentFor q e f -> checkWith tests e = checkWith tests f.
Proof.
  intros [E [R B]].
  assert (S : sweep q e = sweep q f).
  { apply sweep_extensional. intro n. apply R. }
  assert (P : provedByPlan q e = provedByPlan q f).
  { apply Bool.eq_true_iff_eq. rewrite !plan_approval.
    unfold outcome, planFor. split; intros H w; specialize (H w);
      rewrite !view_refine in *; [rewrite <- E|rewrite E]; assumption. }
  assert (T : search tests e = search tests f).
  { unfold search. induction tests as [|t ts IH]; simpl; auto.
    rewrite IH. assert (H : violates e t = violates f t) by (unfold violates; now rewrite R).
    now rewrite H. }
  unfold checkWith, usingProof, proofFor, streamProof. now rewrite S, B, P, T.
Qed.
Theorem check_context q (tests : list (testCase q)) e f c :
  equivalentFor q e f -> context c -> checkWith tests (c e) = checkWith tests (c f).
Proof.
  intros [E [R B]] C. apply check_same. repeat split.
  - now apply in_context_with.
  - now apply runs_context.
  - now apply stream_context.
Qed.

(* These laws preserve demand and answer order, including on Cut and Wrong. *)
Inductive law : expr -> expr -> Prop :=
  | thenLeft a : law (Then Input a) a
  | thenRight a : law (Then a Input) a
  | orRight a t : law (Or a (Fail t)) a
  | orLeft a t : law (Or (Fail t) a) a
  | letReturn a : law (LetIn a (Var 0)) a
  | thenZero a t : law (Then (Fail t) a) (Fail t)
  | orAssoc a b c : law (Or (Or a b) c) (Or a (Or b c))
  | thenAssoc a b c : law (Then (Then a b) c) (Then a (Then b c))
  | producers a b c : law (Then (Or a b) c) (Or (Then a c) (Then b c))
  | onceOnce a : law (One (One a)) (One a)
  | onceOr a : law (One (Or a a)) (One a)
  | assertAssert a : law (AssertOne (AssertOne a)) (AssertOne a)
  | onceAssert a : law (One (AssertOne a)) (AssertOne a).

Lemma law_paths read e f : law e f -> sameUsing read e f.
Proof.
  intros L. destruct L.
  - exact (proj1 (path_units_with read a Number)).
  - exact (proj1 (proj2 (path_units_with read a Number))).
  - destruct (path_units_with read a t) as [_ [_ [H _]]]. exact H.
  - destruct (path_units_with read a t) as [_ [_ [_ [H _]]]]. exact H.
  - destruct (path_units_with read a Number) as [_ [_ [_ [_ [H _]]]]]. exact H.
  - destruct (path_units_with read a t) as [_ [_ [_ [_ [_ H]]]]]. exact H.
  - exact (proj1 (path_associativity_with read a b c)).
  - exact (proj2 (path_associativity_with read a b c)).
  - apply path_distribution_with.
  - exact (proj1 (path_once_with read a)).
  - exact (proj2 (path_once_with read a)).
  - exact (proj1 (path_assert_with read a)).
  - exact (proj2 (path_assert_with read a)).
Qed.
Lemma append_done s : append s Done = s.
Proof. induction s; simpl; congruence. Qed.
Lemma law_runs e f : law e f -> runsSame e f.
Proof.
  intros L. destruct L; intros call env x; cbn [evalIn];
    try reflexivity; try apply append_done; try apply bind_identity;
    try apply append_group; try apply bind_group; try apply bind_choice;
    destruct (evalIn call env a x) as [| | |v [| | |u r]]; reflexivity.
Qed.
Theorem law_stream q e f : law e f -> sameStream q e f.
Proof.
  intros L. destruct L; intros env x k; cbn [transfer]; try reflexivity;
    try apply together_assoc; rewrite ?feed_emit, ?once_twice, ?once_duplicate,
      ?ensure_twice, ?once_ensure; try reflexivity;
    destruct (transfer q a env x k); reflexivity.
Qed.
Theorem combined_laws q (tests : list (testCase q)) e f c :
  law e f -> context c -> checkWith tests (c e) = checkWith tests (c f).
Proof.
  intros L C. apply check_context; auto. repeat split; auto using law_paths, law_runs, law_stream.
Qed.

(* All the original trials were already legal at the optional contract. *)
Lemma adapt_id q call : legalFor q call -> forall x, adapt q call x = call x.
Proof.
  intros L [n|xs]; [|reflexivity]. unfold adapt.
  now rewrite (proj2 (meetsb_spec _ _) (L (Num n) I)).
Qed.
Lemma reuse_exact e t : holdsAt e (reuse signature t) <->
  meets signature (evalIn (implementation t) [] e (Num (input t))).
Proof.
  unfold holdsAt. cbn [reuse sample method entry].
  assert (H : evalIn (adapt signature (implementation t)) [] e (Num (input t)) =
              evalIn (implementation t) [] e (Num (input t))).
  { apply trace_antisym; apply eval_mono; intro y;
      rewrite (adapt_id _ _ (conforms t)); apply stable. }
  now rewrite H.
Qed.
Theorem preserves_decideOpen e b :
  decideOpen e = Some b -> checkContract signature e = Some b.
Proof.
  intro D. pose proof (decision_exact defaults _ _ D) as X.
  unfold decideOpen, decideWith, decidePlan in D.
  destruct (proves (program e)) eqn:P.
  - inversion D; subst.
    assert (A : provedByPlan signature e = true).
    { rewrite plan_approval. intro w. unfold outcome.
      rewrite optional_plan, optional_observation. exact (proj1 (proves_spec _) P w). }
    unfold checkContract, checkWith, usingProof, proofFor. destruct (sweep signature e) as [[|]|] eqn:S; auto.
    + exfalso. pose proof (sweep_evidence signature e) as F. rewrite S in F.
      exact (counter_fails _ _ F (proj1 X eq_refl)).
    + rewrite A. now destruct (streamProof signature e).
  - destruct (witness defaults (program e)) as [t|] eqn:W; [|discriminate].
    inversion D; subst. destruct (replay _ _ _ W) as [M [_ F]].
    apply rejection_iff. right. exists (reuse signature t). split.
    + unfold examplesFor. apply in_or_app. left. now apply in_map.
    + now rewrite reuse_exact.
Qed.

(* One public statement, for a numeric input and no fixed arguments.
   The open obligation quantifies over all legal recursive call methods.
   Refuting that obligation need not refute the particular closed run. *)
Record guarantees (q : spec) (e : expr) : Prop := {
  definite_exact : forall b, checkContract q e = Some b -> (b = true <-> obligation q e);
  every_depth : checkContract q e = Some true -> forall d, legalFor q (run d e);
  replayable : checkContract q e = Some false <->
    exists t, explainContract q e = Some t /\ ~ holdsAt e t;
  evidence_valid : forall t, explainContract q e = Some t -> ~ holdsAt e t;
  runs_consistent : forall (ts : list (testCase q)) f a b,
    allRunsEqual q e f -> checkContract q e = Some a -> checkWith ts f = Some b -> a = b;
  verify_consistent : forall key a b,
    checkContract q e = Some a -> verify key Number q [] e = Some b -> a = b;
  contextual_laws : forall f c, law e f -> context c ->
    checkContract q (c e) = checkContract q (c f);
  unknown_exact : checkContract q e = None <->
    sweep q e = None /\ streamProof q e = false /\ blockedPath q e /\ forall t, In t (examplesFor q) -> holdsAt e t;
  covered_exact : coveredFor q e = true ->
    (checkContract q e = None <->
     sweep q e = None /\ streamProof q e = false /\ badPath q e /\ forall t, In t (examplesFor q) -> holdsAt e t);
  refutation_invariant : forall f, allRunsEqual q e f ->
    checkContract q e = Some false -> checkContract q f = Some false;
  includes_intervals : accepts Number q e = true -> checkContract q e = Some true;
  includes_prefix : forall b, prefixContract q e = Some b -> checkContract q e = Some b;
  independent_decided : independent e ->
    exists b, checkContract q e = Some b /\ (b = true <-> obligation q e)
}.
Theorem contract_guarantees q e : guarantees q e.
Proof.
  constructor; unfold checkContract, explainContract.
  - apply check_exact.
  - apply check_closed.
  - apply check_replay.
  - apply explanation_valid.
  - intros. eapply equal_definite; eassumption.
  - intros. eapply agrees_verify; eassumption.
  - intros. now apply combined_laws.
  - apply check_unknown.
  - apply check_covered_unknown.
  - intros. eapply refutation_transfers; eassumption.
  - apply includes_accepts.
  - apply preserves_prefix.
  - apply check_independent.
Qed.

Print Assumptions law_stream.
Print Assumptions stream_context.
Print Assumptions check_context.
Print Assumptions combined_laws.
Print Assumptions preserves_decideOpen.
Print Assumptions contract_guarantees.
