(* One direction of distribution over ordered choice. Reusing the
   same answer lets both consumers see the same class. Two independent
   uses can only lose precision. Neither the evaluator nor the rules
   recognize repeated syntax. *)
Require Import ContractLaws PathLaws Review7Checks FilterCoherence.
Require ShapeCounts.
Require Export SetCases.
From Coq Require Import List.
Import ListNotations.

(* The analyzed result of the joined consumer refines two independent
   applications of the same producer. Track full and first answers. *)
Definition shares c :=
  forall (f g : atom -> circuit),
   (forall x, normalized (f x)) -> (forall x, normalized (g x)) ->
   improves (wire c (fun x => Both (f x) (g x))) (Both (wire c f) (wire c g)).

Lemma use_branch a b : stronger a (possibilities a b) /\ stronger b (possibilities a b).
Proof. unfold stronger. rewrite !possibilities_embed. apply either_bounds. Qed.

Lemma shares_branch a b : shares a -> shares b -> shares (Branch a b).
Proof.
  intros A B f g F G. destruct (A f g F G) as [L P], (B f g F G) as [R Q].
  split; intros k h K.
  - cbn [wire evalCircuit]. apply either_sup.
    + eapply precise_trans; [apply L,K|].
      apply more_together; apply (proj1 (either_bounds _ _)).
    + eapply precise_trans; [apply R,K|].
      apply more_together; apply (proj2 (either_bounds _ _)).
  - cbn [wire scan]. unfold stronger. rewrite possibilities_embed. apply either_sup.
    + eapply precise_trans; [apply P,K|].
      apply more_priority; apply (proj1 (use_branch _ _)).
    + eapply precise_trans; [apply Q,K|].
      apply more_priority; apply (proj2 (use_branch _ _)).
Qed.
Lemma shares_equiv a b : alike a b -> shares b -> shares a.
Proof.
  intros A B f g F G. destruct (B f g F G) as [L P].
  assert (E : forall j, alike (wire a j) (wire b j)) by
    (intro j; apply alike_wire; auto using alike_refl).
  split; intros k h K.
  - cbn [evalCircuit]. rewrite !(proj1 (E _)). apply L, K.
  - cbn [scan]. rewrite !(proj2 (E _)). apply P,K.
Qed.
Lemma shares_base s : shares (pickSet Branch s Read).
Proof.
  assert (R : forall x, shares (Read x)).
  { intros x f g F G. cbn [wire]. apply improves_both; apply improves_refl; [apply F|apply G]. }
  parts s; cbn [pickSet pickPart]; auto using shares_branch.
Qed.
Lemma shares_result h : shares (deliver (firstOut h)).
Proof.
  destruct h as [| |s []]; cbn [firstOut deliver].
  - intros f g F G. split; intros; exact I.
  - intros f g F G. split; intros; exact I.
  - eapply shares_equiv; [apply alike_single|apply shares_base].
  - eapply shares_equiv; [apply optional_branch|]. apply shares_branch; [apply shares_base|].
    intros f g F G. split; intros; exact I.
Qed.

(* Compare the observations after any consumer. These comparisons
   compose even when the context uses its argument more than once. *)
Definition refinesAt q a b := forall G x, improves (setCircuit q a G x) (setCircuit q b G x).
Lemma better_context q a b C : context C -> refinesAt q a b -> refinesAt q (C a) (C b).
Proof.
  intros X H. induction X; intros G x; cbn [setCircuit seqRows bindRows tupleBranch].
  - apply H.
  - apply improves_refl,set_normal.
  - apply improves_both; auto.
  - apply improves_wire; auto.
  - apply improves_wire; auto.
  - destruct x; auto using improves_branch, improves_bad.
  - destruct x; unfold tupleBranch; auto using improves_branch, improves_bad.
  - apply take_more, IHX.
  - unfold collectRows. rewrite !read_row. apply gather_refines,IHX.
  - apply assert_more, IHX.
Qed.

(* The first expression is at least as precise as the second. *)
Definition preservesSharing a b :=
  runsSame a b /\ forall q, refinesAt q a b.

Theorem sharing_in_context a b C : preservesSharing a b -> context C ->
  runsSame (C a) (C b) /\
  (forall fixed depth x, runIn fixed depth (C a) x = runIn fixed depth (C b) x) /\
  (forall q G x r, SetTyped q G x (C b) r -> SetTyped q G x (C a) r) /\
  (forall q G x r, checkSets q G x (C b) r = true -> checkSets q G x (C a) r = true).
Proof.
  intros [E H] X.
  pose proof (runs_context _ _ C E X) as R. split; [exact R|].
  split; [now apply run_congruence|].
  assert (T : forall q G x r, SetTyped q G x (C b) r -> SetTyped q G x (C a) r).
  { intros q G x r. rewrite !set_rules. intros D F y V Y.
    eapply precise_trans; [apply improves_full; exact (better_context _ _ _ C X (H q) F y)|].
    exact (D F y V Y). }
  split; [exact T|]. intros q G x r. rewrite !set_decision. intuition.
Qed.

(* At run time a collector either returns a single finished answer
   or stops before giving one. In particular Give v Cut is excluded.
   Statically the producer must also satisfy shares. *)
Definition shareable a :=
  (forall call env x, match evalIn call env a x with
    | Give _ t => t = Done | _ => True end) /\
  (forall q G x, shares (setCircuit q a G x)).

Theorem shareable_collector op a : isCollector op -> shareable (op a).
Proof.
  intro D. split.
  - intros call env x. destruct D; cbn [evalIn].
    + destruct (evalIn call env a x); simpl; auto.
    + destruct (evalIn call env a x) as [| | |v []]; simpl; auto.
    + destruct (ShapeCounts.collect_form (evalIn call env a x)) as [E|[E|[xs E]]];
        rewrite E; simpl; auto.
  - destruct (collector_view _ D) as [h [_ [_ E]]].
    intros q G x. rewrite E. apply shares_result.
Qed.

Lemma share_bind t f g :
    (match t with Give _ u => u = Done | _ => True end) ->
    bind t (fun v => append (f v) (g v)) = append (bind t f) (bind t g).
Proof.
  destruct t; try reflexivity. intros ->. change (Give v Done) with (ret v).
  now rewrite !StreamBounds.bind_ret.
Qed.

Theorem share_then a b c : shareable a ->
  preservesSharing (Then a (Or b c)) (Or (Then a b) (Then a c)).
Proof.
  intros [T S]. split.
  - intros call env x. cbn [evalIn]. apply share_bind,T.
  - intros q G x. exact (S q G x (setCircuit q b G) (setCircuit q c G)
      (set_normal q b G) (set_normal q c G)).
Qed.

Theorem share_let a b c : shareable a ->
  preservesSharing (LetIn a (Or b c)) (Or (LetIn a b) (LetIn a c)).
Proof.
  intros [T S]. split.
  - intros call env x. cbn [evalIn]. apply share_bind,T.
  - intros q G x. exact (S q G x (fun y => setCircuit q b (y::G) x)
      (fun y => setCircuit q c (y::G) x)
      (fun y => set_normal q b (y::G) x) (fun y => set_normal q c (y::G) x)).
Qed.

(* Schema 26 of Review 20 uses the bound answer directly in the
   right alternative. Returning local zero is the identity consumer. *)
Theorem share_local a b : shareable a ->
  preservesSharing (LetIn a (Or b (Var 0))) (Or (LetIn a b) a).
Proof.
  intro H. destruct (share_let a b (Var 0) H) as [E F]. split.
  - intros call env x. rewrite E. cbn [evalIn lookup nth_error].
    now rewrite bind_identity.
  - intros q G x. specialize (F q G x).
    cbn [setCircuit bindRows compile nth_error] in F |- *.
    unfold bindRows in F.
    now rewrite wire_id in F.
Qed.

Theorem sharing_preserves_typing q G x a b c C r : context C ->
  SetTyped q G x (C (Or (Then (One a) b) (Then (One a) c))) r ->
  SetTyped q G x (C (Then (One a) (Or b c))) r.
Proof.
  intro X. pose proof (share_then _ b c (shareable_collector _ a first_collector)) as H.
  destruct (sharing_in_context _ _ C H X) as [_ [_ [T _]]]. apply T.
Qed.
Theorem assert_sharing_preserves_typing q G x a b c C r : context C ->
  SetTyped q G x (C (Or (Then (AssertOne a) b) (Then (AssertOne a) c))) r ->
  SetTyped q G x (C (Then (AssertOne a) (Or b c))) r.
Proof.
  intro X. pose proof (share_then _ b c (shareable_collector _ a assert_collector)) as H.
  destruct (sharing_in_context _ _ C H X) as [_ [_ [T _]]]. apply T.
Qed.

Print Assumptions sharing_in_context.
Print Assumptions shareable_collector.
Print Assumptions share_then.
Print Assumptions share_let.
Print Assumptions share_local.
Print Assumptions sharing_preserves_typing.
Print Assumptions assert_sharing_preserves_typing.
