(* A relation may publish |whole| = |prefix| + |middle|. A step consumes
   one element from each side of that equation. A base clause can break
   it exactly when its widths differ and it actually succeeds. *)
Require Export TupleRecursiveAgreement.
Import ListNotations.

Definition totalLength a :=
  match a with
  | Built z => length z
  | Parts x y => length x + length y
  | Broken _ => 0
  end.
Definition inputLength q :=
  match q with Join x y => length x + length y | Split z => length z end.
Definition unequal d := filter (fun p => negb (sameWidth p)) (rules (baseCase d)).
Definition preservesLength ds d w :=
  ok (checkPrefixes ds w (unequal d) (Spec (direction w) 0 (Some 0))).
Definition lengthLaw ds d w :=
  forall q, wayOf q = w ->
    Forall (fun a => totalLength a = inputLength q) (runRecursive ds d q).

Lemma clause_length ds t w xs p a :
  ok (inferTuples ds t w) = true -> In p (rules t) ->
  In a (runClause ds w p xs) ->
  (totalLength (baseResult w a) = length xs <-> sameWidth p = true).
Proof.
  intros C I A. apply inferred_support in C as [L S].
  rewrite forallb_forall in S. specialize (S _ I).
  pose proof (clause_sound ds w p xs L) as T.
  unfold runClause in A. unfold runClause,clauseBounds in T.
  destruct (fits _ _ _) eqn:F; [|contradiction].
  unfold supportsClause,supports in S.
  destruct (nth_error ds _); [|discriminate].
  destruct (findDirection _ _); [|discriminate].
  destruct T as [T _]. rewrite Forall_forall in T. specialize (T _ A).
  destruct a as [r|]; [|contradiction]. destruct T as [_ H].
  unfold sameWidth. rewrite Nat.eqb_eq. apply fits_min in F.
  destruct w; cbn [baseResult totalLength targetWidth sourceWidth length Nat.add] in *; lia.
Qed.

Definition balancedBase ds d w :=
  forall xs, Forall (fun a => totalLength a = length xs) (offerBase ds d w xs).
Lemma base_criterion ds d w : components ds d w ->
  (balancedBase ds d w <->
   forall xs, flat_map (fun p => runClause ds w p xs) (unequal d) = []).
Proof.
  intros [B _]. unfold balancedBase,offerBase,runTuples,unequal. split.
  - intros H xs. specialize (H xs). rewrite Forall_map,Forall_forall in H.
    destruct (flat_map _ (filter _ _)) as [|a t] eqn:E; [reflexivity|].
    assert (I:In a (flat_map (fun p => runClause ds w p xs)
      (filter (fun p => negb (sameWidth p)) (rules (baseCase d))))) by (rewrite E;now left).
    apply in_flat_map in I as [p [P A]]. apply filter_In in P as [P U].
    assert (T:sameWidth p = true).
    { apply (proj1 (clause_length _ _ _ _ _ _ B P A)).
      apply H,in_flat_map. exists p. auto. }
    rewrite T in U. discriminate.
  - intros H xs. rewrite Forall_map,Forall_forall. intros a I.
    apply in_flat_map in I as [p [P A]]. apply (proj2 (clause_length _ _ _ _ _ _ B P A)).
    destruct (sameWidth p) eqn:W; [reflexivity|].
    assert (I:In a (flat_map (fun p => runClause ds w p xs)
      (filter (fun p => negb (sameWidth p)) (rules (baseCase d))))).
    { apply in_flat_map. exists p. split; auto. apply filter_In. now rewrite W. }
    rewrite H in I. contradiction.
Qed.
Lemma base_length_sound ds d w : components ds d w ->
  preservesLength ds d w = true -> balancedBase ds d w.
Proof.
  intros C H. apply (base_criterion _ _ _ C). intros xs.
  pose proof (proj1 (inferred_support _ _ _ (proj1 C))) as L.
  destruct (prefixes_sound _ _ _ _ xs L H) as [_ [_ A]].
  apply length_zero_iff_nil. apply Nat.le_0_r,A.
Qed.
Lemma base_length_complete ds d w : clearLib ds -> components ds d w ->
  balancedBase ds d w -> preservesLength ds d w = true.
Proof.
  intros V C B. destruct (inferred_support _ _ _ (proj1 C)) as [L S].
  assert (U:forallb (supportsClause ds w) (unequal d) = true).
  { rewrite forallb_forall in *. intros p I. apply S. apply filter_In in I. apply I. }
  apply (proj2 (transparent_counts _ _ _ _ V L U)).
  intros xs. rewrite (proj1 (base_criterion _ _ _ C) B xs). split; constructor.
Qed.

Lemma step_length ds d w a t n : components ds d w ->
  forallb sameWidth (rules (headCase d)) = true ->
  Forall (fun r => totalLength r = n) t ->
  Forall (validSolution w) t ->
  Forall (fun r => totalLength r = S n) (oneStep ds d w a t).
Proof.
  intros [_ H] W L V. unfold oneStep.
  pose proof (singleton_output _ _ _ a H W) as A.
  induction A as [|r rs [b ->] T IH]; [constructor|].
  cbn [flat_map extendEach]. rewrite Forall_app,Forall_map. split; [|exact IH].
  rewrite Forall_forall in *. intros r I. specialize (V _ I). specialize (L _ I).
  destruct r,w; try contradiction; simpl in *; auto.
Qed.
Theorem length_sound ds d w : components ds d w ->
  forallb sameWidth (rules (headCase d)) = true ->
  preservesLength ds d w = true -> lengthLaw ds d w.
Proof.
  intros C W H. pose proof (base_length_sound _ _ _ C H) as B.
  intros [xs y|xs] E; subst w; cbn [runRecursive inputLength];
    induction xs as [|a xs IH]; cbn [traverse length Nat.add].
  - apply B.
  - apply step_length; auto. apply safe_from_components;apply C.
  - apply (B []).
  - apply Forall_app. split; [apply (B (a::xs))|].
    apply step_length; auto. apply safe_from_components;apply C.
Qed.
Theorem length_exact ds d w : clearLib ds -> components ds d w ->
  forallb sameWidth (rules (headCase d)) = true ->
  (preservesLength ds d w = true <-> lengthLaw ds d w).
Proof.
  intros V C W. split; [apply length_sound;auto|].
  intro H. apply base_length_complete;auto. intro xs.
  destruct w.
  - exact (H (Join [] xs) eq_refl).
  - specialize (H (Split xs) eq_refl).
    destruct xs; [exact H|]. cbn [runRecursive traverse] in H.
    apply Forall_app in H. exact (proj1 H).
Qed.
Print Assumptions length_sound.
Print Assumptions length_exact.
