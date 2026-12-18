Require Export TupleRecursion.
Import ListNotations.

(* The base compares two tuples. Each step contributes the multiplicity
   of one head pair times the multiplicity of the remaining triple. *)
Definition target w xs ys a :=
  match w,a with
  | Forward, Built z => matches (ground xs) (Give z)
  | Backward, Parts x y => matches (ground xs) (Give x) && matches (ground ys) (Give y)
  | _,_ => false
  end.
Definition occurrences w xs ys t := length (filter (target w xs ys) t).
Lemma occurrences_app w xs ys t u :
  occurrences w xs ys (t++u) = occurrences w xs ys t + occurrences w xs ys u.
Proof. unfold occurrences. now rewrite filter_app,app_length. Qed.
Lemma base_occurrences ds d w xs ys zs :
  occurrences w xs ys (offerBase ds d w zs) =
  match w with
  | Forward => hits xs (runTuples ds (baseCase d) w zs)
  | Backward => match xs with
    | [] => hits ys (runTuples ds (baseCase d) w zs)
    | _ => 0 end
  end.
Proof.
  unfold occurrences,offerBase,hits.
  induction (runTuples ds (baseCase d) w zs) as [|[r|e] t IH];
    destruct w, xs; simpl in *; auto;
    repeat match goal with |- context [if ?b then _ else _] => destruct b eqn:? end;
    simpl; congruence.
Qed.

Lemma singleton_output ds d w a :
  ok (inferTuples ds d w) = true -> forallb sameWidth (rules d) = true ->
  Forall (fun z => exists b, z = Give [Some b]) (runTuples ds d w [a]).
Proof.
  intros C W. apply inferred_support in C as [A B].
  rewrite forallb_forall in B,W. unfold runTuples. apply Forall_forall.
  intros z I. apply in_flat_map in I as [p [P J]].
  specialize (B p P). specialize (W p P).
  pose proof (clause_sound ds w p [a] A) as T.
  unfold runClause in J. unfold clauseBounds,runClause in T.
  destruct (fits _ _ _) eqn:F; [|contradiction].
  unfold supportsClause, supports in B.
  destruct (nth_error ds _); [|discriminate].
  destruct (findDirection _ _); [|discriminate].
  destruct T as [T _]. rewrite Forall_forall in T. specialize (T _ J).
  destruct z as [r|]; [|contradiction]. destruct T as [G L].
  apply fits_min in F. unfold sameWidth in W. apply Nat.eqb_eq in W.
  assert (U: length r = 1) by (destruct w; cbn [sourceWidth targetWidth length] in *;lia).
  destruct r as [|[b|] [|x r]]; try discriminate; eauto.
Qed.

Lemma prepended w xs ys a t :
  occurrences w xs ys (map (prepend [Some a]) t) =
  match xs with
  | [] => 0
  | x::xs' => if a =? x then occurrences w xs' ys t else 0
  end.
Proof.
  unfold occurrences. induction t as [|v t IH]; destruct xs as [|x xs].
  - reflexivity.
  - destruct (a =? x); reflexivity.
  - destruct w,v; simpl in *; auto.
  - assert (E: target w (x::xs) ys (prepend [Some a] v) =
               ((a =? x) && target w xs ys v)).
    { destruct w,v; simpl; destruct (a =? x); simpl; auto;
        destruct (overlay _ (ground xs)); reflexivity. }
    cbn [map filter]. rewrite E. destruct (a =? x); simpl andb; auto.
    destruct (target w xs ys v); simpl; congruence.
Qed.
Lemma step_occurrences ds d w a xs ys t :
  ok (inferTuples ds (headCase d) w) = true ->
  forallb sameWidth (rules (headCase d)) = true ->
  occurrences w xs ys (oneStep ds d w a t) =
  match xs with
  | [] => 0
  | x::rest => hits [x] (runTuples ds (headCase d) w [a]) * occurrences w rest ys t
  end.
Proof.
  intros C W. unfold oneStep. pose proof (singleton_output _ _ _ a C W) as H.
  induction H as [|z zs [b ->] T IH]; [destruct xs;reflexivity|].
  cbn [flat_map extendEach]. rewrite occurrences_app,prepended,IH.
  destruct xs as [|x xs]; [reflexivity|].
  unfold hits. simpl. destruct (b =? x); simpl; auto.
Qed.

Lemma calls_checked h ds d w n : ok (boundsWith h ds d w n) = true ->
  forallb sameWidth (rules (headCase d)) = true /\
  ok (inferTuples ds (baseCase d) w) = true /\
  ok (inferTuples ds (headCase d) w) = true.
Proof.
  unfold boundsWith. destruct (certifyWith h ds d) eqn:E; [|discriminate].
  destruct (claimFor d w) as [r|] eqn:M; [|discriminate].
  destruct (recursive_entry h ds d w r ltac:(rewrite E;auto) M) as [W [C _]].
  exact (fun _ => conj W C).
Qed.

Theorem agreement_with h ds d xs ys zs :
  ok (inferWith h ds d (Join xs ys)) = true ->
  ok (inferWith h ds d (Split zs)) = true ->
  occurrences Forward zs [] (runRecursive ds d (Join xs ys)) =
  occurrences Backward xs ys (runRecursive ds d (Split zs)).
Proof.
  intros F B. apply calls_checked in F as [W [BF HF]].
  apply calls_checked in B as [_ [BB HB]].
  cbn [wayOf] in BF,HF,BB,HB. cbn [runRecursive]. revert zs. induction xs as [|x xs IH]; intros [|z zs];
    cbn [traverse]; try rewrite occurrences_app; rewrite !base_occurrences;
    try rewrite (step_occurrences _ _ Forward _ _ _ _ HF W);
    try rewrite (step_occurrences _ _ Backward _ _ _ _ HB W);
    cbn [Nat.add]; try rewrite Nat.add_0_r; try reflexivity;
    try (apply accepted_directions_agree; assumption).
  rewrite IH, (accepted_directions_agree _ _ [x] [z] HF HB). reflexivity.
Qed.
Print Assumptions agreement_with.

Theorem recursive_agreement ds d xs ys zs :
  ok (inferRecursive ds d (Join xs ys)) = true ->
  ok (inferRecursive ds d (Split zs)) = true ->
  occurrences Forward zs [] (runRecursive ds d (Join xs ys)) =
  occurrences Backward xs ys (runRecursive ds d (Split zs)).
Proof. apply agreement_with. Qed.
Print Assumptions recursive_agreement.
