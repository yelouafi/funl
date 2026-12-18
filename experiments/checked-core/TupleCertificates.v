(* Public acceptance and evidence. No search limit enters the condition
   for verification. Two presentations may find different witnesses. *)
Require Export TupleRecursion.
Import ListNotations.

Lemma mode_accepted ds d w :
  decideMode ds d w = Verified <->
  forall r, claimFor d w = Some r -> proves ds d w r = true.
Proof.
  unfold decideMode. destruct (claimFor d w) as [r|]; [|split;auto;discriminate].
  destruct (proves ds d w r) eqn:P.
  - split; auto. intros _ t E. inversion E; subst. assumption.
  - split; [destruct (find _ _); discriminate|].
    intro H. specialize (H r eq_refl). congruence.
Qed.

Definition claimsHold ds d :=
  forall w r, claimFor d w = Some r -> invariant ds d w r.
Theorem transparent_certificate ds d :
  clearLib ds -> ok (prerequisites ds d) = true ->
  (ok (certifyRecursive ds d) = true <-> claimsHold ds d).
Proof.
  intros V P. split.
  - intros C w r M. exact (proj2 (proj2 (recursive_entry _ _ _ _ C M))).
  - intro H. apply verified_modes. split; auto.
    assert (A:forall w, decideMode ds d w = Verified).
    { intro w. apply mode_accepted. intros r M.
      pose proof (proj2 (permitted ds d w r P M)) as C.
      pose proof (proj2 (transparent_induction _ _ _ _ V C) (H w r M)) as T.
      destruct r as [[i j] u]. destruct i,j,u; first [reflexivity|exact T]. }
    auto.
Qed.

(* Permission to call a direction is separate from the strength of its
   count promise. With only safety requested there is nothing to infer
   from the counts, even with hidden and unbounded components. *)
Theorem safety_certificate ds d :
  ok (prerequisites ds d) = true ->
  (forall w r, claimFor d w = Some r -> r = safetyOnly) ->
  ok (certifyRecursive ds d) = true.
Proof.
  intros P H. apply verified_modes. split; auto.
  assert (A:forall w, decideMode ds d w = Verified).
  { intro w. apply mode_accepted. intros r M. rewrite (H _ _ M). reflexivity. }
  auto.
Qed.

(* Check a caller-provided witness, including inputs beyond the default
   search. False conveys no evidence either way. *)
Definition rejectAt ds d q :=
  if ok (prerequisites ds d)
  then match claimFor d (wayOf q) with
       | Some r => disproves ds d r q
       | None => false
       end
  else false.
Theorem reject_at_sound ds d q : rejectAt ds d q = true ->
  Forall (validSolution (wayOf q)) (runRecursive ds d q) /\
  exists r, claimFor d (wayOf q) = Some r /\ violation ds d r q.
Proof.
  unfold rejectAt. destruct (ok (prerequisites ds d)) eqn:P; [|discriminate].
  destruct (claimFor d (wayOf q)) as [r|] eqn:M; [|discriminate].
  pose proof (proj2 (permitted _ _ _ _ P M)) as C. intro H. split.
  - destruct q; apply safe_from_components; apply C.
  - exists r. split; auto. apply disproves_sound; auto.
Qed.
Theorem transparent_rejection ds d q r :
  clearLib ds -> ok (prerequisites ds d) = true ->
  claimFor d (wayOf q) = Some r ->
  (rejectAt ds d q = true <-> violation ds d r q).
Proof.
  intros V P M. unfold rejectAt. rewrite P,M. apply disproves_exact; auto.
  exact (proj2 (permitted _ _ _ _ P M)).
Qed.
Print Assumptions transparent_certificate.
Print Assumptions safety_certificate.
Print Assumptions reject_at_sound.
Print Assumptions transparent_rejection.

(* Compare public verdicts at fixed requests for certification. The
   components may have different widths, modes and written intervals,
   provided each required direction certifies on both sides. *)
Theorem recursive_count_coherence ds d ds' d' :
  clearLib ds -> ok (prerequisites ds d) = true ->
  clearLib ds' -> ok (prerequisites ds' d') = true ->
  (forall w, claimFor d w = claimFor d' w) ->
  (forall w r, claimFor d w = Some r ->
     (forall xs, answers ds (baseCase d) w xs = answers ds' (baseCase d') w xs) /\
     (forall a, heads ds d w a = heads ds' d' w a)) ->
  ok (certifyRecursive ds d) = ok (certifyRecursive ds' d').
Proof.
  intros V P V' P' M E.
  assert (A:forall w, decideMode ds d w = Verified <-> decideMode ds' d' w = Verified).
  { intro w. rewrite !mode_accepted, <- M.
    assert (D: forall r, claimFor d w = Some r -> proves ds d w r = proves ds' d' w r).
    { intros r R. destruct (E w r R) as [B H].
      pose proof (proj2 (permitted _ _ _ _ P R)) as C.
      rewrite M in R. pose proof (proj2 (permitted _ _ _ _ P' R)) as C'.
      pose proof (induction_coherence _ _ _ _ _ r V C V' C' B H) as T.
      destruct r as [[i j] u]. destruct i,j,u; first [reflexivity|exact T]. }
    split; intros L r R; [rewrite <- (D _ R)|rewrite (D _ R)]; auto. }
  apply eq_true_iff_eq. rewrite !verified_modes,!A,P,P'. reflexivity.
Qed.
Print Assumptions recursive_count_coherence.
