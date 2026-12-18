(* Exactness is about the chosen induction hypothesis, not completeness
   for all true promises. Full transparency is needed for the converse. *)
Require Export TupleWitness.
Import ListNotations.

Lemma proves_exact ds d w r : clearLib ds -> components ds d w ->
  (proves ds d w r = true <-> invariant ds d w r).
Proof.
  intros V C. split; [intro H; apply proof_rule; auto|].
  intro H. pose proof (proj2 (transparent_induction _ _ _ _ V C) H) as T.
  destruct r as [[i j] u]. destruct i,j,u; first [reflexivity|exact T].
Qed.
Lemma invariant_inhabited ds d w i : components ds d w -> invariant ds d w i ->
  forall n, exists k, inside i n k.
Proof.
  intros C I n. pose proof (invariant_sound ds d w i (repeat 0 n) [] C I) as S.
  rewrite repeat_length in S. exists (total ds d w (repeat 0 n) []). exact (proj2 S).
Qed.
Definition obligations h ds d w :=
  match claimFor d w, hintFor h w with
  | None, None => True
  | None, Some _ => False
  | Some r, None => invariant ds d w r
  | Some r, Some i => contained i r /\ invariant ds d w i
  end.
Theorem transparent_with h ds d :
  clearLib ds -> ok (prerequisites ds d) = true ->
  (ok (certifyWith h ds d) = true <-> forall w, obligations h ds d w).
Proof.
  intros V P.
  assert (A:forall w, modeProved h ds d w = true <-> obligations h ds d w).
  { intro w. unfold modeProved,obligations.
    destruct (claimFor d w) as [r|] eqn:M.
    - pose proof (proj2 (permitted _ _ _ _ P M)) as C.
      destruct (hintFor h w) as [i|]; [|apply proves_exact;auto].
      rewrite andb_true_iff, (proves_exact _ _ _ _ V C).
      split; intros [R I]; split; auto;
        apply (refines_spec _ _ (invariant_inhabited _ _ _ _ C I)); assumption.
    - destruct (hintFor h w); intuition discriminate. }
  rewrite verified_modes. unfold bothProved. rewrite andb_true_iff, !A.
  split; [intros [_ [F B]] [];assumption|auto].
Qed.
Definition claimsHold ds d :=
  forall w r, claimFor d w = Some r -> invariant ds d w r.
Theorem transparent_certificate ds d :
  clearLib ds -> ok (prerequisites ds d) = true ->
  (ok (certifyRecursive ds d) = true <-> claimsHold ds d).
Proof.
  intros V P. rewrite (transparent_with noHints _ _ V P). unfold claimsHold,obligations.
  split.
  - intros A w r M. specialize (A w). rewrite M in A. destruct w;exact A.
  - intros A w. destruct (claimFor d w) as [r|] eqn:M; destruct w; first [exact I|eapply A;exact M].
Qed.
Theorem safety_certificate ds d :
  ok (prerequisites ds d) = true ->
  (forall w r, claimFor d w = Some r -> r = safetyOnly) ->
  ok (certifyRecursive ds d) = true.
Proof.
  intros P H. apply verified_modes. split; auto.
  assert (A:forall w, modeProved noHints ds d w = true).
  { intro w. unfold modeProved. destruct (claimFor d w) as [r|] eqn:M;
      [rewrite (H _ _ M)|]; destruct w;reflexivity. }
  unfold bothProved. now rewrite !A.
Qed.
Print Assumptions transparent_with.
Print Assumptions transparent_certificate.
Print Assumptions safety_certificate.

(* Compare two valid presentations with the same public contracts and
   private hypotheses. The bodies and component contracts may differ. *)
Section Coherence.
Variable ds : list definition.
Variable d : recursive.
Variable ds' : list definition.
Variable d' : recursive.
Hypothesis V : clearLib ds.
Hypothesis P : ok (prerequisites ds d) = true.
Hypothesis V' : clearLib ds'.
Hypothesis P' : ok (prerequisites ds' d') = true.
Hypothesis M : forall w, claimFor d w = claimFor d' w.
Hypothesis E : forall w r, claimFor d w = Some r ->
  (forall xs, answers ds (baseCase d) w xs = answers ds' (baseCase d') w xs) /\
  (forall a, heads ds d w a = heads ds' d' w a).

Theorem certificate_coherence h : certifyWith h ds d = certifyWith h ds' d'.
Proof.
  assert (A:forall w, modeProved h ds d w = modeProved h ds' d' w).
  { intro w. unfold modeProved. rewrite <- M.
    destruct (claimFor d w) as [r|] eqn:R; [|reflexivity].
    destruct (E w r R) as [B H].
    pose proof (proj2 (permitted _ _ _ _ P R)) as C.
    rewrite M in R. pose proof (proj2 (permitted _ _ _ _ P' R)) as C'.
    assert (D:forall i, proves ds d w i = proves ds' d' w i).
    { intro i. pose proof (induction_coherence _ _ _ _ _ i V C V' C' B H) as T.
      destruct i as [[a b] u]. destruct a,b,u; first [reflexivity|exact T]. }
    destruct (hintFor h w); now rewrite D. }
  unfold certifyWith,bothProved. rewrite !A.
  destruct (prerequisites ds d), (prerequisites ds' d'); auto;discriminate.
Qed.
Theorem recursive_count_coherence :
  ok (certifyRecursive ds d) = ok (certifyRecursive ds' d').
Proof. unfold certifyRecursive. now rewrite certificate_coherence. Qed.

Lemma rejection_coherence q : rejectAt ds d q = rejectAt ds' d' q.
Proof.
  destruct (claimFor d (wayOf q)) as [r|] eqn:R.
  - assert (R' : claimFor d' (wayOf q) = Some r) by now rewrite <- M.
    apply eq_true_iff_eq.
    rewrite (transparent_rejection _ _ _ _ V P R), (transparent_rejection _ _ _ _ V' P' R').
    destruct (E _ _ R) as [B H].
    pose proof (proj2 (permitted _ _ _ _ P R)) as C.
    pose proof (proj2 (permitted _ _ _ _ P' R')) as C'.
    assert (A: forall xs ys,
        total ds d (wayOf q) xs ys = total ds' d' (wayOf q) xs ys).
    { intros xs ys. induction xs as [|a xs IH].
      - rewrite !empty_total. apply B.
      - rewrite (step_total _ _ _ _ _ _ C), (step_total _ _ _ _ _ _ C'), IH, H.
        unfold stops. destruct (wayOf q); [reflexivity|now rewrite B]. }
    assert (K : length (runRecursive ds d q) = length (runRecursive ds' d' q)).
    { destruct q; apply A. }
    unfold violation. now rewrite K.
  - unfold rejectAt,against. now rewrite P,P', <- M, R.
Qed.
Theorem shared_reports tests h :
  diagnoseWith tests h ds d = diagnoseWith tests h ds' d'.
Proof.
  assert (F: search tests ds d = search tests ds' d').
  { rewrite !search_spec. induction tests; [reflexivity|].
    cbn [find]. now rewrite rejection_coherence, IHtests. }
  unfold diagnoseWith. now rewrite certificate_coherence, F.
Qed.
End Coherence.
Print Assumptions certificate_coherence.
Print Assumptions recursive_count_coherence.
Print Assumptions shared_reports.
