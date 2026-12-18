(* At a split, the base sees the same suffix whose first element the
   step sees. Inspect both before testing the induction inequality.
   At a join the base runs only at size zero, on the independent middle.
   Tuple clauses are visible. Their numeric calls use the ordinary
   interface, so a declared numeric body stays private. *)
Require Export TupleLines TuplePrecision.
Import ListNotations.

Definition inspectTuple ds t w env xs := countAt ds w (rules t) env xs.
Definition baseCheck ds d w r :=
  let check := fun z : sample =>
    zeroCheck r (inspectTuple ds (baseCase d) w (fst z) (snd z)) in
  match w with
  | Forward => forallb check (casesFor ds w (rules (baseCase d)))
  | Backward => check (visibleValues ds, [])
  end.
Definition inspectStops ds d w env zs :=
  match w with
  | Forward => exact 0
  | Backward => inspectTuple ds (baseCase d) w env zs
  end.
(* After the head, only the base can read any further. *)
Definition depthAfterHead d w :=
  match w with
  | Forward => 0
  | Backward => Nat.pred (widest w (rules (baseCase d)))
  end.
Definition stepRow ds d w r (z:sample) :=
  match snd z with
  | [] => true
  | a::xs => stepCheck (depthAfterHead d w <? length xs) (length xs) r
      (inspectStops ds d w (fst z) (a::xs))
      (inspectTuple ds (headCase d) w (fst z) [a])
  end.
Definition stepSamples ds d w := samples (S (depthAfterHead d w)) (visibleValues ds).
Definition inductionCheck ds d w r :=
  baseCheck ds d w r && forallb (stepRow ds d w r) (stepSamples ds d w).

(* These obligations quantify over concrete component counts, with no
   syntactic cases or representatives. They are sufficient for the
   claim. A true count need not itself be an inductive invariant. *)
Definition invariant ds d w r :=
  (forall y, inside r 0 (answers ds (baseCase d) w (baseInput w y))) /\
  (forall a xs, stepHolds r (length xs) (stops ds d w (a::xs)) (heads ds d w a)).

Lemma inspect_sound ds t w env xs ys k f :
  ok (inferTuples ds t w) = true ->
  incl (visibleValues ds) env -> injection (visibleValues ds) f ->
  represents k f xs ys -> widest w (rules t) <= k ->
  describes (inspectTuple ds t w env ys) (answers ds t w xs).
Proof.
  intros I N F R W. apply inferred_support in I as [C P].
  pose proof (proj1 (count_at_sound _ _ _ _ _ _ _ _ C P N F R W)) as A.
  unfold inspectTuple,answers,runTuples. destruct (countAt _ _ _ _ _); [apply A|exact I].
Qed.
Lemma inspect_concrete ds t w xs : ok (inferTuples ds t w) = true ->
  describes (inspectTuple ds t w (visibleValues ds) xs) (answers ds t w xs).
Proof.
  intro C. eapply inspect_sound; [exact C|apply incl_refl|apply identity| |apply le_n].
  split; [auto|now rewrite map_id].
Qed.
Lemma base_checks ds d w r : components ds d w -> baseCheck ds d w r = true ->
  forall y, inside r 0 (answers ds (baseCase d) w (baseInput w y)).
Proof.
  intros [B _]. destruct w; cbn [baseCheck baseInput].
  - rewrite forallb_forall. intros T y.
    destruct (samples_cover (widest Forward (rules (baseCase d))) _ _ _ y
      (incl_refl (visibleValues ds)) (identity _))
      as [m [g [zs [I [[N [F _]] R]]]]].
    exact (zero_sound _ _ _ (T (m,zs) I) (inspect_sound _ _ _ _ _ _ _ _ B N F R (le_n _))).
  - intros T _. eapply zero_sound; [exact T|apply inspect_concrete,B].
Qed.

Lemma stops_sound ds d w env xs ys f :
  components ds d w -> incl (visibleValues ds) env -> injection (visibleValues ds) f ->
  represents (S (depthAfterHead d w)) f xs ys ->
  describes (inspectStops ds d w env ys) (stops ds d w xs).
Proof.
  intros [B _] N F R. destruct w.
  - split; exact (le_n 0).
  - eapply inspect_sound; [exact B|exact N|exact F|exact R|]. cbn [depthAfterHead]. lia.
Qed.

Lemma steps_check ds d w r : components ds d w ->
  forallb (stepRow ds d w r) (stepSamples ds d w) = true ->
  forall a xs, stepHolds r (length xs) (stops ds d w (a::xs)) (heads ds d w a).
Proof.
  intros C T a xs. rewrite forallb_forall in T.
  set (k:=depthAfterHead d w).
  destruct (samples_cover (S k) _ _ _ (a::xs)
    (incl_refl (visibleValues ds)) (identity _))
    as [m [g [zs [I [[N [F _]] R]]]]].
  specialize (T _ I). pose proof (stops_sound _ _ _ _ _ _ _ C N F R) as B.
  destruct (sample_bound _ _ _ _ I) as [_ D].
  destruct R as [L E]. destruct zs as [|b ys]; [discriminate|].
  cbn [firstn map] in E. injection E as -> _.
  assert (S1:represents (widest w (rules (headCase d))) g [a] [g a]).
  { split; [auto|destruct (widest _ _) as [|[|]]; reflexivity]. }
  pose proof (inspect_sound _ _ _ _ _ _ _ _ (proj2 C) N F S1 (le_n _)) as H.
  cbn [stepRow fst snd] in T. eapply step_check_sound; [exact T|exact B|exact H|].
  unfold fromHere. rewrite Nat.ltb_lt. fold k. cbn [length] in L,D. lia.
Qed.
Theorem induction_sound ds d w r :
  components ds d w -> inductionCheck ds d w r = true -> invariant ds d w r.
Proof.
  unfold inductionCheck. rewrite andb_true_iff. intros C [B S].
  split; [apply base_checks|apply steps_check]; auto.
Qed.
Theorem invariant_sound ds d w r xs y :
  components ds d w -> invariant ds d w r ->
  guarantees w (boundsFor r (length xs)) (traverse ds d w xs y).
Proof.
  intros C [Z D]. split; [apply safe_from_components; apply C|].
  change (inside r (length xs) (total ds d w xs y)).
  induction xs as [|a xs IH].
  - rewrite empty_total. apply Z.
  - rewrite step_total by exact C. apply step_consequence; auto.
Qed.

(* Completeness for the induction rule, on supported transparent
   components. This gives a precise coherence guarantee without saying
   that every true recursive count can be proved by induction on that
   particular interval. *)
Lemma inspect_exact ds t w env xs :
  clearLib ds -> ok (inferTuples ds t w) = true ->
  inspectTuple ds t w env xs = exact (answers ds t w xs).
Proof.
  intros V C. apply inferred_support in C as [L P]. apply visible_count; auto.
Qed.
Lemma stops_exact ds d w env xs :
  clearLib ds -> components ds d w ->
  inspectStops ds d w env xs = exact (stops ds d w xs).
Proof.
  intros V [B _]. destruct w; [reflexivity|apply inspect_exact; auto].
Qed.
Lemma extend_sample k a xs m :
  fromHere (k <? length xs) (length xs) m ->
  exists ys, length ys = m /\
    represents (S k) (fun x=>x) (a::ys) (a::xs).
Proof.
  unfold fromHere. rewrite Nat.ltb_lt. intros [->|[L H]].
  - exists xs. split; auto. split; [auto|now rewrite map_id].
  - exists (xs ++ repeat 0 (m - length xs)).
    rewrite app_length,repeat_length. split; [lia|]. split.
    + cbn [length]. rewrite app_length,repeat_length. lia.
    + rewrite map_id. cbn [firstn]. rewrite firstn_app.
      replace (k - length xs) with 0 by lia. now rewrite app_nil_r.
Qed.
Lemma step_complete ds d w r :
  clearLib ds -> components ds d w -> invariant ds d w r ->
  forall z, In z (stepSamples ds d w) -> stepRow ds d w r z = true.
Proof.
  intros V C [_ A] [env [|a xs]] J; [reflexivity|].
  cbn [stepRow fst snd]. rewrite (stops_exact _ _ _ _ _ V C),
    (inspect_exact _ _ _ _ _ V (proj2 C)).
  apply step_check_exact. intros m M.
  destruct (extend_sample _ a _ _ M) as [ys [E R]].
  destruct (sample_bound _ _ _ _ J) as [N _].
  pose proof (stops_sound _ _ _ _ _ _ _ C N (identity _) R) as B.
  rewrite (stops_exact _ _ _ _ _ V C) in B.
  assert (D:stops ds d w (a::xs) = stops ds d w (a::ys)).
  { cbn [describes exact within] in B. lia. }
  rewrite D, <- E. apply A.
Qed.
Theorem transparent_induction ds d w r :
  clearLib ds -> components ds d w ->
  (inductionCheck ds d w r = true <-> invariant ds d w r).
Proof.
  intros V C. split; [apply induction_sound;auto|]. intro H.
  unfold inductionCheck. rewrite andb_true_iff,forallb_forall. split.
  - destruct H as [Z _]. destruct w; cbn [baseCheck baseInput] in *.
    + apply forallb_forall. intros z _.
      rewrite (inspect_exact _ _ _ _ _ V (proj1 C)). apply zero_exact,Z.
    + rewrite (inspect_exact _ _ _ _ _ V (proj1 C)). apply zero_exact,(Z []).
  - apply step_complete; auto.
Qed.
Corollary induction_coherence ds d ds' d' w r :
  clearLib ds -> components ds d w -> clearLib ds' -> components ds' d' w ->
  (forall xs, answers ds (baseCase d) w xs = answers ds' (baseCase d') w xs) ->
  (forall a, heads ds d w a = heads ds' d' w a) ->
  inductionCheck ds d w r = inductionCheck ds' d' w r.
Proof.
  intros V C V' C' B H. apply eq_true_iff_eq.
  rewrite (transparent_induction _ _ _ _ V C),(transparent_induction _ _ _ _ V' C').
  assert (E:forall xs, stops ds d w xs = stops ds' d' w xs).
  { destruct w; [reflexivity|exact B]. }
  split; intros [Z A]; split.
  - intro y. rewrite <- B. apply Z.
  - intros a xs. rewrite <- E, <- H. apply A.
  - intro y. rewrite B. apply Z.
  - intros a xs. rewrite E,H. apply A.
Qed.
Print Assumptions induction_sound.
Print Assumptions transparent_induction.
Print Assumptions induction_coherence.
