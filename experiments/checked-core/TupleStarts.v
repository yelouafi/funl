(* A private list of exact counts for lengths 0,...,k-1. After those
   cases the public interval is the induction hypothesis. No tests on
   selected concrete requests enter the proof. *)
Require Export TupleRecursion.
Import ListNotations.

Definition constantCount k := Range (Line k 0) (Some (Line k 0)).
Definition prefixFact (ps:list nat) n count :=
  forall k, nth_error ps n = Some k -> count = k.
Definition fitsAt r n z :=
  match z with
  | Bounds l u => (atSize (minimum r) n <=? l) && upto u (upperAt r n)
  | Problem _ => false
  end.
Definition checkPoint ps r n z :=
  fitsAt r n z && match nth_error ps n with
  | None => true | Some k => zeroCheck (constantCount k) z end.
Definition combineAt k b h :=
  both (fun bl bu hl hu =>
    Bounds (bl + hl*k) (onUpper Nat.add bu (product hu (Some k)))) b h.
Definition transition ps r ray n b h :=
  match nth_error ps n with
  | Some k => checkPoint ps r (S n) (combineAt k b h)
  | None => stepCheck ray n r b h
  end.
Definition depthFor (ps:list nat) d w := Nat.max (length ps) (depthAfterHead d w).
Definition sampleStep ds d w ps r (z:sample) :=
  match snd z with
  | [] => true
  | a::xs => transition ps r (depthFor ps d w <? length xs) (length xs)
      (inspectStops ds d w (fst z) (a::xs))
      (inspectTuple ds (headCase d) w (fst z) [a])
  end.
Definition checkStart ds d w ps r :=
  baseCheck ds d w r &&
  (match ps with [] => true | k::_ => baseCheck ds d w (constantCount k) end) &&
  forallb (sampleStep ds d w ps r) (samples (S (depthFor ps d w)) (visibleValues ds)).

Lemma constant_at_zero k c : inside (constantCount k) 0 c -> c = k.
Proof. unfold inside,constantCount,boundsFor,upperAt,atSize; simpl; lia. Qed.
Lemma point_sound ps r n z c : checkPoint ps r n z = true ->
  describes z c -> inside r n c /\ prefixFact ps n c.
Proof.
  unfold checkPoint. rewrite andb_true_iff. intros [A B] D. split.
  - destruct z as [l u|]; [|discriminate].
    cbn [fitsAt] in A. rewrite andb_true_iff,Nat.leb_le in A.
    destruct A as [A U]. destruct D as [L M]. split; [lia|].
    destruct u,(upperAt r n); simpl in *; try discriminate; auto.
    apply Nat.leb_le in U. lia.
  - intros k K. rewrite K in B. apply constant_at_zero. eapply zero_sound; eauto.
Qed.
Lemma combined k b h z t :
  describes z b -> describes t h -> describes (combineAt k z t) (b+h*k).
Proof.
  destruct z as [l u|],t as [m v|]; try (intros;exact I).
  intros [L U] [M V]. split; [nia|].
  destruct u; destruct v as [[|v]|],k; simpl in *; try exact I; nia.
Qed.
Lemma transition_sound ps r ray n b h z t m c :
  transition ps r ray n z t = true ->
  describes z b -> describes t h ->
  fromHere ray n m -> (ray = true -> length ps <= n) ->
  inside r m c -> prefixFact ps m c ->
  inside r (S m) (b+h*c) /\ prefixFact ps (S m) (b+h*c).
Proof.
  unfold transition. destruct (nth_error ps n) as [k|] eqn:E;
    intros K B H M D C F.
  - assert (m = n).
    { destruct M as [->|[A _]]; auto. specialize (D A).
      rewrite (proj2 (nth_error_None ps n) D) in E. discriminate. }
    subst m. rewrite (F _ E). eapply point_sound; [exact K|apply combined;auto].
  - split.
    + apply step_consequence; [eapply step_check_sound; eauto|assumption].
    + apply nth_error_None in E. intros k A.
      rewrite (proj2 (nth_error_None ps (S m)) ltac:(unfold fromHere in M;lia)) in A.
      discriminate.
Qed.

Lemma started_step ds d w ps r : components ds d w ->
  checkStart ds d w ps r = true ->
  forall a xs c, inside r (length xs) c -> prefixFact ps (length xs) c ->
  let v := stops ds d w (a::xs) + heads ds d w a * c in
  inside r (S (length xs)) v /\ prefixFact ps (S (length xs)) v.
Proof.
  unfold checkStart. rewrite andb_true_iff. intros C [_ T] a xs c.
  rewrite forallb_forall in T. set (k:=depthFor ps d w).
  destruct (samples_cover (S k) _ _ _ (a::xs)
    (incl_refl (visibleValues ds)) (identity _))
    as [m [g [zs [I [[N [F _]] R]]]]].
  specialize (T _ I). destruct (sample_bound _ _ _ _ I) as [_ D].
  assert (W:depthAfterHead d w <= k) by (unfold k,depthFor;lia).
  assert (R':represents (S (depthAfterHead d w)) g (a::xs) zs).
  { split; [destruct R as [L _];lia|eapply prefix_rep;[exact R|lia]]. }
  pose proof (stops_sound _ _ _ _ _ _ _ C N F R') as B.
  destruct R as [L E]. destruct zs as [|b ys]; [discriminate|].
  cbn [firstn map] in E. injection E as -> _.
  assert (S1:represents (widest w (rules (headCase d))) g [a] [g a]).
  { split; [auto|destruct (widest _ _) as [|[|]]; reflexivity]. }
  pose proof (inspect_sound _ _ _ _ _ _ _ _ (proj2 C) N F S1 (le_n _)) as H.
  cbn [sampleStep fst snd] in T. intros A P.
  eapply transition_sound; [exact T|exact B|exact H| | |exact A|exact P].
  - unfold fromHere. rewrite Nat.ltb_lt. fold k. cbn [length] in L,D. lia.
  - rewrite Nat.ltb_lt. unfold depthFor. lia.
Qed.
(* Prove the existing public range with a finite number of extra base
   cases, then the old step rule. No new type of public range needed. *)
Theorem start_later k ds d w r :
  components ds d w ->
  (forall xs y, length xs <= k -> inside r (length xs) (total ds d w xs y)) ->
  (forall a xs, k <= length xs ->
      stepHolds r (length xs) (stops ds d w (a::xs)) (heads ds d w a)) ->
  forall xs y, guarantees w (boundsFor r (length xs)) (traverse ds d w xs y).
Proof.
  intros C Early Later xs y. split; [apply safe_from_components; apply C|].
  change (inside r (length xs) (total ds d w xs y)).
  induction xs as [|a xs IH].
  - apply Early. simpl; lia.
  - destruct (le_dec k (length xs)).
    + rewrite step_total by exact C. apply step_consequence; auto.
    + apply Early. simpl; lia.
Qed.

Theorem start_sound ds d w ps r xs y :
  components ds d w -> checkStart ds d w ps r = true ->
  guarantees w (boundsFor r (length xs)) (traverse ds d w xs y).
Proof.
  intros C H. split; [apply safe_from_components;apply C|].
  enough (inside r (length xs) (total ds d w xs y) /\
          prefixFact ps (length xs) (total ds d w xs y)) by apply H0.
  induction xs as [|a xs IH].
  - unfold checkStart in H. rewrite !andb_true_iff in H.
    destruct H as [[B T] _]. rewrite empty_total. split; [apply base_checks;auto|].
    intros k E. destruct ps; [discriminate|]. inversion E; subst.
    apply constant_at_zero. eapply base_checks; eauto.
  - rewrite step_total by exact C. apply (started_step _ _ _ _ _ C H); apply IH.
Qed.

(* Check every listed direction together. Both start proofs stay
   private and the result of each call still uses the public range. *)
Definition startFor ds d w ps :=
  match claimFor d w with None => Nat.eqb (length ps) 0 | Some r => checkStart ds d w ps r end.
Definition certifyStarts ds d joins splits :=
  ok (prerequisites ds d) && startFor ds d Forward joins && startFor ds d Backward splits.
Theorem starts_public ds d js ss q r :
  certifyStarts ds d js ss = true -> claimFor d (wayOf q) = Some r ->
  guarantees (wayOf q) (boundsFor r (sizeOfCall q)) (runRecursive ds d q).
Proof.
  unfold certifyStarts. rewrite !andb_true_iff. intros [[P J] S] M.
  pose proof (proj2 (permitted _ _ _ _ P M)) as C.
  destruct q; cbn [wayOf] in M; unfold startFor in *.
  - rewrite M in J. eapply start_sound; eauto.
  - rewrite M in S. eapply start_sound; eauto.
Qed.
Print Assumptions start_later.
Print Assumptions start_sound.
Print Assumptions starts_public.
