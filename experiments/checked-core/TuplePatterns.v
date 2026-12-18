(* Nonrecursive relations on two flat tuples of numbers.
   A clause relates two fixed prefixes by an existing numeric relation.
   End requires an empty remainder. Rest copies the untouched suffix.
   Only the numeric relation sees prefix slots, always left then right.
   No annotation is consulted at runtime. *)
Require Export TupleSamples.
Import ListNotations.

Inductive way := Forward | Backward.
Inductive ending := End | Rest.
Record clause := Pattern {
  leftWidth : nat; rightWidth : nat; endingAt : ending; relation : nat
}.
Record tupleDefinition := TuplesOf { tupleModes : list contract; rules : list clause }.
Definition direction w := match w with Forward => [true;false] | Backward => [false;true] end.
Definition sourceWidth w p := match w with Forward => leftWidth p | Backward => rightWidth p end.
Definition targetWidth w p := match w with Forward => rightWidth p | Backward => leftWidth p end.
Definition fits w p n :=
  match endingAt p with
  | End => sourceWidth w p =? n
  | Rest => sourceWidth w p <=? n
  end.
Definition inputFrame w p (xs:list nat) :=
  let given := map (@Some nat) (firstn (sourceWidth w p) xs) in
  let fresh := repeat (@None nat) (targetWidth w p) in
  match w with Forward => given ++ fresh | Backward => fresh ++ given end.
Definition outputPrefix w p (r:frame) :=
  match w with
  | Forward => skipn (leftWidth p) r
  | Backward => firstn (leftWidth p) r end.
Definition produce w p (xs:list nat) a :=
  match a with
  | Fault e => Fault e
  | Give r => Give (outputPrefix w p r ++ map (@Some nat) (skipn (sourceWidth w p) xs))
  end.
Definition runClause ds w p xs : trace :=
  if fits w p (length xs) then
    map (produce w p xs) (program ds (relation p) (inputFrame w p xs))
  else [].
Definition runTuples ds d w xs := flat_map (fun p => runClause ds w p xs) (rules d).

Theorem tuple_erasure ds ds' d d' w xs :
  map body ds = map body ds' -> rules d = rules d' ->
  runTuples ds d w xs = runTuples ds' d' w xs.
Proof.
  intros E R. unfold runTuples,runClause. rewrite R,(same_bodies _ _ E). reflexivity.
Qed.

(* A prefix mode already guarantees that every output has the right
   shape. The count proof below also tracks the shared input values. *)
Definition prefixMode w p :=
  let a := match w with Forward => true | Backward => false end in
  repeat a (leftWidth p) ++ repeat (negb a) (rightWidth p).
Definition findDirection ms dirs := find (fun c => sameMode (directions c) dirs) ms.
Definition clauseBounds ds w p n :=
  if fits w p n then
    match nth_error ds (relation p) with
    | Some d =>
        match findDirection (modes d) (prefixMode w p) with
        | Some c => Bounds (lower c) (upper c)
        | None => Problem MissingMode end
    | None => Problem MissingMode end
  else exact 0.
Lemma indexed_modes ds i d : ok (certify ds) = true ->
  nth_error ds i = Some d -> meets d (program ds i).
Proof.
  revert i. induction ds as [|a ds IH]; intros [|i] C N; try discriminate.
  - inversion N; subst. apply certified_modes,C.
  - apply IH; [apply ok_require in C; apply C|exact N].
Qed.
Lemma fits_min w p n : fits w p n = true -> sourceWidth w p <= n.
Proof.
  unfold fits. destruct (endingAt p); [rewrite Nat.eqb_eq|rewrite Nat.leb_le]; lia.
Qed.
Lemma mode_known xs : mode (map (@Some nat) xs) = repeat true (length xs).
Proof. induction xs; simpl; congruence. Qed.
Lemma mode_fresh n : mode (repeat None n) = repeat false n.
Proof. induction n; simpl; congruence. Qed.
Lemma entry_mode w p xs : fits w p (length xs) = true ->
  mode (inputFrame w p xs) = prefixMode w p.
Proof.
  intro F. apply fits_min in F. destruct w; unfold inputFrame, prefixMode;
    unfold mode; rewrite map_app; fold mode;
    rewrite mode_known, mode_fresh, firstn_length, Nat.min_l by exact F; reflexivity.
Qed.
Lemma complete_length s r : complete s r -> length r = length s.
Proof. intros [E _]. induction E; simpl; congruence. Qed.
Lemma complete_prefix w p xs r : fits w p (length xs) = true ->
  complete (inputFrame w p xs) r ->
  length (outputPrefix w p r) = targetWidth w p.
Proof.
  intros F R. apply fits_min in F. apply complete_length in R.
  destruct w; unfold inputFrame in R; rewrite app_length, map_length,
    firstn_length, repeat_length, Nat.min_l in R by exact F;
    cbn [outputPrefix targetWidth sourceWidth] in *;
    rewrite ?skipn_length, ?firstn_length; lia.
Qed.
Lemma full_prefix w p r : full r = true -> full (outputPrefix w p r) = true.
Proof.
  unfold full. intro H. pose proof (firstn_skipn (leftWidth p) r) as E.
  rewrite <- E, forallb_app in H. apply andb_true_iff in H. destruct w; apply H.
Qed.
Lemma full_known xs : full (map (@Some nat) xs) = true.
Proof. induction xs; simpl; auto. Qed.

(* A successful clause returns a fully known tuple with a precise length. *)
Definition outputShape w p n r :=
  full r = true /\ length r = targetWidth w p + (n - sourceWidth w p).
Theorem clause_sound ds w p xs : ok (certify ds) = true ->
  covers (outputShape w p (length xs)) (clauseBounds ds w p (length xs))
    (runClause ds w p xs).
Proof.
  intros C. unfold clauseBounds,runClause.
  destruct (fits w p (length xs)) eqn:F; [|apply empty_exact].
  destruct (nth_error ds (relation p)) as [d|] eqn:N; [|exact I].
  destruct (findDirection (modes d) (prefixMode w p)) as [c|] eqn:L; [|exact I].
  assert (M : lookup (modes d) (inputFrame w p xs) = Some c).
  { unfold lookup. rewrite entry_mode by exact F. exact L. }
  destruct (indexed_modes ds _ d C N _ c M) as [H B].
  cbn [covers]. rewrite map_length, Forall_map. split; [|exact B].
  eapply Forall_impl; [|exact H]. intros [r|e] R; [|contradiction].
  cbn [produce clean]. unfold outputShape. split.
  - unfold full. rewrite forallb_app. apply andb_true_iff. split.
    + apply full_prefix. exact (proj2 R).
    + apply full_known.
  - rewrite app_length, map_length, skipn_length, (complete_prefix w p xs r F R).
    reflexivity.
Qed.

Definition closedTuple (r:frame) := full r = true.
Definition supports ms dirs :=
  match findDirection ms dirs with Some _ => true | None => false end.
Definition supportsClause ds w p :=
  match nth_error ds (relation p) with
  | Some d => supports (modes d) (prefixMode w p)
  | None => false end.

(* Keep alternatives on the same input until after addition. All calls
   use the numeric interface, which hides declared bodies even here. *)
Definition armCount ds w p n xs :=
  if fits w p (length xs) then
    interfaces ds (relation p) n (inputFrame w p xs) count
  else exact 0.
Definition countAt ds w ps n xs :=
  fold_right (fun p b => plus (armCount ds w p n xs) b) (exact 0) ps.
Definition widest w ps := fold_right (fun p k => Nat.max (sourceWidth w p) k) 0 ps.
Definition casesFor ds w ps := samples (widest w ps) (visibleValues ds).
Definition checkRow ds w ps c (r:sample) :=
  assess c (countAt ds w ps (fst r) (snd r)).
Definition checkPrefixes ds w ps c :=
  if forallb (supportsClause ds w) ps
  then choose (casesFor ds w ps) (checkRow ds w ps c)
  else Problem MissingMode.
Definition checkDirection ds ps c :=
  match directions c with
  | [true;false] => checkPrefixes ds Forward ps c
  | [false;true] => checkPrefixes ds Backward ps c
  | _ => Problem MissingMode
  end.
Definition certifyTuples ds d :=
  require (certify ds)
    (if wellFormed 2 (tupleModes d)
     then choose (tupleModes d) (checkDirection ds (rules d))
     else Problem Outside).
Definition inferTuples ds d w :=
  match certifyTuples ds d with
  | Problem e => Problem e
  | _ => match findDirection (tupleModes d) (direction w) with
         | None => Problem MissingMode
         | Some c => Bounds (lower c) (upper c)
         end
  end.

Lemma indexed_monitor ds i d : ok (certify ds) = true ->
  nth_error ds i = Some d -> meets d (monitored ds i).
Proof.
  revert i. induction ds as [|a ds IH]; intros [|i] C N; try discriminate.
  - inversion N; subst. apply monitored_certified_modes,C.
  - apply IH; [apply ok_require in C; apply C|exact N].
Qed.

Lemma represented_fit k f xs ys w p :
  represents k f xs ys -> sourceWidth w p <= k ->
  fits w p (length ys) = fits w p (length xs).
Proof.
  intros [L _] B. unfold fits. apply eq_true_iff_eq.
  destruct (endingAt p); [rewrite !Nat.eqb_eq|rewrite !Nat.leb_le]; lia.
Qed.
Lemma represented_frame k f xs ys w p :
  represents k f xs ys -> sourceWidth w p <= k ->
  inputFrame w p ys = code f (inputFrame w p xs).
Proof.
  intros R J. unfold inputFrame,code. rewrite (prefix_rep _ _ _ _ _ R J).
  assert (A:forall m,map (option_map f) (repeat (@None nat) m) = repeat None m)
    by (induction m; simpl; congruence).
  destruct w; rewrite map_app,A,!map_map; reflexivity.
Qed.

(* The public evaluator may run the prefix call without its annotations.
   Certification supplies both the ground outputs and absence of faults.
   The more precise abstract count comes from the shared sample. *)
Definition reliable b t := covers closedTuple b t /\ b <> Problem CountViolation.
Lemma arm_count_sound ds w p n xs ys k f :
  ok (certify ds) = true -> supportsClause ds w p = true ->
  incl (visibleValues ds) n -> injection (visibleValues ds) f ->
  represents k f xs ys -> sourceWidth w p <= k ->
  reliable (armCount ds w p n ys) (runClause ds w p xs).
Proof.
  intros C P N F R W. unfold armCount. rewrite (represented_fit _ _ _ _ w p R W).
  destruct (fits w p (length xs)) eqn:A.
  2: { unfold runClause. rewrite A. split; [apply empty_exact|discriminate]. }
  unfold supportsClause,supports in P.
  destruct (nth_error ds (relation p)) as [d|] eqn:D; [|discriminate].
  destruct (findDirection (modes d) (prefixMode w p)) as [c|] eqn:M; [|discriminate].
  assert (L:lookup (modes d) (inputFrame w p xs) = Some c).
  { unfold lookup. rewrite entry_mode by exact A. exact M. }
  pose proof (proj1 (indexed_monitor ds _ d C D _ c L)) as T.
  pose proof (library_sound ds C _ (incl_refl _) (relation p)
    n f (inputFrame w p xs) count unit N F (terminal _ _ _)) as H.
  rewrite bind_return in H.
  rewrite (represented_frame _ _ _ _ _ _ R W).
  destruct (interfaces _ _ _ _ _) as [l u|e] eqn:E.
  - split; [|discriminate]. destruct H as [_ B].
    pose proof (clause_sound ds w p xs C) as S.
    unfold clauseBounds in S. rewrite A,D,M in S.
    split.
    + eapply Forall_impl; [|exact (proj1 S)]. intros [r|e] G; [apply G|contradiction].
    + unfold runClause. rewrite A,map_length, <- (bare_library _ _ _ (clean_normal _ _ T)).
      exact B.
  - split; [exact I|]. intro X. inversion X; subst. destruct H as [H|H]; [discriminate|].
    rewrite Forall_forall in T. apply (T _ H).
Qed.
Lemma reliable_plus b c t u : reliable b t -> reliable c u ->
  reliable (plus b c) (t++u).
Proof.
  intros [A B] [D E]. split; [apply plus_sound; auto|].
  destruct b as [l h|e],c as [m v|a]; try discriminate; auto.
  cbn [plus both]. destruct (worst_member e a) as [-> | ->]; auto.
Qed.
Lemma count_at_sound ds w ps n xs ys k f :
  ok (certify ds) = true -> forallb (supportsClause ds w) ps = true ->
  incl (visibleValues ds) n -> injection (visibleValues ds) f ->
  represents k f xs ys -> widest w ps <= k ->
  reliable (countAt ds w ps n ys) (flat_map (fun p => runClause ds w p xs) ps).
Proof.
  intros C P N F R. induction ps as [|p ps IH]; intro W.
  - split; [apply empty_exact|discriminate].
  - apply andb_true_iff in P as [A B]. cbn [widest fold_right] in W.
    apply reliable_plus.
    + eapply arm_count_sound; [exact C|exact A|exact N|exact F|exact R|lia].
    + apply IH; auto. unfold widest; lia.
Qed.

Lemma tuple_checked ds d w c :
  ok (certifyTuples ds d) = true ->
  findDirection (tupleModes d) (direction w) = Some c ->
  ok (certify ds) = true /\ ok (checkPrefixes ds w (rules d) c) = true.
Proof.
  intros C E. apply ok_require in C as [A B]. split; auto.
  destruct (wellFormed _ _) eqn:F; [|discriminate].
  apply find_some in E as [I D]. apply same_true in D.
  assert (H: ok (checkDirection ds (rules d) c) = true).
  { eapply (choose_cases _ _ (checkDirection ds (rules d)) c
      (fun b => ok b = true -> ok (checkDirection ds (rules d) c) = true));
      [apply implication_join|exact I|auto|exact B]. }
  unfold checkDirection in H. rewrite D in H. destruct w; exact H.
Qed.
Lemma prefixes_sound ds w ps c xs :
  ok (certify ds) = true -> ok (checkPrefixes ds w ps c) = true ->
  covers closedTuple (Bounds (lower c) (upper c)) (flat_map (fun p => runClause ds w p xs) ps).
Proof.
  intros A B.
  unfold checkPrefixes in B.
  destruct (forallb _ _) eqn:P; [|discriminate].
  destruct (samples_cover (widest w ps) _ _ _ xs
     (incl_refl (visibleValues ds)) (identity _))
    as [n [g [ys [I [[N [F _]] R]]]]].
  pose proof (count_at_sound _ _ _ _ _ _ _ _ A P N F R (le_n _)) as S.
  eapply pass; [|exact (proj1 S)].
  eapply (choose_cases _ _ (checkRow ds w ps c) (n,ys)
     (fun b => ok b = true -> ok (checkRow ds w ps c (n,ys)) = true));
     [apply implication_join|exact I|auto|exact B].
Qed.
Theorem tuple_modes ds d w c xs : ok (certifyTuples ds d) = true ->
  findDirection (tupleModes d) (direction w) = Some c ->
  covers closedTuple (Bounds (lower c) (upper c)) (runTuples ds d w xs).
Proof.
  intros C E. destruct (tuple_checked ds d w c C E) as [A B].
  apply prefixes_sound; auto.
Qed.
Theorem tuple_sound ds d w xs :
  covers closedTuple (inferTuples ds d w) (runTuples ds d w xs).
Proof.
  unfold inferTuples. destruct (certifyTuples ds d) eqn:C; [|exact I].
  destruct (findDirection _ _) eqn:L; [|exact I]. apply (tuple_modes ds d w _ xs); auto.
  rewrite C; reflexivity.
Qed.

(* A count refutation now needs a concrete prefix, not just a length.
   Extract it from the same finite cases used by the checker. *)
Definition badRow ds w ps c r :=
  match checkRow ds w ps c r with Problem CountViolation => true | _ => false end.
Definition tupleConflicts ds w ps c :=
  map snd (filter (badRow ds w ps c) (casesFor ds w ps)).
Theorem tuple_counterexample ds d :
  ok (certify ds) = true -> certifyTuples ds d = Problem CountViolation ->
  exists w c xs,
    In c (tupleModes d) /\ directions c = direction w /\
    In xs (tupleConflicts ds w (rules d) c) /\
    length xs <= S (widest w (rules d)) /\
    let size := length (runTuples ds d w xs) in
    size < lower c \/ ~ within (upper c) size.
Proof.
  intros C T. unfold certifyTuples in T. destruct (certify ds) eqn:L; [|discriminate].
  cbn [require] in T. destruct (wellFormed _ _); [|discriminate].
  destruct (tupleModes d) as [|a ms]; [discriminate|].
  apply chosen_problem in T as [c [I E]]; [|discriminate].
  assert (A:exists w, directions c = direction w /\
                   checkPrefixes ds w (rules d) c = Problem CountViolation).
  { unfold checkDirection in E.
    destruct (directions c) as [|[|] [|[|] [|b rest]]]; try discriminate;
      [exists Forward|exists Backward]; auto. }
  destruct A as [w [W D]]. unfold checkPrefixes in D.
  destruct (forallb _ _) eqn:P; [|discriminate].
  apply chosen_problem in D as [[n xs] [J H]]; [|unfold casesFor;destruct (widest _ _); discriminate].
  destruct (sample_bound _ _ _ _ J) as [N B].
  exists w,c,xs. split;auto. split;auto. split.
  - apply in_map_iff. exists (n,xs). split;auto. apply filter_In. unfold badRow. rewrite H. auto.
  - split;auto.
    assert (R:represents (widest w (rules d)) (fun x=>x) xs xs).
    { split; [auto|rewrite map_id;auto]. }
    destruct (count_at_sound _ _ _ _ _ _ _ _ ltac:(rewrite L;reflexivity)
      P N (identity _) R (le_n _)) as [S NE].
    unfold checkRow in H. cbn [fst snd] in H.
    destruct (countAt _ _ _ _ _) as [low u|e]; [|simpl in H;congruence].
    pose proof (assessed_problem c (Bounds low u) _ _ (conj (clean_normal _ _ (proj1 S)) (proj2 S))
      H ltac:(discriminate) ltac:(discriminate)) as V.
    destruct V as [V|[_ V]]; [|exact V].
    destruct S as [S _]. rewrite Forall_forall in S. exact (False_rect _ (S _ V)).
Qed.
Print Assumptions tuple_erasure.
Print Assumptions tuple_sound.
Print Assumptions clause_sound.
Print Assumptions tuple_counterexample.
