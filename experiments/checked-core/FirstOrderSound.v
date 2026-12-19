Require Export FirstOrderFrames.
Import ListNotations.

Definition returns m (t:trace row) :=
  forall e, In e t -> exists r, e = Answer r /\ view typeOf r = outputs m.
Definition implements (ms:signature) (f:proc) :=
  forall m xs, In m ms -> accepts m xs -> returns m (f xs).
Definition recursiveAt n (ms:signature) (f:proc) :=
  forall m xs, In m ms -> accepts m xs -> rankOf m xs < n -> returns m (f xs).

Lemma select_sound {A B} (R:A -> B -> Prop) (xs:list A) (ys:list B) i m :
  Forall2 R xs ys -> nth_error xs i = Some m ->
  exists f, nth_error ys i = Some f /\ R m f.
Proof.
  intros H. revert i. induction H; intros [|i] E; simpl in *; try discriminate.
  - inversion E; subst. eauto.
  - apply IHForall2,E.
Qed.
Lemma resolve n ms fs f lib who args a s ls m :
  recursiveAt n ms f -> Forall2 implements fs lib -> models n a s ->
  select ms fs who = Some ls ->
  find (matches who (load a args)) ls = Some m ->
  exists p, select f lib who = Some p /\ returns m (p (load s args)).
Proof.
  intros SelfOK Lib M E F. apply find_some in F as [I F].
  unfold matches in F. destruct (kindsEq _ _) as [K|]; [|discriminate].
  rewrite (same_load n a s args M) in K.
  destruct who as [|i].
  - inversion E; subst. exists f; split; [reflexivity|].
    apply SelfOK; auto. eapply smaller_call; eauto.
  - destruct (select_sound _ _ _ i _ Lib E) as [p [P T]].
    exists p. split; [exact P|apply T;auto].
Qed.
Lemma invoke_sound n ms fs f lib who args a s :
  recursiveAt n ms f -> Forall2 implements fs lib -> models n a s ->
  covers (models n) (callCheck ms fs who args a) (invoke f lib who args s).
Proof.
  intros D L M. unfold callCheck,invoke.
  destruct (select ms fs who) as [ls|] eqn:E; [|apply covers_error].
  rewrite <- (separated_agree _ _ _ args M).
  destruct (separated a args); [|apply covers_error].
  destruct (find _ _) as [m|] eqn:F; [|apply covers_error].
  destruct (resolve _ _ _ _ _ _ _ _ _ _ _ D L M E F) as [p [P T]]. rewrite P.
  intros y Y. apply in_flat_map in Y as [z [Z Y]].
  destruct (T _ Z) as [r [-> K]]. apply (covers_return (R:=models n) _ _
    (save_models _ _ _ args _ _ M K) y Y).
Qed.

(* Every reachable result has a static path. Both arms see the original
   frame. The continuation receives each answer with its own bindings. *)
Theorem body_sound n ms fs f lib g :
  recursiveAt n ms f -> Forall2 implements fs lib ->
  forall a s, models n a s ->
  covers (models n) (analyze ms fs g a) (run f lib g s).
Proof.
  intros D L. induction g; intros a0 s M; cbn [analyze run].
  - apply covers_return,M.
  - apply covers_empty.
  - apply inspect_sound,M.
  - apply covers_choice; auto.
  - eapply covers_bind; [apply IHg1,M|apply IHg2].
  - eapply covers_bind; [apply expose_sound,M|].
    intros a1 s1 M1. eapply covers_bind; [apply IHg,M1|].
    intros a2 s2 M2. apply build_sound,M2.
  - apply invoke_sound; assumption.
Qed.

Lemma request_arity m xs : accepts m xs -> length xs = length (ports m).
Proof.
  unfold accepts,view,inputs. intro H. apply (f_equal (@length _)) in H.
  now rewrite !map_length in H.
Qed.
Lemma no_open s ids ps :
  view typeOf (load s ids) = map after ps -> existsb (fresh s) ids = false.
Proof.
  revert ps. induction ids as [|i ids IH]; intros [|p ps] H; simpl in *;
    try discriminate; auto.
  unfold fresh at 1. destruct (s i) eqn:E; simpl in H.
  - apply IH with ps. now injection H.
  - destruct p; discriminate.
Qed.
Lemma checked_answer n m (a:context) s :
  models n a s -> finished m (Answer a) = true ->
  returns m (complete s (length (ports m))).
Proof.
  intros M C. unfold finished in C. destruct (kindsEq _ _) as [K|]; [|discriminate].
  rewrite (same_load n a s _ M) in K.
  unfold complete. rewrite (no_open _ _ _ K).
  intros e [<-|[]]. eauto.
Qed.

(* The induction hypothesis is available at any call site, in any
   checked direction, strictly below the current invocation's rank. *)
Theorem unfolding_sound ms fs lib g fuel :
  Forall2 implements fs lib ->
  forallb (checkMode ms fs g) ms = true ->
  forall m xs, In m ms -> accepts m xs -> rankOf m xs < fuel ->
    returns m (unfoldAt lib g fuel xs).
Proof.
  intros L C. rewrite forallb_forall in C.
  induction fuel as [|k IH]; intros m xs I A B; [lia|].
  assert (D:recursiveAt (rankOf m xs) ms (unfoldAt lib g k)).
  { intros u ys U Y R. apply IH; auto; lia. }
  specialize (C _ I). apply andb_true_iff in C as [_ C]. rewrite forallb_forall in C.
  pose proof (body_sound _ _ _ _ _ g D L _ _ (initial_sound m xs A)) as S.
  cbn [unfoldAt]. intros e E. apply in_flat_map in E as [v [V E]].
  destruct (S _ V) as [[a| |] [J M]]; specialize (C _ J); try discriminate.
  destruct v as [s| |]; try contradiction.
  rewrite (request_arity _ _ A) in E. apply (checked_answer _ _ _ _ M C _ E).
Qed.
Theorem definition_sound fs lib d :
  Forall2 implements fs lib -> certify fs d = true ->
  implements (modes d) (execute lib (code d)).
Proof.
  intros L. unfold certify. destruct (modes d) as [|m ms]; [discriminate|].
  rewrite andb_true_iff. intros [_ C] u xs U A.
  apply (unfolding_sound _ _ _ _ _ L C u xs U A).
  apply Nat.lt_succ_r,rank_bound.
Qed.
Theorem library_sound ds :
  check ds = true -> Forall2 implements (map modes ds) (link (map code ds)).
Proof.
  induction ds as [|d ds IH]; [constructor|]. simpl. rewrite andb_true_iff.
  intros [T D]. specialize (IH T). constructor; auto. now apply (definition_sound _ _ _ IH).
Qed.
Theorem program_sound ds i d m xs :
  check ds = true -> nth_error ds i = Some d ->
  In m (modes d) -> accepts m xs ->
  returns m (evaluate ds i xs).
Proof.
  intros C D I A. pose proof (library_sound _ C) as L.
  assert (E : nth_error (map modes ds) i = Some (modes d)) by (rewrite nth_error_map,D;auto).
  destruct (select_sound _ _ _ _ _ L E) as [p [P T]].
  unfold evaluate,query. rewrite (nth_error_nth _ _ missing P). now apply T.
Qed.
Print Assumptions body_sound.
Print Assumptions unfolding_sound.
Print Assumptions library_sound.
Print Assumptions program_sound.
Print Assumptions erasure.
