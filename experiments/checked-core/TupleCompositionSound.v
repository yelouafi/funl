Require Export TupleComposition.
Import ListNotations.

Definition knownSize total (n:nat) := match total with Some k => n = k | None => True end.
Definition validRow w total a := validSolution w a /\ knownSize total (totalLength a).
Definition describesRows (P:solution -> Prop) b t :=
  match b with
  | Bounds l u => Forall P t /\ l <= length t /\ within u (length t)
  | Problem _ => True
  end.
Definition respectsSummary s t :=
  describesRows (validRow (layout s) (size s)) (multiplicity s) t.

(* A successful lookup is justified by the implementation's certificate.
   Counts measure the consumed tuple. The length equation uses both parts. *)
Lemma lookup_sound fs i q r keep :
  lookupWay (map publish fs) i (wayOf q) = Available r keep ->
  let t := dispatch (map runEntry fs) i q in
  guarantees (wayOf q) (boundsFor r (sizeOfCall q)) t /\
  (keep = true -> Forall (fun a => totalLength a = inputLength q) t).
Proof.
  unfold lookupWay,dispatch. rewrite !nth_error_map.
  destruct (nth_error fs i) as [f|]; [|discriminate].
  cbn [option_map]. unfold publish.
  destruct (certifyWith (proofHints f) (numeric f) (relationCode f)) eqn:E;
    [|destruct (wayOf q);discriminate].
  assert (C:ok (certifyWith (proofHints f) (numeric f) (relationCode f)) = true)
    by (rewrite E;reflexivity).
  replace (match wayOf q with
           | Forward => joins (Modes (exportWay f Forward) (exportWay f Backward))
           | Backward => splitsInto (Modes (exportWay f Forward) (exportWay f Backward))
           end) with (exportWay f (wayOf q)) by (destruct (wayOf q);reflexivity).
  unfold exportWay. destruct (claimFor (relationCode f) (wayOf q)) as [c|] eqn:M; [|discriminate].
  intros [= <- <-]. split.
  - pose proof (published_safe (proofHints f) (numeric f) (relationCode f) q) as S.
    unfold inferWith in S. rewrite (published_interface _ _ _ _ _ C),M in S. exact S.
  - destruct (recursive_entry _ _ _ _ _ C M) as [W [B _]]. intro K.
    exact (length_sound _ _ _ B W K q eq_refl).
Qed.

Lemma size_lower q total : knownSize total (inputLength q) ->
  lowerSize (wayOf q) total <= sizeOfCall q.
Proof. destruct q,total; simpl; lia. Qed.
Lemma size_upper q total r k : knownSize total (inputLength q) ->
  within (upperAt r (sizeOfCall q)) k -> within (upperCount r total) k.
Proof.
  unfold upperAt,upperCount. destruct (maximum r) as [[a b]|]; [|auto].
  destruct total as [n|].
  - intros S U. assert (sizeOfCall q <= n) by (destruct q; simpl in *; lia).
    cbn [option_map within] in *. unfold atSize in *. nia.
  - destruct b; unfold atSize; simpl;auto;lia.
Qed.
(* Composition depends only on these obligations. Different ways of
   proving a declaration can share the same caller and the same proof. *)
Definition justifies table lib := forall i q r keep,
  lookupWay table i (wayOf q) = Available r keep ->
  let t := dispatch lib i q in
  guarantees (wayOf q) (boundsFor r (sizeOfCall q)) t /\
  (keep = true -> Forall (fun a => totalLength a = inputLength q) t).
Section CertifiedTable.
Context (table:list interface) (lib:list (request -> list solution)).
Hypothesis certified : justifies table lib.
Lemma call_certified i q total :
  knownSize total (inputLength q) ->
  respectsSummary (callSummary table i (wayOf q) total)
           (dispatch lib i q).
Proof.
  intro S. unfold callSummary. destruct (lookupWay _ _ _) as [r keep|] eqn:E; [|exact I].
  destruct (certified _ _ _ _ E) as [[T [L U]] K]. split.
  - rewrite Forall_forall in *. intros a A. split; [apply T,A|].
    destruct keep; [|exact I]. specialize (K eq_refl).
    now rewrite (K a A).
  - split; [|eapply size_upper; eauto].
    pose proof (size_lower _ _ S) as B. unfold atSize in *. nia.
Qed.
Lemma single_certified op w total a :
  validRow w total a ->
  respectsSummary (singleStep table op w total) (send lib op a).
Proof.
  intros [V S]. destruct op as [i [|]|],w,a as [z|x y|e]; try contradiction; try exact I.
  - destruct V as [F G]. destruct (full_ground _ F) as [xs ->].
    destruct (full_ground _ G) as [ys ->]. cbn [send]. rewrite !read_ground.
    apply (call_certified i (Join xs ys)). unfold ground in S.
    cbn [totalLength] in S. now rewrite !map_length in S.
  - destruct (full_ground _ V) as [zs ->]. cbn [send]. rewrite read_ground.
    apply (call_certified i (Split zs)). unfold ground in S.
    cbn [totalLength] in S. now rewrite map_length in S.
  - split; [|split;constructor]. constructor; [|constructor].
    split; [destruct V;split;assumption|]. cbn [totalLength]. now rewrite Nat.add_comm.
Qed.

(* Each continuation sees a single incoming row. Its actual number of
   results may depend on that row, so only the bounds are multiplied. *)
Lemma row_totals (P:solution -> Prop) Q t k m v :
  Forall P t -> (forall a, P a -> describesRows Q (Bounds m v) (k a)) ->
  Forall Q (flat_map k t) /\ length t*m <= length (flat_map k t) /\
  (forall n, v = Some n -> length (flat_map k t) <= length t*n).
Proof.
  intros T K. induction T as [|a t A T [V [L U]]]; [simpl;auto|].
  destruct (K _ A) as [R [B C]]. cbn [flat_map]. rewrite Forall_app,app_length.
  split; auto. split; cbn [length Nat.mul]; [lia|].
  intros n E. specialize (U n E). rewrite E in C. unfold within in C. lia.
Qed.
Lemma repeat_rows P Q t k l u b :
  describesRows P (Bounds l u) t -> (forall a, P a -> describesRows Q b (k a)) ->
  describesRows Q (repeatBounds l u b) (flat_map k t).
Proof.
  intros [T [L U]] K.
  destruct (Nat.eq_dec (length t) 0) as [Z|Z].
  - apply length_zero_iff_nil in Z. subst t. simpl in L.
    destruct u as [[|n]|], b as [m v|]; cbn [repeatBounds scale];
      destruct l; simpl in *; try lia; try exact I;
      try (destruct v as [[|v]|]); simpl; repeat split; try constructor; try lia.
  - assert (u <> Some 0) by (intros ->; simpl in U;lia).
    destruct b as [m v|].
    + destruct (row_totals _ _ _ _ _ _ T K) as [V [B C]].
      destruct u as [[|n]|],v as [[|j]|],l; simpl in *; try contradiction;
        split; auto; split; try exact I; try nia.
      all: first [specialize (C 0 eq_refl) | specialize (C (S j) eq_refl)]; nia.
    + destruct u as [[|n]|], l; try contradiction; exact I.
Qed.
Lemma advance_certified op s t :
  respectsSummary s t ->
  respectsSummary (advance table s op) (flat_map (send lib op) t).
Proof.
  destruct s as [w total [l u|e]]; [|intros;exact I]. intro H.
  apply (repeat_rows (validRow w total)); [exact H|].
  intros a A. apply single_certified,A.
Qed.
Theorem rows_certified p s t :
  respectsSummary s t ->
  respectsSummary (analyzeRows table p s) (runRows lib p t).
Proof.
  revert s t. induction p; intros s t H; [exact H|]. apply IHp,advance_certified,H.
Qed.
Theorem pipeline_sound p xs :
  respectsSummary (analyzeQuery table p (length xs)) (runRows lib p [Built (ground xs)]).
Proof.
  apply rows_certified. split; [|split;constructor]. constructor; [|constructor].
  split; [apply full_known|]. unfold ground. apply map_length.
Qed.
End CertifiedTable.

Definition call_sound fs := call_certified _ _ (lookup_sound fs).
Definition single_sound fs := single_certified _ _ (lookup_sound fs).
Definition advance_sound fs := advance_certified _ _ (lookup_sound fs).
Definition rows_sound fs := rows_certified _ _ (lookup_sound fs).
Theorem query_sound fs p xs :
  respectsSummary (inferQuery fs p (length xs)) (runQuery fs p xs).
Proof.
  apply pipeline_sound. exact (lookup_sound fs).
Qed.
Print Assumptions lookup_sound.
Print Assumptions pipeline_sound.
Print Assumptions advance_sound.
Print Assumptions rows_sound.
Print Assumptions query_sound.
