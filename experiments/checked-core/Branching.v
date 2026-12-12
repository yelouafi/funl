(* Branch-sensitive checking at a concrete entry rank. The previous
   refinement pass remains available for the inclusion proof. *)
Require Import Core Erasure Termination ProgressErasure Refinement.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.

Definition arm (q : spec) (p : option spec) :=
  match p with
  | Some a => if fits a q then Some (fst q, snd a) else None
  | None => None
  end.

(* Treat the annotated shape as the interface. The interval is a proof
   obligation. Only widen counts to cover the alternatives still possible. *)
Definition choose which (q : spec) (z p : option spec) :=
  match which with
  | EmptyOnly => arm q z
  | NonemptyOnly => arm q p
  | Both =>
      match arm q z, arm q p with
      | Some (_,a), Some (_,b) => Some (fst q, hull a b)
      | _, _ => None
      end
  end.

(* A recursive call with a known empty input has rank zero. *)
Definition callBound (empty : bool) root g (f : curve) :=
  if empty && (0 <? root) then meet (atGap g f root) (f 0) else atGap g f root.

Section Traversal.
Variable domain : shape.
Variable declared : spec.
Variable root : nat.
Variable f : curve.

Fixpoint inspect (gs : list gap) g empty e (ctx : list shape) t : option spec :=
  let node := inferNode domain declared ctx e t in
  let here := inspect gs g empty in
  match e with
  | Or a b => node (here a) (here b)
  | Then a b => node (here a) (inspect gs (output (analyze gs g a)) false b)
  | LetIn a b => node (here a) (inspect (output (analyze gs g a) :: gs) g empty b)
  | Cases q z p =>
      if subtype t Number then
        choose (live root (localGap empty root g)) q (inspect gs g true z ctx Number)
          (inspect gs (down g) false p ctx Number)
      else None
  | TupleCases q z p =>
      if subtype t Tuple then
        choose (live root (localGap empty root g)) q (inspect gs g true z ctx Tuple)
          (inspect (Untracked :: gs) (down g) false p (Number :: ctx) Tuple)
      else None
  | Each => if subtype t Tuple then Some (Number,elements (localGap empty root g) root) else None
  | Self => if subtype t domain then narrow (Some declared) (callBound empty root g f) else None
  | One a | All a => node (here a) noChild
  | AssertOne a =>
      match here a ctx t with
      | Some (u,c) => if subcount c single then Some (u,c) else None
      | None => None
      end
  | _ => node noChild noChild
  end.
End Traversal.

(* No entry is published until its own declaration and all smaller
   obligations have been checked. Only smaller entries can affect the verdict
   (checkRank_local). *)
Definition checkRank d q ctx body r f :=
  if onPath true r (repeat Untracked (length ctx)) (Exact 0) false body && valid q then
    match inspect d q r f (repeat Untracked (length ctx)) (Exact 0) false body ctx d with
    | Some a => if fits a q then Some (snd a) else None
    | None => None
    end
  else None.

Definition extend (f : curve) r b : curve := fun i => if i =? r then b else f i.
Fixpoint build d q ctx body n : option curve :=
  match n with
  | 0 => Some (fun _ => many)
  | S r =>
      match build d q ctx body r with
      | Some f =>
          match checkRank d q ctx body r f with
          | Some b => Some (extend f r b)
          | None => None
          end
      | None => None
      end
  end.
Definition countAt d q ctx body r :=
  match build d q ctx body r with
  | Some f => checkRank d q ctx body r f
  | None => None
  end.
Definition AllRanks d q ctx body := forall r, exists b, countAt d q ctx body r = Some b.

(* The assumptions of an internal node include an actual input and
   environment. No consistency claim is needed on impossible paths. *)
Lemma arm_good q z s u c :
  arm q z = Some (u,c) ->
  (forall v a, z = Some (v,a) -> good v a s) -> good u c s.
Proof.
  destruct z as [[v a]|]; try discriminate. unfold arm.
  destruct (fits (v,a) q) eqn:F; try discriminate.
  intros E G. inversion E; subst. apply andb_true_iff in F.
  eapply widen_shape; [exact (proj1 F)|auto].
Qed.

Lemma choose_good root g q z p n s u c :
  holds root g n -> choose (live root g) q z p = Some (u,c) ->
  (forall v a, (match n with 0 => z | S _ => p end) = Some (v,a) -> good v a s) ->
  good u c s.
Proof.
  intros R E G. destruct (live root g) eqn:L.
  - assert (n = 0).
    { destruct n; auto. exfalso. exact (live_succ _ _ _ R L). }
    subst n. eapply arm_good; eauto.
  - destruct n.
    + exfalso. exact (live_zero _ _ R L).
    + eapply arm_good; eauto.
  - simpl in E. destruct (arm q z) as [[v a]|] eqn:Z; try discriminate.
    destruct (arm q p) as [[w b]|] eqn:P; inversion E; subst.
    assert (A : forall x y i, arm q x = Some (y,i) -> y = fst q).
    { intros [[t k]|] y i; unfold arm; try discriminate.
      destruct (fits (t,k) q); congruence. }
    rewrite (A _ _ _ Z) in Z. rewrite (A _ _ _ P) in P.
    destruct n.
    + destruct (arm_good _ _ _ _ _ Z G). split; [assumption|apply hull_ok; auto].
    + destruct (arm_good _ _ _ _ _ P G). split; [assumption|apply hull_ok; auto].
Qed.

Lemma assertion_keeps t a s : subcount a single = true ->
  good t a s -> good t a (check s).
Proof.
  intros S G. assert (H : good t single (check s)).
  { apply check_good. eapply widen; [|exact G].
    unfold fits; simpl. rewrite S. destruct t; reflexivity. }
  destruct s as [| | |v [| | |]]; simpl in *; try solve [destruct H as [[] _]]; auto using cut_good.
Qed.

Section LocalSoundness.
Variable domain : shape.
Variable declared : spec.
Variable root : nat.
Variable f raw : curve.
Variable call : value -> trace.
(* The size theorem gives output gaps even before shape checking.
   Only the typed recursive hypothesis supplies the refined table. *)
Hypothesis counts : forall v, rank v < root ->
  finished (call v) /\ counted (raw (rank v)) (call v).
Hypothesis calls : forall v, rank v < root -> has domain v ->
  meets declared (call v) /\ counted (f (rank v)) (call v).

Lemma inspect_sound e : forall gs g empty ctx env t u c x,
  onPath true root gs g empty e = true -> emptyFact empty x ->
  Forall2 (tracks root) gs env -> tracks root g x ->
  Forall2 has ctx env -> has t x ->
  inspect domain declared root f gs g empty e ctx t = Some (u,c) ->
  good u c (evalIn call env e x).
Proof.
  induction e; intros gs g empty ctx env t0 u c x D J V R W H I;
    pose proof (local_tracks _ _ _ _ R J) as L;
    cbn [inspect] in I;
    try (match goal with
         | |- good _ _ (evalIn _ _ ?term _) =>
           exact (infer_sound domain declared (fun _ => Cut) (fun _ _ => cut_good _ _)
             term ctx env t0 u c x W I H)
         end);
    simpl in D, I; cbn [evalIn]; try apply andb_true_iff in D as [D1 D2].
  - destruct (subtype t0 Tuple) eqn:T; inversion I; subst.
    pose proof (sub_has _ _ _ T H). destruct x; try contradiction.
    split; [apply items_good|exact (proj2 (proj2 (items_model root f _ _ L)))].
  - destruct (inspect domain declared root f gs g empty e1 ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inspect domain declared root f gs g empty e2 ctx t0) as [[w b]|] eqn:B; inversion I; subst.
    apply plus_good.
    + apply (widen_shape v); [destruct v,w; reflexivity|eapply IHe1; eauto].
    + apply (widen_shape w); [destruct v,w; reflexivity|eapply IHe2; eauto].
  - destruct (inspect domain declared root f gs g empty e1 ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inspect domain declared root f gs (output (analyze gs g e1)) false e2 ctx v) as [[w b]|] eqn:B;
      inversion I; subst.
    eapply times_good_on.
    + exact (IHe1 _ _ _ _ _ _ _ _ _ D1 J V R W H A).
    + exact (proj1 (proj2 (path_analysis true _ _ _ counts _ _ _ _ _ _ D1 J V R))).
    + intros y Y Z. eapply IHe2; eauto using fresh.
  - destruct (inspect domain declared root f gs g empty e ctx t0) as [[v a]|] eqn:A; inversion I; subst.
    apply first_good. eapply IHe; eauto.
  - destruct (inspect domain declared root f gs g empty e ctx t0) as [[[| |] a]|] eqn:A; inversion I; subst.
    apply collect_good. exact (proj1 (IHe _ _ _ _ _ _ _ _ _ D J V R W H A)).
  - destruct (inspect domain declared root f gs g empty e ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (subcount a single) eqn:S; inversion I; subst.
    apply assertion_keeps; [exact S|eapply IHe; eauto].
  - destruct (subtype t0 Number) eqn:T; try discriminate.
    pose proof (sub_has _ _ _ T H) as N.
    eapply choose_good; [exact L|exact I|]. destruct x as [[|n]|]; try contradiction.
    + intros. eapply IHe1; [eapply path_zero; [exact L|exact D2]|now intro|eauto..].
    + intros v a A. eapply IHe2 with (t:=Number);
        [eapply path_succ; [exact L|exact D2]|apply fresh|exact V| |exact W|exact Logic.I|exact A].
      apply down_ok. exact R.
  - destruct (subtype t0 domain) eqn:T; try discriminate.
    destruct (calls x (strict_lt _ _ _ D R) (sub_has _ _ _ T H)) as [G C].
    assert (B : counted (atGap g f root) (call x)) by (eapply atGap_ok; eauto).
    eapply (narrow_sound (Some declared) (callBound empty root g f)); [exact I| |].
    { unfold callBound. destruct (empty && (0 <? root)) eqn:P; [|exact B].
      apply andb_true_iff in P as [Z _]. apply meet_count; [exact B|now rewrite <- (J Z)]. }
    intros a E. injection E as E. rewrite E in G. exact G.
  - destruct (inspect domain declared root f gs g empty e1 ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inspect domain declared root f (output (analyze gs g e1) :: gs) g empty e2 (v :: ctx) t0)
      as [[w b]|] eqn:B; inversion I; subst.
    eapply times_good_on.
    + exact (IHe1 _ _ _ _ _ _ _ _ _ D1 J V R W H A).
    + exact (proj1 (proj2 (path_analysis true _ _ _ counts _ _ _ _ _ _ D1 J V R))).
    + intros y Y Z. eapply IHe2; [exact D2|exact J|constructor; eauto|exact R|constructor; eauto|exact H|exact B].
  - destruct (subtype t0 Tuple) eqn:T; try discriminate.
    pose proof (sub_has _ _ _ T H) as N.
    eapply choose_good; [exact L|exact I|]. destruct x as [|[|h xs]]; try contradiction.
    + intros. eapply IHe1; [eapply path_zero; [exact L|exact D2]|now intro|eauto..].
    + intros v a A. eapply IHe2 with (t:=Tuple);
        [eapply path_succ; [exact L|exact D2]|apply fresh| | | |exact Logic.I|exact A].
      * constructor; [exact Logic.I|exact V].
      * apply down_ok. exact R.
      * constructor; [exact Logic.I|exact W].
Qed.

Corollary reachable_consistent e gs g empty ctx env t u c x :
  onPath true root gs g empty e = true -> emptyFact empty x ->
  Forall2 (tracks root) gs env -> tracks root g x ->
  Forall2 has ctx env -> has t x ->
  inspect domain declared root f gs g empty e ctx t = Some (u,c) ->
  capped (hi c) (lo c).
Proof.
  intros D J V R W H I.
  destruct (inspect_sound _ _ _ _ _ _ _ _ _ _ D J V R W H I) as [S0 [L U]].
  specialize (L (safe_finished _ _ S0 (proj1 (path_analysis true _ _ _ counts _ _ _ _ _ _ D J V R)))).
  destruct (hi c); simpl in *; auto; lia.
Qed.
End LocalSoundness.

Section Soundness.
Variable d : shape.
Variable q : spec.
Variable ctx : list shape.
Variable fixed : list value.
Variable body : expr.
Hypothesis V : Forall2 has ctx fixed.

(* Even outside the declared domain, descent ensures a terminal trace
   (possibly Wrong). Only in-domain calls promise safety and counts. *)
Definition promise b x k :=
  finished (runIn fixed k body x) /\
  (has d x -> meets q (runIn fixed k body x) /\ counted b (runIn fixed k body x)).
Definition validTable r (f : curve) :=
  forall x k, rank x < r -> rank x < k -> promise (f (rank x)) x k.

Lemma rank_sound r f b :
  validTable r f -> checkRank d q ctx body r f = Some b ->
  forall x k, rank x = r -> rank x < k -> promise b x k.
Proof.
  intros T. unfold checkRank.
  destruct (onPath true r (repeat Untracked (length ctx)) (Exact 0) false body && valid q) eqn:D;
    try discriminate.
  apply andb_true_iff in D as [D _].
  destruct (inspect d q r f (repeat Untracked (length ctx)) (Exact 0) false body ctx d)
    as [[u a]|] eqn:A; try discriminate.
  destruct (fits (u,a) q) eqn:F; try discriminate.
  intros E x [|k] R K; [lia|]. inversion E; subst b r. simpl.
  assert (C : forall v, rank v < rank x -> finished (runIn fixed k body v) /\
      counted ((fun _ : nat => many) (rank v)) (runIn fixed k body v)).
  { intros v L. split; [exact (proj1 (T v k L ltac:(lia)))|].
    unfold counted; simpl. auto with arith. }
  assert (Y : forall v, rank v < rank x -> has d v ->
    meets q (runIn fixed k body v) /\ counted (f (rank v)) (runIn fixed k body v)).
  { intros v L. exact (proj2 (T v k L ltac:(lia))). }
  assert (G : Forall2 (tracks (rank x)) (repeat Untracked (length ctx)) fixed).
  { clear -V. revert V. generalize ctx fixed. intros c y H. induction H; simpl; constructor; [exact I|assumption]. }
  split; [exact (proj1 (path_analysis true _ _ _ C body _ _ _ _ _ D (fresh _) G (Nat.add_0_r _)))|].
  intro X. pose proof (inspect_sound _ _ _ _ _ _ C Y body _ _ _ _ _ _ _ _ _ D (fresh _) G (Nat.add_0_r _) V X A) as U.
  split.
  - unfold meets. eapply widen; [destruct q; exact F|exact U].
  - exact (proj2 U).
Qed.

Lemma build_sound r : forall f, build d q ctx body r = Some f -> validTable r f.
Proof.
  induction r as [|r IH]; intros f E x k L K; [lia|].
  cbn [build] in E. destruct (build d q ctx body r) as [h|] eqn:B; try discriminate.
  destruct (checkRank d q ctx body r h) as [b|] eqn:C; inversion E; subst.
  unfold extend. destruct (rank x =? r) eqn:R.
  - apply Nat.eqb_eq in R. eapply rank_sound; eauto.
  - apply Nat.eqb_neq in R. apply (IH h eq_refl); auto; lia.
Qed.

Theorem countAt_sound r b : countAt d q ctx body r = Some b ->
  forall x k, has d x -> rank x = r ->
    meets q (runIn fixed k body x) /\ counted b (runIn fixed k body x) /\
    (r < k -> complete (runIn fixed k body x)).
Proof.
  unfold countAt. destruct (build d q ctx body r) as [f|] eqn:B; try discriminate.
  intros E x k X R. subst r.
  pose proof (rank_sound _ _ _ (build_sound _ _ B) E x (S (rank x)) eq_refl
    (Nat.lt_succ_diag_r _)) as [F A].
  destruct (A X) as [M U]. pose proof (safe_finished _ _ (proj1 M) F) as C.
  destruct (le_dec (S (rank x)) k) as [L|L].
  - rewrite <- (complete_final _ _ C (more_fuel_leIn fixed body _ k x L)). auto.
  - pose proof (more_fuel_leIn fixed body k (S (rank x)) x ltac:(lia)) as P.
    split; [eapply good_prefix; eauto|]. split; [eapply counted_prefix; eauto|lia].
Qed.
End Soundness.

Corollary countAt_consistent d q ctx body r b :
  countAt d q ctx body r = Some b -> capped (hi b) (lo b).
Proof.
  intros E. destruct (inhabit_fixed ctx) as [env V].
  destruct (inhabit_rank d r) as [x [X R]].
  destruct (countAt_sound _ _ _ _ _ V _ _ E x (S r) X R) as [_ [[L U] C]].
  specialize (L (C (Nat.lt_succ_diag_r _))). destruct (hi b); simpl in *; auto; lia.
Qed.

Corollary allRanks_sound d q ctx fixed body :
  Forall2 has ctx fixed -> AllRanks d q ctx body ->
  forall x k, has d x ->
  meets q (runIn fixed k body x) /\ (rank x < k -> complete (runIn fixed k body x)).
Proof.
  intros V A x k X. destruct (A (rank x)) as [b E].
  destruct (countAt_sound _ _ _ _ _ V _ _ E x k X eq_refl) as [M [_ C]]. auto.
Qed.

(* Assertion erasure leaves the inferred result unchanged. A dead arm
   need not typecheck in either version. *)
Definition keeps (a b : option spec) := forall x, a = Some x -> b = Some x.

Lemma choose_keeps w q z z' p p' :
  keeps z z' -> keeps p p' -> keeps (choose w q z p) (choose w q z' p').
Proof.
  intros Z P x E. destruct w; simpl in *.
  - destruct z; try discriminate. now rewrite (Z _ eq_refl).
  - destruct p; try discriminate. now rewrite (P _ eq_refl).
  - destruct z; try discriminate. rewrite (Z _ eq_refl).
    destruct (arm q (Some s)) as [[v a]|]; try discriminate.
    destruct p; try discriminate. now rewrite (P _ eq_refl).
Qed.

Theorem inspect_erase d q r f e : forall gs g empty ctx t,
  keeps (inspect d q r f gs g empty e ctx t) (inspect d q r f gs g empty (erase e) ctx t).
Proof.
  induction e; intros gs g empty ctx t0 x E; cbn [erase inspect inferNode] in *; try exact E.
  - destruct (inspect d q r f gs g empty e1 ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inspect d q r f gs g empty e2 ctx t0) as [[w b]|] eqn:B; try discriminate.
    now rewrite (IHe1 _ _ _ _ _ _ A), (IHe2 _ _ _ _ _ _ B).
  - destruct (inspect d q r f gs g empty e1 ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inspect d q r f gs (output (analyze gs g e1)) false e2 ctx v) as [[w b]|] eqn:B;
      try discriminate.
    now rewrite (IHe1 _ _ _ _ _ _ A), (proj2 (erase_sizes e1 gs g)), (IHe2 _ _ _ _ _ _ B).
  - destruct (inspect d q r f gs g empty e ctx t0) as [[v a]|] eqn:A; try discriminate.
    now rewrite (IHe _ _ _ _ _ _ A).
  - destruct (inspect d q r f gs g empty e ctx t0) as [[v a]|] eqn:A; try discriminate.
    now rewrite (IHe _ _ _ _ _ _ A).
  - destruct (inspect d q r f gs g empty e ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (subcount a single); try discriminate. now rewrite (IHe _ _ _ _ _ _ A).
  - destruct (subtype t0 Number); try discriminate. eapply choose_keeps; eauto.
  - destruct (inspect d q r f gs g empty e1 ctx t0) as [[v a]|] eqn:A; try discriminate.
    destruct (inspect d q r f (output (analyze gs g e1)::gs) g empty e2 (v::ctx) t0)
      as [[w b]|] eqn:B; try discriminate.
    now rewrite (IHe1 _ _ _ _ _ _ A), (proj2 (erase_sizes e1 gs g)), (IHe2 _ _ _ _ _ _ B).
  - destruct (subtype t0 Tuple); try discriminate. eapply choose_keeps; eauto.
Qed.

Lemma path_erase a r e : forall gs g empty, onPath a r gs g empty (erase e) = onPath a r gs g empty e.
Proof.
  induction e; intros gs g empty; simpl; auto;
    rewrite (IHe1 gs g _), ?(proj2 (erase_sizes e1 gs g)), (IHe2 _ _ _); reflexivity.
Qed.

Lemma checkRank_erase d q ctx body r f b :
  checkRank d q ctx body r f = Some b -> checkRank d q ctx (erase body) r f = Some b.
Proof.
  unfold checkRank. rewrite path_erase.
  destruct (onPath true r (repeat Untracked (length ctx)) (Exact 0) false body && valid q); try discriminate.
  destruct (inspect d q r f (repeat Untracked (length ctx)) (Exact 0) false body ctx d)
    as [a|] eqn:A; try discriminate.
  now rewrite (inspect_erase _ _ _ _ _ _ _ _ _ _ _ A).
Qed.

Lemma build_erase d q ctx body r : forall f,
  build d q ctx body r = Some f -> build d q ctx (erase body) r = Some f.
Proof.
  induction r as [|r IH]; intros f E; cbn [build] in *; auto.
  destruct (build d q ctx body r) as [h|] eqn:H; try discriminate.
  destruct (checkRank d q ctx body r h) eqn:B; try discriminate.
  now rewrite (IH _ eq_refl), (checkRank_erase _ _ _ _ _ _ _ B).
Qed.

Theorem countAt_erase d q ctx body r b :
  countAt d q ctx body r = Some b -> countAt d q ctx (erase body) r = Some b.
Proof.
  unfold countAt. destruct (build d q ctx body r) as [f|] eqn:H; try discriminate.
  rewrite (build_erase _ _ _ _ _ _ H). apply checkRank_erase.
Qed.

Corollary allRanks_erase d q ctx body :
  AllRanks d q ctx body -> AllRanks d q ctx (erase body).
Proof. intros A r. destruct (A r) as [b E]. exists b. now apply countAt_erase. Qed.

Corollary countAt_observation d q ctx fixed body r b :
  Forall2 has ctx fixed -> countAt d q ctx body r = Some b ->
  forall x k, has d x -> rank x = r ->
  extendsTrace (runIn fixed k body x) (runIn fixed k (erase body) x) /\
  (r < k -> runIn fixed k body x = runIn fixed k (erase body) x).
Proof.
  intros V E x k X R.
  destruct (countAt_sound _ _ _ _ _ V _ _ E x k X R) as [[S0 _] [_ C]].
  pose proof (safe_erasure _ _ _ _ _ S0) as A. split; [exact A|].
  intro K. exact (complete_final _ _ (C K) A).
Qed.

Print Assumptions countAt_sound.
Print Assumptions reachable_consistent.
Print Assumptions countAt_consistent.
Print Assumptions allRanks_sound.
Print Assumptions countAt_erase.
Print Assumptions allRanks_erase.
Print Assumptions countAt_observation.

(* Every successful query certifies the whole initial segment. *)
Lemma build_lookup d q ctx body r : forall f,
  build d q ctx body r = Some f ->
  forall i, i < r -> countAt d q ctx body i = Some (f i).
Proof.
  induction r as [|r IH]; intros f E i L; [lia|].
  cbn [build] in E. destruct (build d q ctx body r) as [h|] eqn:H; try discriminate.
  destruct (checkRank d q ctx body r h) eqn:C; inversion E; subst.
  unfold extend. destruct (i =? r) eqn:R.
  - apply Nat.eqb_eq in R. subst. unfold countAt. now rewrite H.
  - apply Nat.eqb_neq in R. apply (IH h eq_refl); lia.
Qed.

Theorem countAt_through d q ctx body r b : countAt d q ctx body r = Some b ->
  forall i, i <= r -> exists a, countAt d q ctx body i = Some a.
Proof.
  intros E i L. destruct (Nat.eq_dec i r); [subst; eauto|].
  unfold countAt in E. destruct (build d q ctx body r) eqn:F; try discriminate.
  eexists. eapply build_lookup; eauto; lia.
Qed.

(* To certify a formula it suffices to check a single rank assuming
   the formula below it. There is no dependence on how build stores
   its entries and no assumption at the rank being proved. *)
Theorem certify_curve d q ctx body (expected : curve) :
  (forall r f, (forall i, i < r -> f i = expected i) ->
     checkRank d q ctx body r f = Some (expected r)) ->
  forall r, countAt d q ctx body r = Some (expected r).
Proof.
  intro Step.
  assert (T : forall r, exists f, build d q ctx body r = Some f /\
                      forall i, i < r -> f i = expected i).
  { induction r as [|r [f [F H]]].
    - eexists. split; [reflexivity|intros; lia].
    - cbn [build]. rewrite F, (Step r f H). eexists. split; [reflexivity|].
      intros i L. unfold extend. destruct (i =? r) eqn:R.
      + now apply Nat.eqb_eq in R; subst.
      + apply Nat.eqb_neq in R. apply H. lia. }
  intro r. destruct (T r) as [f [F H]]. unfold countAt. rewrite F. auto.
Qed.

Print Assumptions countAt_through.
Print Assumptions certify_curve.

(* Locality is about logical dependence. In particular the proof
   makes no assumption about reads in a discarded case arm. *)
Lemma inspect_local d q r f h (F : forall i, i < r -> f i = h i) e :
  forall gs g empty, onPath true r gs g empty e = true -> forall ctx t,
  inspect d q r f gs g empty e ctx t = inspect d q r h gs g empty e ctx t.
Proof.
  induction e; intros gs g empty D ctx t0; cbn [inspect inferNode]; try reflexivity.
  all: cbn [onPath] in D; try solve [now rewrite (IHe _ _ _ D)].
  all: try apply andb_true_iff in D as [A B].
  - now rewrite (IHe1 _ _ _ A), (IHe2 _ _ _ B).
  - rewrite (IHe1 _ _ _ A).
    destruct (inspect d q r h gs g empty e1 ctx t0) as [[v a]|]; [|reflexivity].
    now rewrite (IHe2 _ _ _ B).
  - destruct (live r (localGap empty r g)); cbn [choose bothLive] in *.
    + now rewrite (IHe1 _ _ _ B).
    + now rewrite (IHe2 _ _ _ B).
    + apply andb_true_iff in B as [Z P]. now rewrite (IHe1 _ _ _ Z), (IHe2 _ _ _ P).
  - unfold callBound.
    assert (G : atGap g f r = atGap g h r) by (apply (step_local Self gs g D f h r F)).
    rewrite G. destruct (empty && (0 <? r)) eqn:C; [|reflexivity].
    apply andb_true_iff in C as [_ L]. apply Nat.ltb_lt in L. now rewrite (F 0 L).
  - rewrite (IHe1 _ _ _ A).
    destruct (inspect d q r h gs g empty e1 ctx t0) as [[v a]|]; [|reflexivity].
    now rewrite (IHe2 _ _ _ B).
  - destruct (live r (localGap empty r g)); cbn [choose bothLive] in *.
    + now rewrite (IHe1 _ _ _ B).
    + now rewrite (IHe2 _ _ _ B).
    + apply andb_true_iff in B as [Z P]. now rewrite (IHe1 _ _ _ Z), (IHe2 _ _ _ P).
Qed.

Theorem checkRank_local d q ctx body r f h :
  (forall i, i < r -> f i = h i) ->
  checkRank d q ctx body r f = checkRank d q ctx body r h.
Proof.
  intro F. unfold checkRank.
  destruct (onPath true r (repeat Untracked (length ctx)) (Exact 0) false body) eqn:D;
    [|reflexivity].
  now rewrite (inspect_local _ _ _ _ _ F _ _ _ _ D).
Qed.

Corollary curve_induction d q ctx body (expected : curve) :
  (forall r, checkRank d q ctx body r expected = Some (expected r)) ->
  forall r, countAt d q ctx body r = Some (expected r).
Proof.
  intro H. apply certify_curve. intros r f F.
  rewrite (checkRank_local _ _ _ _ _ _ _ F). apply H.
Qed.
Print Assumptions checkRank_local.
Print Assumptions curve_induction.
