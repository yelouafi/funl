(* Two runs of the interpreter on related values give related answers.

   This is used three times: symbols against values, a small budget against
   a larger one, and calls by promise against real calls. *)
Require Export Core.

Section Related.
Context {X Y:Type}.
Variable V : X -> Y -> Prop.
Variable D : bool -> bool -> Prop.       (* how the [deep] marks relate *)
Variable Q : halt -> Prop.               (* halts of the first run that say nothing *)
Definition maybe a b := match a,b with Some x,Some y => V x y | None,None => True | _,_ => False end.
Definition frames (s:frame X) (t:frame Y) := forall i, maybe (s i) (t i).
Definition states (s:state X) (t:state Y) :=
  frames (slots s) (slots t) /\ parked s = parked t /\ floor s = floor t /\
  D (deep s) (deep t) /\ tick s = tick t.
Definition outs {A B} (R:A->B->Prop) (m:out A) (m':out B) :=
  match m with Good a => exists b, m' = Good b /\ R a b | Halt h => Q h \/ m' = Halt h end.

Lemma outs_bind {A B A' B'} (R:A->A'->Prop) (S:B->B'->Prop) m m' f f' :
  outs R m m' -> (forall a a', R a a' -> outs S (f a) (f' a')) -> outs S (bind m f) (bind m' f').
Proof.
  destruct m as [a|h]; simpl.
  - intros (b&->&H) F. simpl. auto.
  - intros [H| ->] _; simpl; auto.
Qed.
Lemma outs_each {A B A' B'} (R:A->A'->Prop) (S:B->B'->Prop) f f' xs ys :
  Forall2 R xs ys -> (forall a a', R a a' -> outs (Forall2 S) (f a) (f' a')) ->
  outs (Forall2 S) (each f xs) (each f' ys).
Proof.
  intros H F; induction H; simpl.
  - eexists; split; [reflexivity|constructor].
  - eapply outs_bind; [auto|]. intros. eapply outs_bind; [exact IHForall2|].
    intros. simpl. eexists; split; [reflexivity|]. now apply Forall2_app.
Qed.
Lemma outs_stop {A B} (R:A->B->Prop) r : outs R (stop r) (stop r).
Proof. simpl; auto. Qed.
Lemma outs_good {A B} (R:A->B->Prop) a b : R a b -> outs R (Good a) (Good b).
Proof. simpl; eauto. Qed.

Variable enact1 : equation -> frame X -> out (list (frame X)).
Variable enact2 : equation -> frame Y -> out (list (frame Y)).
Variable call1 : bool -> nat -> target -> list (option X) -> out (list (list (option X))).
Variable call2 : bool -> nat -> target -> list (option Y) -> out (list (list (option Y))).
Variable tuple1 : list X -> X. Variable tuple2 : list Y -> Y.
Variable set1 : frame X -> nat -> X -> out (list (frame X)).
Variable set2 : frame Y -> nat -> Y -> out (list (frame Y)).
Hypothesis enact_related : forall e s t, frames s t -> outs (Forall2 frames) (enact1 e s) (enact2 e t).
Hypothesis call_related : forall d d' t who xs ys, D d d' -> Forall2 maybe xs ys ->
  outs (Forall2 (Forall2 maybe)) (call1 d t who xs) (call2 d' t who ys).
Hypothesis tuple_related : forall xs ys, Forall2 V xs ys -> V (tuple1 xs) (tuple2 ys).
Hypothesis set_related : forall s t i x y, frames s t -> V x y ->
  outs (Forall2 frames) (set1 s i x) (set2 t i y).
Hypothesis D_true : D true true.

Lemma known_related s t i : frames s t -> known s i = known t i.
Proof. intros H; specialize (H i); unfold known. destruct (s i),(t i); simpl in H; tauto. Qed.
Lemma free_related s t fl i : frames s t -> free s fl i = free t fl i.
Proof. intros H; unfold free. now rewrite (known_related _ _ i H). Qed.
Lemma forallb_same {A} (f g:A->bool) xs : (forall x, f x = g x) -> forallb f xs = forallb g xs.
Proof. intros H; induction xs; simpl; congruence. Qed.
Lemma ready_related s t fl e : frames s t -> ready s fl e = ready t fl e.
Proof.
  intros H. pose proof (fun i => known_related _ _ i H) as K.
  pose proof (fun i => free_related _ _ fl i H) as F.
  destruct e; simpl; rewrite ?K,?F; try reflexivity.
  now rewrite (forallb_same _ _ items F),(forallb_same _ _ items K).
Qed.
Lemma pick_related s t fl es : frames s t -> pick s fl es = pick t fl es.
Proof. intros H; induction es; simpl; auto. rewrite (ready_related _ _ fl a H),IHes. reflexivity. Qed.
Lemma write_related s t i x y : frames s t -> V x y -> frames (write s i x) (write t i y).
Proof. intros H V' j; rewrite !write_at. destruct (i =? j); [exact V'|apply H]. Qed.
Lemma load_related s t ids : frames s t -> Forall2 maybe (load s ids) (load t ids).
Proof. intros H; induction ids; constructor; [apply H|exact IHids]. Qed.

Lemma settle_related fuel : forall s t, states s t -> outs (Forall2 states) (settle enact1 fuel s) (settle enact2 fuel t).
Proof.
  induction fuel; intros s t H; simpl.
  - apply outs_good; auto.
  - destruct H as (F&P&L&DD&T). rewrite <-P,<-L,(pick_related _ _ _ _ F).
    destruct (pick (slots t) (floor s) (parked s)) as [[e rest]|] eqn:E.
    + eapply outs_bind; [now apply enact_related|]. intros us vs U.
      eapply outs_each; [exact U|]. intros u v UV. apply IHfuel. repeat split; simpl; auto.
    + apply outs_good; repeat constructor; auto.
Qed.
Lemma wake_related s t : states s t -> outs (Forall2 states) (wake enact1 s) (wake enact2 t).
Proof. intros H; unfold wake. replace (parked t) with (parked s) by apply H. now apply settle_related. Qed.
Lemma save_related s t ids : forall r r', frames s t -> Forall2 maybe r r' -> frames (save s ids r) (save t ids r').
Proof.
  revert s t. induction ids; intros s t r r' H R; [exact H|].
  destruct R as [|x y r r' XY R]; simpl; [exact H|].
  destruct x,y; simpl in XY; try tauto; [|now apply IHids].
  apply IHids; auto. rewrite (known_related _ _ a H). destruct (known t a); auto. now apply write_related.
Qed.
Lemma callable_related s t fl ids : frames s t -> callable s fl ids = callable t fl ids.
Proof.
  intros H; unfold callable. rewrite (forallb_same _ _ ids (fun i => free_related _ _ fl i H)).
  f_equal. f_equal. apply filter_ext. intros i. now rewrite (known_related _ _ i H).
Qed.
Lemma ask_related who args s t : states s t ->
  outs (Forall2 states) (ask enact1 call1 who args s) (ask enact2 call2 who args t).
Proof.
  intros (F&P&L&DD&T); unfold ask. rewrite <-P,<-L,<-T,(callable_related _ _ _ _ F).
  destruct (callable (slots t) (floor s) args); [|apply outs_stop].
  eapply outs_bind; [apply call_related; [exact DD|now apply load_related]|].
  intros. eapply outs_each; [exact H|]. intros. apply wake_related.
  repeat split; simpl; auto. now apply save_related.
Qed.
Lemma inner_related m s t : states s t -> states (inner m s) (inner m t).
Proof. intros (F&P&L&DD&T); repeat split; simpl; auto. Qed.
Lemma with_slots_related s t f g : states s t -> frames f g -> states (with_slots s f) (with_slots t g).
Proof. intros (F&P&L&DD&T) H; repeat split; simpl; auto. Qed.
Lemma collect_related s t whole xs ys : states s t -> Forall2 V xs ys ->
  outs (Forall2 states) (collect enact1 tuple1 set1 s whole xs) (collect enact2 tuple2 set2 t whole ys).
Proof.
  intros H XY; unfold collect. replace (floor t) with (floor s) by apply H.
  rewrite (free_related _ _ _ _ (proj1 H)). destruct (free (slots t) (floor s) whole); [|apply outs_stop].
  eapply outs_bind; [apply set_related; [apply H|auto]|].
  intros. eapply outs_each; [exact H0|]. intros. apply wake_related. now apply with_slots_related.
Qed.
Lemma settled_related s t : states s t -> settled s = settled t.
Proof. intros H; unfold settled. now replace (parked t) with (parked s) by apply H. Qed.
Lemma values_related item ss ts : Forall2 states ss ts -> outs (Forall2 V) (values item ss) (values item ts).
Proof.
  intros H; induction H; simpl; [apply outs_good; constructor|].
  rewrite (settled_related _ _ H). destruct (settled y); [|apply outs_stop].
  pose proof (proj1 H item) as M. destruct (slots x item),(slots y item); simpl in M; try tauto; [|apply outs_stop].
  eapply outs_bind; [exact IHForall2|]. intros. apply outs_good; auto.
Qed.
Lemma rev_related xs ys : Forall2 V xs ys -> Forall2 V (rev xs) (rev ys).
Proof. intros H; induction H; simpl; auto. apply Forall2_app; auto. Qed.
Lemma rounds_related b b' m item whole cs cs' :
  (forall s t, states s t -> outs (Forall2 states) (b s) (b' t)) -> Forall2 states cs cs' ->
  forall done done' s t, Forall2 V done done' -> states s t ->
  outs (Forall2 states) (rounds enact1 tuple1 set1 b m item whole cs done s)
                        (rounds enact2 tuple2 set2 b' m item whole cs' done' t).
Proof.
  intros B H; induction H; intros done done' s t DD H'; simpl.
  - apply collect_related; auto. now apply rev_related.
  - eapply outs_bind.
    + apply B, with_slots_related; auto. intros i; rewrite !over_at. destruct (i <? m); [apply H'|apply H].
    + intros. eapply outs_each; [exact H1|]. intros u v UV.
      rewrite (settled_related _ _ UV). destruct (settled v); [|apply outs_stop].
      pose proof (proj1 UV item) as M. destruct (slots u item),(slots v item); simpl in M; try tauto; [|apply outs_stop].
      apply IHForall2; auto. destruct UV as (F&P&L&DD'&T); repeat split; simpl; auto.
      intros i; rewrite !over_at. destruct (i <? m); [apply F|apply H'].
Qed.
Lemma forallb_settled ss ts : Forall2 states ss ts -> forallb settled ss = forallb settled ts.
Proof. intros H; induction H; simpl; auto. now rewrite (settled_related _ _ H),IHForall2. Qed.

Theorem interp_related g : forall s t, states s t ->
  outs (Forall2 states) (interp enact1 call1 tuple1 set1 g s) (interp enact2 call2 tuple2 set2 g t).
Proof.
  induction g; intros s t H; simpl.
  - apply outs_good; auto.
  - apply outs_good; auto.
  - apply wake_related. destruct H as (F&P&L&DD&T); repeat split; simpl; auto. now rewrite P.
  - eapply outs_bind; [now apply IHg1|]. intros. eapply outs_bind; [now apply IHg2|].
    intros. apply outs_good. now apply Forall2_app.
  - eapply outs_bind; [now apply IHg1|]. intros. eapply outs_each; eauto.
  - now apply ask_related.
  - eapply outs_bind; [now apply IHg1,inner_related|]. intros us vs U.
    destruct U as [|u v us vs UV U]; [now apply IHg3|].
    rewrite (settled_related _ _ UV). destruct (settled v); [|apply outs_stop].
    apply IHg2, with_slots_related; auto. apply UV.
  - eapply outs_bind; [now apply IHg,inner_related|]. intros us vs U.
    destruct U as [|u v us vs UV U]; [destruct may_fail; [apply outs_good; auto|apply outs_stop]|].
    destruct U; [|apply outs_stop].
    rewrite (settled_related _ _ UV). destruct (settled v); [|apply outs_stop].
    apply outs_good. constructor; auto. apply with_slots_related; auto. apply UV.
  - eapply outs_bind; [now apply IHg,inner_related|]. intros us vs U.
    eapply outs_bind; [now apply values_related|]. intros. now apply collect_related.
  - rewrite (settled_related _ _ H). destruct (settled t); [|apply outs_stop].
    eapply outs_bind; [now apply IHg1,inner_related|]. intros us vs U.
    rewrite (forallb_settled _ _ U). destruct (forallb settled vs); [|apply outs_stop].
    apply rounds_related; auto.
Qed.

Lemma leave_related n s t : states s t -> outs (Forall2 maybe) (leave n s) (leave n t).
Proof.
  intros H; unfold leave. rewrite (settled_related _ _ H).
  rewrite (forallb_same _ (known (slots t)) (seq 0 n) (fun i => known_related _ _ i (proj1 H))).
  destruct (settled t && _); [|apply outs_stop]. apply outs_good, load_related, H.
Qed.
Theorem invoke_related g d d' xs ys : D d d' -> Forall2 maybe xs ys ->
  outs (Forall2 (Forall2 maybe)) (invoke enact1 call1 tuple1 set1 g d xs) (invoke enact2 call2 tuple2 set2 g d' ys).
Proof.
  intros DD H; unfold invoke. eapply outs_bind.
  - apply interp_related. repeat split; simpl; auto. intros i; unfold enter,at_slot; cbn [held].
    clear - H. revert i. induction H; intros [|i]; simpl; auto.
  - intros. eapply outs_each; [exact H0|]. intros. eapply outs_bind.
    + rewrite <-(Forall2_length H). now apply leave_related.
    + intros. apply outs_good; auto.
Qed.
End Related.
