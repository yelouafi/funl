(* A larger budget changes nothing once a run has ended, and a run whose
   calls each end within some budget ends within one budget. *)
Require Export RunLemmas Related.

Definition bodies_run := run.
Lemma pointwise_rows (rs ss:list (row val)) : Forall2 (Forall2 (maybe eq)) rs ss -> rs = ss.
Proof.
  intros H; induction H; auto. f_equal; auto. clear - H. induction H; auto. f_equal; auto.
  destruct x,y; simpl in H; congruence || tauto.
Qed.
Lemma rows_pointwise (xs:row val) : Forall2 (maybe eq) xs xs.
Proof. induction xs as [|[x|] xs IH]; constructor; simpl; auto. Qed.
Notation QD := (fun h => h = Refuse TooDeep).
Lemma set_pointwise s t i x y : frames eq s t -> x = y -> outs QD (Forall2 (frames eq)) (set_val s i x) (set_val t i y).
Proof.
  intros H <-. unfold set_val. pose proof (H i) as M. destruct (s i),(t i); simpl in M; try tauto; subst; apply outs_good.
  - destruct (val_eqb _ _); auto.
  - constructor; [|constructor]. now apply write_related.
Qed.
Lemma set_all_pointwise ids : forall s t vs, frames eq s t -> outs QD (Forall2 (frames eq)) (set_all set_val s ids vs) (set_all set_val t ids vs).
Proof.
  induction ids as [|i ids IH]; intros s t vs H; [apply outs_good; auto|]. destruct vs; [apply outs_good; auto|].
  simpl. eapply outs_bind; [now apply set_pointwise|]. intros. eapply outs_each; eauto.
Qed.
Lemma load_pointwise (s t:frame val) ids : frames eq s t -> load s ids = load t ids.
Proof.
  intros H. apply map_ext. intros i. specialize (H i). destruct (s i),(t i); simpl in H; congruence || tauto.
Qed.
Lemma enact_pointwise e s t : frames eq s t -> outs QD (Forall2 (frames eq)) (enact_val e s) (enact_val e t).
Proof.
  intros H. assert (E: forall i, s i = t i) by (intros i; specialize (H i); destruct (s i),(t i); simpl in H; congruence || tauto).
  destruct e; simpl; rewrite ?E, ?(load_pointwise s t _ H);
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x eqn:? end;
    try (apply outs_stop); try (now apply set_pointwise); try (now apply set_all_pointwise); apply outs_good; auto.
Qed.

(* The two marks play no part in a run on values. *)
Lemma invoke_pointwise (c1 c2:target -> proc) g d d' xs :
  (forall who ys, outs QD eq (c1 who ys) (c2 who ys)) ->
  outs QD eq (invoke enact_val (exact c1) Tup set_val g d xs) (invoke enact_val (exact c2) Tup set_val g d' xs).
Proof.
  intros C. pose proof (invoke_related eq (fun _ _ => True) QD enact_val enact_val (exact c1) (exact c2) Tup Tup set_val set_val) as R.
  specialize (R (fun e s t H => enact_pointwise e s t H)).
  assert (A: forall d d' t who ys zs, True -> Forall2 (maybe eq) ys zs ->
     outs QD (Forall2 (Forall2 (maybe eq))) (exact c1 d t who ys) (exact c2 d' t who zs)).
  { intros d1 d2 t1 who ys zs _ H. unfold exact. assert (ys = zs) as ->.
    { assert (E: [ys] = [zs]) by (apply pointwise_rows; auto). congruence. }
    specialize (C who zs). destruct (c1 who zs) as [rs|h]; simpl in *; [|exact C].
    destruct C as (b&->&<-). eexists; split; [reflexivity|]. clear. induction rs; constructor; auto using rows_pointwise. }
  specialize (R A). assert (T: forall xs ys : list val, Forall2 eq xs ys -> Tup xs = Tup ys).
  { intros us vs H. f_equal. clear - H. induction H; congruence. }
  specialize (R T (fun s t i x y H E => set_pointwise s t i x y H E) I g d d' xs xs I (rows_pointwise xs)).
  destruct (invoke _ _ _ _ g d xs) as [a|h]; simpl in *; [|exact R].
  destruct R as (b&->&R). exists b; split; auto. now apply pointwise_rows.
Qed.
Lemma all_answer_more f g n vs : forall xs, (forall ys, outs QD eq (f ys) (g ys)) -> outs QD eq (all_answer f n vs xs) (all_answer g n vs xs).
Proof.
  induction vs as [|v vs IH]; intros xs H; cbn [all_answer]; [apply outs_good; reflexivity|]. eapply outs_bind; [apply H|].
  intros rows rows' <-. destruct rows; [apply outs_good; reflexivity|now apply IH].
Qed.
Lemma reach_more s1 s2 e1 e2 who : (forall ys, outs QD eq (s1 ys) (s2 ys)) -> (forall i ys, outs QD eq (e1 i ys) (e2 i ys)) ->
  forall ys, outs QD eq (reach s1 e1 who ys) (reach s2 e2 who ys).
Proof.
  intros S E; induction who; intros ys; cbn [reach]; auto; unfold listed,headed,everywhere.
  1,2: eapply outs_bind; [apply IHwho|]; intros rows rows' <-; apply outs_good; reflexivity.
  destruct (nth n ys None) as [[z|vs|c]|]; try (apply outs_stop). eapply outs_bind; [now apply all_answer_more|].
  intros b b' <-. apply outs_good. reflexivity.
Qed.
Lemma run_more n : forall m code xs, n <= m -> outs QD eq (run n code xs) (run m code xs).
Proof.
  induction n; intros m code xs L; [left; reflexivity|]. destruct m; [lia|]. simpl. destruct code as [|g rest].
  - right; reflexivity.
  - apply invoke_pointwise. intros who ys. apply reach_more; intros; apply IHn; lia.
Qed.
Lemma run_stable n m code xs rows : n <= m -> run n code xs = Good rows -> run m code xs = Good rows.
Proof. intros L H. pose proof (run_more n m code xs L) as R. rewrite H in R. destruct R as (b&->&<-). reflexivity. Qed.
Lemma run_end n m code xs rows h : run n code xs = Good rows -> run m code xs = Halt h -> h = Refuse TooDeep.
Proof.
  intros A B. destruct (Nat.le_ge_cases n m) as [L|L].
  - rewrite (run_stable _ _ _ _ _ L A) in B. discriminate.
  - pose proof (run_more m n code xs L) as R. rewrite B in R. destruct R as [R|R]; [exact R|congruence].
Qed.

(* One budget for a whole run. *)
Section Limit.
Variable real : target -> proc.
Variable bounded : nat -> target -> proc.
Hypothesis calls_end : forall who xs rows, real who xs = Good rows -> exists n, forall m, n <= m -> bounded m who xs = Good rows.
Definition tends {A B} (F:A -> out B) (G:nat -> A -> out B) :=
  forall a b, F a = Good b -> exists n, forall m, n <= m -> G m a = Good b.
Lemma tends_same {A B} (F:A -> out B) : tends F (fun _ => F).
Proof. intros a b H. exists 0; auto. Qed.
Lemma tends_each {A B} (F:A -> out (list B)) G : tends F G -> tends (each F) (fun m => each (G m)).
Proof.
  intros H xs; induction xs as [|x xs IH]; intros ys E; [exists 0; auto|]. simpl in E.
  apply bind_good in E as (a&A1&E). apply bind_good in E as (b&B1&E). injection E as <-.
  destruct (H _ _ A1) as (n&N). destruct (IH _ B1) as (k&K). exists (Nat.max n k). intros m M. simpl.
  rewrite N,K by lia. reflexivity.
Qed.
Lemma tends_bind {A B C} (F:A -> out B) G (F2:B -> out C) G2 : tends F G -> tends F2 G2 ->
  tends (fun a => bind (F a) F2) (fun m a => bind (G m a) (G2 m)).
Proof.
  intros H H2 a c E. apply bind_good in E as (b&B1&E). destruct (H _ _ B1) as (n&N). destruct (H2 _ _ E) as (k&K).
  exists (Nat.max n k). intros m M. rewrite N by lia. simpl. apply K. lia.
Qed.
Notation full := (interp enact_val (exact real) Tup set_val).
Notation upto m := (interp enact_val (exact (bounded m)) Tup set_val).
Lemma tends_rounds F G k item whole : tends F G -> forall cs done,
  tends (rounds enact_val Tup set_val F k item whole cs done) (fun m => rounds enact_val Tup set_val (G m) k item whole cs done).
Proof.
  intros H cs; induction cs as [|c cs IH]; intros done s us E; simpl in E; [exists 0; auto|].
  apply bind_good in E as (vs&V&E). destruct (H _ _ V) as (n&N).
  pose (next (body:vstate -> out (list vstate)) u := match settled u, slots u item with
     | true,Some v => rounds enact_val Tup set_val body k item whole cs (v::done)
         (St (over k (slots u) (slots s)) [] (floor u) (deep u) (tick u)) | _,_ => stop Waiting end).
  assert (T: tends (next F) (fun m => next (G m))).
  { intros u zs Z1. unfold next in *. destruct (settled u); [|discriminate]. destruct (slots u item); [|discriminate]. exact (IH _ _ _ Z1). }
  destruct (tends_each _ _ T _ _ E) as (j&J).
  exists (Nat.max n j). intros m M. simpl. rewrite N by lia. simpl. apply J. lia.
Qed.
Lemma tends_interp g : tends (full g) (fun m => upto m g).
Proof.
  induction g; intros s us E; simpl in E |- *.
  - exists 0; auto.
  - exists 0; auto.
  - exists 0; auto.
  - apply bind_good in E as (a&A&E). apply bind_good in E as (b&B&E). destruct (IHg1 _ _ A) as (n&N). destruct (IHg2 _ _ B) as (k&K).
    exists (Nat.max n k). intros budget M. rewrite N,K by lia. exact E.
  - exact (tends_bind _ _ _ _ IHg1 (tends_each _ _ IHg2) _ _ E).
  - unfold ask in *. destruct (callable _ _ _); [|discriminate]. apply bind_good in E as (rows&R&E).
    destruct (calls_end _ _ _ R) as (n&N). exists n. intros budget M. unfold exact at 1. rewrite N by lia. exact E.
  - apply bind_good in E as (a&A&E). destruct (IHg1 _ _ A) as (n&N). destruct a as [|u a].
    + destruct (IHg3 _ _ E) as (k&K). exists (Nat.max n k). intros budget M. rewrite N by lia. simpl. apply K; lia.
    + destruct (settled u) eqn:Su; [|discriminate]. destruct (IHg2 _ _ E) as (k&K). exists (Nat.max n k). intros budget M. rewrite N by lia. simpl.
      rewrite Su. apply K; lia.
  - apply bind_good in E as (a&A&E). destruct (IHg _ _ A) as (n&N). exists n. intros budget M. rewrite N by lia. exact E.
  - apply bind_good in E as (a&A&E). destruct (IHg _ _ A) as (n&N). exists n. intros budget M. rewrite N by lia. exact E.
  - destruct (settled s); [|discriminate]. apply bind_good in E as (a&A&E). destruct (IHg1 _ _ A) as (n&N).
    destruct (forallb settled a) eqn:Se; [|discriminate]. destruct (tends_rounds _ _ m item whole IHg2 a [] _ _ E) as (k&K).
    exists (Nat.max n k). intros j J. rewrite N by lia. simpl. rewrite Se. apply K; lia.
Qed.
Lemma tends_invoke g d : tends (invoke enact_val (exact real) Tup set_val g d) (fun m => invoke enact_val (exact (bounded m)) Tup set_val g d).
Proof.
  intros xs rows E. unfold invoke in *. apply bind_good in E as (us&U&E). destruct (tends_interp _ _ _ U) as (n&N).
  exists n. intros m M. rewrite N by lia. exact E.
Qed.
End Limit.
