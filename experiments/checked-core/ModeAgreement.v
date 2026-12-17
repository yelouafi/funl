(* Specialising a call restricts its ordered trace. This is a property of
   the evaluator on fault-free runs. Certification supplies both premises. *)
Require Export ModeOverlay.
Import ListNotations.

Definition normal := Forall (clean (fun _ => True)).
Definition select p s := match overlay s p with Some b => unit b | None => [] end.
Definition restrict p t := bind t (select p).
Lemma restrict_unit p s : restrict p (unit s) = select p s.
Proof. apply bind_unit. Qed.
Lemma restrict_app p t u : restrict p (t++u) = restrict p t ++ restrict p u.
Proof. apply bind_app. Qed.
Lemma no_fault e : normal (error e) -> False.
Proof. intros A. inversion A. assumption. Qed.
Lemma normal_app t u : normal (t++u) <-> normal t /\ normal u.
Proof. apply Forall_app. Qed.
Lemma normal_bind t k : normal (bind t k) -> normal t.
Proof.
  induction t as [|[s|e] t IH]; [constructor| |].
  - change (normal (k s ++ bind t k) -> normal (Give s::t)). rewrite normal_app.
    intros [_ R]. constructor; [exact I|apply IH,R].
  - intros A. inversion A. simpl in *; contradiction.
Qed.

Lemma commute t u k h p q :
  normal (bind t k) -> normal (bind u h) ->
  (normal t -> normal u -> u = restrict p t) ->
  (forall s b, In (Give s) t -> overlay s p = Some b ->
     normal (k s) -> normal (h b) -> h b = restrict q (k s)) ->
  (forall s, In (Give s) t -> overlay s p = None -> normal (k s) -> restrict q (k s) = []) ->
  bind u h = restrict q (bind t k).
Proof.
  intros N M T K D. specialize (T (normal_bind _ _ N) (normal_bind _ _ M)). subst u.
  induction t as [|[s|e] t IH]; [reflexivity| |inversion N; simpl in *; contradiction].
  change (normal (k s ++ bind t k)) in N. apply normal_app in N as [L R].
  change (normal (bind (select p s ++ restrict p t) h)) in M.
  change (bind (select p s ++ restrict p t) h = restrict q (k s ++ bind t k)).
  rewrite bind_app in M |- *. rewrite restrict_app. apply normal_app in M as [A B].
  rewrite (IH R B (fun a b H => K a b (or_intror H)) (fun a H => D a (or_intror H))).
  f_equal. unfold select in *. destruct (overlay s p) as [b|] eqn:E; auto.
  rewrite bind_unit in A |- *. eapply K; eauto. left; auto.
  symmetry. apply D; auto. left; auto.
Qed.

Definition agrees (f:frame -> trace) :=
  forall s p b, overlay s p = Some b -> normal (f s) -> normal (f b) ->
    f b = restrict p (f s).

(* An equation reached with one known side is a single write or a test.
   Fixing the other side first turns that write into a test. *)
Definition setOrTest s t a :=
  match get s t with
  | None => unit (write s t (Some a))
  | Some b => if a =? b then unit s else []
  end.
Lemma writing s p b t a : overlay s p = Some b -> validTerm s t = true ->
  setOrTest b t a = restrict p (setOrTest s t a).
Proof.
  intros E V. unfold setOrTest. rewrite (overlay_get s p b t E).
  destruct (get s t) as [v|] eqn:G.
  - cbn [prefer]. destruct (a =? v); [|reflexivity].
    rewrite restrict_unit. unfold select. now rewrite E.
  - rewrite restrict_unit. unfold select.
    rewrite (overlay_write _ _ _ _ a E V (or_introl G)).
    destruct (get p t) as [v|] eqn:H; [|reflexivity].
    cbn [prefer compatible]. destruct (a =? v) eqn:Q; [|reflexivity].
    apply Nat.eqb_eq in Q. subst v.
    pose proof (overlay_get s p b t E) as D. rewrite G,H in D.
    change (get b t = Some a) in D. rewrite <- D,write_id. reflexivity.
Qed.

Lemma equation x y : agrees (fun s => equate s x y).
Proof.
  intros s p b E. unfold equate.
  rewrite (valid_overlay s p b x E), (valid_overlay s p b y E).
  destruct (validTerm s x && validTerm s y) eqn:V; [|intro N; apply no_fault in N; contradiction].
  apply andb_true_iff in V as [X Y].
  pose proof (writing s p b x (match get s y with Some a=>a|_=>0 end) E X) as W.
  pose proof (writing s p b y (match get s x with Some a=>a|_=>0 end) E Y) as Z.
  unfold setOrTest in W,Z. rewrite (overlay_get s p b x E), (overlay_get s p b y E) in *.
  destruct (get s x) as [u|],(get s y) as [v|]; cbn [prefer] in *.
  - destruct x,y; auto; intro N; apply no_fault in N; contradiction.
  - destruct x,y; auto; intro N; apply no_fault in N; contradiction.
  - destruct (get p x) as [w|]; [rewrite (Nat.eqb_sym w v)|];
      destruct x,y; auto; intro N; apply no_fault in N; contradiction.
  - destruct x,y; intro N; apply no_fault in N; contradiction.
Qed.


Lemma drops t s p : stable s t -> normal t -> overlay s p = None ->
  restrict p t = [].
Proof.
  intros A N E. induction N as [|[r|e] t H N IH]; [reflexivity| |contradiction].
  change (select p r ++ restrict p t = []).
  unfold select. rewrite (overlay_conflict _ _ _ E (A r (or_introl eq_refl))).
  apply IH. intros u U. apply A; right; auto.
Qed.
Definition returns (f:implementation) := forall i s r,
  In (Give r) (f i s) -> complete s r.
Lemma returns_stable f : returns f -> forall i s, stable s (f i s).
Proof. intros R i s r H. apply (R i s r H). Qed.
Lemma call_agrees f i ts : agrees (f i) -> returns f ->
  agrees (invoke f i ts).
Proof.
  intros A F s p b E. unfold invoke.
  destruct (allowed s ts) eqn:V; [|intro N; apply no_fault in N; contradiction].
  destruct (allowed b ts); [|intros _ M; apply no_fault in M; contradiction].
  intros N M. eapply commute with (p:=load p ts); try eassumption.
  - apply A,overlay_load,E.
  - intros r u H G _ _. rewrite restrict_unit. unfold select.
    rewrite (overlay_save ts s p b r E V (F _ _ _ H)),G. reflexivity.
  - intros r H G _. rewrite restrict_unit. unfold select.
    rewrite (overlay_save ts s p b r E V (F _ _ _ H)),G. reflexivity.
Qed.
Lemma run_agrees f g : (forall i, agrees (f i)) -> returns f ->
  agrees (run f g).
Proof.
  intros A F. induction g; cbn [run]; try apply equation; try (apply call_agrees; auto);
    intros s p b E N M.
  - rewrite restrict_unit. unfold select. now rewrite E.
  - reflexivity.
  - unfold readSlot in *. destruct (present (get s x)),(present (get b x));
      try (apply no_fault in N; contradiction); try (apply no_fault in M; contradiction).
    rewrite restrict_unit. unfold select. now rewrite E.
  - apply normal_app in N,M. rewrite restrict_app. f_equal; [apply IHg1|apply IHg2]; tauto.
  - eapply commute with (p:=p); try eassumption.
    + apply IHg1,E.
    + intros r u _ G. apply IHg2,G.
    + intros r _ G H. apply (drops _ r); auto. apply run_stable,returns_stable,F.
  - eapply commute with (p:=None::p); try eassumption.
    + apply IHg. simpl. rewrite E. reflexivity.
    + intros [|x r] u _ G _ _; [discriminate|].
      apply overlay_cons in G as [w [-> [_ W]]]. rewrite restrict_unit.
      unfold select. cbn [tl]. now rewrite W.
    + intros r H G _. pose proof (run_stable _ (returns_stable f F) g _ _ H) as T.
      destruct r as [|x r]; [inversion T|]. rewrite restrict_unit. unfold select.
      cbn [tl]. destruct x; simpl in G; destruct (overlay r p); try discriminate; reflexivity.
  - apply no_fault in N. contradiction.
Qed.
Lemma finish_agrees : agrees finish.
Proof.
  intros s p b E N M. unfold finish in *.
  destruct (full s) eqn:G; [|apply no_fault in N; contradiction].
  destruct (full b); [|apply no_fault in M; contradiction].
  rewrite restrict_unit. unfold select. now rewrite E.
Qed.
Lemma program_returns ds : returns (program ds).
Proof.
  induction ds as [|d ds IH]; intros [|i] s r H; cbn [program] in H;
    try (destruct H as [H|[]]; discriminate); try (eapply IH; exact H).
  unfold execute in H. destruct (lookup _ _) in H; [|destruct H as [H|[]]; discriminate].
  eapply finish_stable; [apply run_stable,program_stable|exact H].
Qed.
Theorem program_agrees ds : forall i, agrees (program ds i).
Proof.
  induction ds as [|d ds IH]; intros [|i]; cbn [program]; try apply IH;
    intros s p b E N M; try (apply no_fault in N; contradiction).
  unfold execute in *. destruct (lookup _ s); [|apply no_fault in N; contradiction].
  destruct (lookup _ b); [|apply no_fault in M; contradiction].
  eapply commute with (p:=p); try eassumption.
  - apply run_agrees; auto using program_returns.
  - intros r u _ G. apply finish_agrees,G.
  - intros r _ G H. unfold finish in *. destruct (full r);
      [|apply no_fault in H; contradiction].
    rewrite restrict_unit. unfold select. now rewrite G.
Qed.


Lemma overlay_more s b : extends s b -> overlay s b = Some b.
Proof.
  intros E. induction E as [|x y t r K E IH]; [reflexivity|].
  simpl. rewrite IH. destruct K as [-> | ->]; [reflexivity|].
  destruct y; simpl; auto. rewrite Nat.eqb_refl; reflexivity.
Qed.
Definition matches b a :=
  match a with
  | Fault _ => false
  | Give r => match overlay r b with Some _ => true | None => false end
  end.
Lemma restrict_full s b t : Forall (clean (complete s)) t ->
  restrict b t = filter (matches b) t.
Proof.
  intros T. induction T as [|[r|e] t H T IH]; [reflexivity| |contradiction].
  change (select b r ++ restrict b t = filter (matches b) (Give r::t)).
  rewrite IH. unfold select. cbn [filter matches].
  destruct (overlay r b) as [u|] eqn:E; [|reflexivity].
  rewrite (overlay_full r b u (proj2 H) E). reflexivity.
Qed.
Lemma clean_normal P t : Forall (clean P) t -> normal t.
Proof.
  intros T. induction T as [|[r|e] t H T IH]; try contradiction; constructor; auto. exact I.
Qed.

(* There is no deduplication, permutation or premise about sharing
   a particular intermediate mode. Both lookups name the same body. *)
Theorem mode_agreement d ds s b c c' :
  ok (certify (d::ds)) = true ->
  lookup (modes d) s = Some c -> lookup (modes d) b = Some c' ->
  extends s b ->
  program (d::ds) 0 b = filter (matches b) (program (d::ds) 0 s).
Proof.
  intros C L R E. pose proof (certified_modes d ds C) as A.
  destruct (A _ _ L) as [S _]. destruct (A _ _ R) as [B _].
  rewrite <- (restrict_full s b _ S).
  apply program_agrees; auto using overlay_more; eapply clean_normal; eauto.
Qed.

(* Consequence of the two unary promises. Even hidden implementations
   cannot generate the same number twice if every test returns at most one. *)
Corollary no_double d ds a :
  ok (certify (d::ds)) = true ->
  lookup (modes d) [None] = Some (Spec [false] 2 (Some 2)) ->
  lookup (modes d) [Some a] = Some (Spec [true] 0 (Some 1)) ->
  program (d::ds) 0 [None] <> [Give [Some a]; Give [Some a]].
Proof.
  intros C L R D.
  pose proof (mode_agreement d ds _ _ _ _ C L R
    ltac:(constructor; [left; auto|constructor])) as E.
  rewrite D in E. cbn [filter matches overlay compatible] in E. rewrite Nat.eqb_refl in E.
  destruct (certified_modes d ds C _ _ R) as [_ [_ B]]. rewrite E in B.
  simpl in B. lia.
Qed.
Print Assumptions mode_agreement.
Print Assumptions no_double.
