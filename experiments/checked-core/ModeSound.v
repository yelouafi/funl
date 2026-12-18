Require Export ModeChecker.
Import ListNotations.

Lemma get_code L f t s : injection L f -> incl (termValues t) L ->
  get (code f s) t = option_map f (get s t).
Proof.
  intros [I F] H. destruct t as [i|n]; simpl in *.
  - revert i. induction s; intros [|i]; simpl; auto.
  - rewrite F by (apply H; now left). reflexivity.
Qed.
Lemma write_code f t a s :
  write (code f s) t (option_map f a) = code f (write s t a).
Proof.
  destruct t as [i|]; simpl; auto. revert i.
  induction s; intros [|i]; simpl; auto. f_equal. auto.
Qed.
Lemma save_code f ts s r :
  save (code f s) ts (code f r) = code f (save s ts r).
Proof.
  revert s r. induction ts; intros s [|x xs]; cbn [save]; auto.
  change (save (write (code f s) a (option_map f x)) ts (code f xs) = code f (save (write s a x) ts xs)).
  rewrite write_code. auto.
Qed.
Lemma load_code L f ts s : injection L f -> incl (argValues ts) L ->
  load (code f s) ts = code f (load s ts).
Proof.
  intros F. induction ts; simpl; auto. intros H. unfold argValues in H. simpl in H.
  f_equal; [apply (get_code L); [auto|eapply included_left;exact H]|apply IHts;eapply included_right;exact H].
Qed.
Lemma full_code f s : full (code f s) = full s.
Proof. induction s as [|[|] s IH]; simpl; auto. Qed.
Lemma mode_code f s : mode (code f s) = mode s.
Proof. induction s as [|[|] s IH]; simpl; congruence. Qed.
Lemma valid_code f t s : validTerm (code f s) t = validTerm s t.
Proof. destruct t; simpl; auto. unfold code. rewrite map_length. reflexivity. Qed.
Lemma allowed_code L f ts s : injection L f -> allowed (code f s) ts = allowed s ts.
Proof.
  intro F.
  assert (V:forallb (validTerm (code f s)) ts = forallb (validTerm s) ts).
  { induction ts; simpl; auto. rewrite valid_code,IHts; auto. }
  unfold allowed,outputs. rewrite V. f_equal. f_equal. rewrite !flat_map_concat_map.
  f_equal. apply map_ext. intros [i|a]; auto.
  rewrite (get_code L f (Slot i) s F) by (intros v []).
  destruct (get s (Slot i)) as [|]; reflexivity.
Qed.

(* A complaint about a specific fault must point to an event in the
   monitored trace. Only UncertainPath may lack such an event. *)
Definition accounts b t :=
  match b with
  | Problem e => e = UncertainPath \/ In (Fault e) t
  | _ => safe b t
  end.
Lemma accounts_safe b t : accounts b t -> safe b t.
Proof. destruct b; simpl; auto. Qed.
Lemma accounts_plus a b t u :
  accounts a t -> accounts b u -> accounts (plus a b) (t++u).
Proof.
  destruct a as [l v|e], b as [m w|f]; cbn [accounts plus both].
  - apply plus_sound.
  - intros _ [E|H]; [left|right; apply in_or_app]; auto.
  - intros [E|H] _; [left|right; apply in_or_app]; auto.
  - intros A B. destruct (worst_member e f) as [-> | ->];
      [destruct A|destruct B]; auto; right; apply in_or_app; auto.
Qed.
Lemma accounts_possible a b t :
  accounts a t \/ accounts b t -> accounts (possible a b) t.
Proof.
  destruct a as [l v|e], b as [m w|f]; cbn [accounts possible]; auto.
  - apply hull_sound.
  - destruct (issueEq e f) as [->|]; simpl; tauto.
Qed.
Lemma accounts_repeat P l u t k b :
  covers P (Bounds l u) t -> (forall s, P s -> accounts b (k s)) ->
  accounts (repeatBounds l u b) (bind t k).
Proof.
  intros C K.
  pose proof (scale_sound P l u t k b C (fun s H => accounts_safe _ _ (K s H))) as S.
  destruct b as [m v|e].
  - destruct u as [[|n]|],l; exact S.
  - destruct u as [[|n]|]; [destruct l;exact S| |]; destruct l as [|l]; try (left;reflexivity).
    all: destruct C as [F [L U]]; destruct t as [|[s|f] t]; try (simpl in L; lia);
      inversion F as [|a r A T]; subst; try contradiction;
      destruct (K s A) as [E|H]; [left;exact E|right; apply in_or_app; auto].
Qed.

Definition respects L n f (k:consumer) (h:frame -> trace) :=
  forall m g, later L n f m g -> forall s, accounts (k m (code g s)) (h s).
Definition soundAction L (act:action) (impl:frame -> trace) :=
  forall n f s k h, incl L n -> injection L f -> respects L n f k h ->
    accounts (act n (code f s) k) (bind (impl s) h).

Lemma bind_unit s k : bind (unit s) k = k s.
Proof. unfold bind. simpl. apply app_nil_r. Qed.
Lemma bind_app a b k : bind (a++b) k = bind a k ++ bind b k.
Proof. apply flat_map_app. Qed.

Definition liftAnswer f a :=
  match a with Give s => Give (code f s) | Fault e => Fault e end.
Lemma forward_sound L n f k h t :
  injection L f -> respects L n f k h -> length t <= 1 ->
  accounts (forward (map (liftAnswer f) t) n k) (bind t h).
Proof.
  intros F K H. destruct t as [|[s|e] [|a t]]; try (simpl in H;lia); try apply empty_exact;
    try (right; left; reflexivity).
  change (accounts (k n (code f s)) (bind (unit s) h)). rewrite bind_unit.
  apply K,this_world,F.
Qed.
Lemma eq_code L f s x y : injection L f -> incl (termValues x) L -> incl (termValues y) L ->
  equate (code f s) x y = map (liftAnswer f) (equate s x y).
Proof.
  intros F X Y. unfold equate. rewrite !valid_code.
  destruct (_ && _); auto. rewrite (get_code L f x s F X),(get_code L f y s F Y).
  destruct (get s x) as [a|],(get s y) as [b|]; cbn [option_map].
  - assert (E : (f a =? f b) = (a =? b)).
    { apply eq_true_iff_eq. rewrite !Nat.eqb_eq. split; [apply F|congruence]. }
    rewrite E. destruct x,y, (a =? b); reflexivity.
  - pose proof (write_code f y (Some a) s) as W. cbn [option_map] in W.
    rewrite W. destruct x,y; reflexivity.
  - pose proof (write_code f x (Some b) s) as W. cbn [option_map] in W.
    rewrite W. destruct x,y; reflexivity.
  - destruct x,y; reflexivity.
Qed.

Theorem inspect_sound L lib impl g :
  (forall i, soundAction L (lib i) (impl i)) ->
  incl (literals g) L -> soundAction L (inspect lib g) (run impl g).
Proof.
  intros Library. induction g; intros B n f s k h N F K; cbn [literals] in B;
    cbn [inspect run].
  - rewrite bind_unit. eapply K,this_world; auto.
  - apply empty_exact.
  - rewrite (eq_code L) by (eauto using included_left,included_right). eapply forward_sound; eauto.
    unfold equate. destruct (_ && _); [|simpl;lia].
    destruct (get s x), (get s y), x,y; try destruct (_ =? _); simpl; lia.
  - unfold readSlot. rewrite (get_code L) by auto.
    destruct (get s x) as [|]; [|right;left;reflexivity].
    cbn [option_map present forward].
    rewrite bind_unit. apply (K n f (this_world L n f F)).
  - rewrite bind_app. apply accounts_plus; [eapply IHg1|eapply IHg2]; eauto using included_left,included_right.
  - rewrite bind_assoc. eapply IHg1; [eapply included_left;exact B|eauto|exact F|].
    intros m u E r. apply (IHg2 (included_right _ _ _ B) m u r k h).
    + destruct E as [M _]. eapply incl_tran; eauto.
    + apply E.
    + intros p v D. apply K. eapply later_trans; eauto.
  - rewrite bind_assoc. change (None::code f s) with (code f (None::s)).
    eapply IHg; eauto. intros m u E r. rewrite bind_unit.
    destruct r as [|a r]; [exact (K m u E [])|exact (K m u E r)].
  - rewrite (allowed_code L f args s F). unfold invoke.
    destruct (allowed s args); [|right;left;reflexivity]. rewrite bind_assoc.
    rewrite (load_code L f args s F B). eapply Library; [apply incl_appl,N|exact F|].
    intros m u [M [U R]] r. rewrite bind_unit.
    rewrite <- (retains_frame _ _ _ s R ltac:(apply incl_appr,incl_refl)),save_code.
    apply K. split; [eapply included_left;exact M|]. split; auto. intros a E. apply R,in_or_app;auto.
  - right;left;reflexivity.
Qed.

Lemma checked_sound L lib impl d :
  (forall i, soundAction L (lib i) (impl i)) ->
  incl (literals (body d)) L ->
  soundAction L (checkedBody lib d) (fun s => bind (run impl (body d) s) finish).
Proof.
  intros S B n f s k h N F K. unfold checkedBody. rewrite bind_assoc.
  eapply inspect_sound; eauto. intros m u E r.
  unfold finish. rewrite full_code. destruct (full r); [|right;left;reflexivity].
  rewrite bind_unit. exact (K m u E r).
Qed.

Theorem opaque_sound L c impl :
  forall n f s k h, incl L n -> injection L f -> respects L n f k h ->
  covers (complete s) (Bounds (lower c) (upper c)) (impl s) ->
  accounts (opaque c n (code f s) k) (bind (impl s) h).
Proof.
  intros n f s k h N F K C. unfold opaque. eapply accounts_repeat; [exact C|].
  intros r R. rewrite <- code_fill.
  eapply (visit_cases possible (fun b => accounts b (h r)) (fun a b => accounts_possible a b (h r)) L _ r (pin_fill _ _ R)).
  - apply incl_appl,N.
  - exact F.
  - rewrite code_fill,reserve_fill. apply incl_appr,incl_refl.
  - intros m g [G [I T]]. apply K. split; [eapply included_left;exact G|]. split; auto.
    intros a A. apply T,in_or_app;auto.
Qed.


Lemma bind_return t : bind t unit = t.
Proof. induction t as [|[s|e] t IH]; unfold bind in *; simpl; congruence. Qed.
Lemma terminal L n f : respects L n f count unit.
Proof. intros m g E s. apply singleton_exact; exact I. Qed.
Lemma covered_complete b t s : safe b (bind t finish) -> stable s t ->
  covers (complete s) b (bind t finish).
Proof.
  destruct b; simpl; auto. intros [H B] S. split; auto. rewrite Forall_forall in *.
  intros [r|e] A; [eapply finish_stable; eauto|apply (H _ A)].
Qed.
Lemma identity L : injection L (fun x => x).
Proof. split; auto. Qed.
Lemma ok_hull a b : ok (hull a b) = true -> ok a = true /\ ok b = true.
Proof. destruct a,b; simpl; intuition discriminate. Qed.
Lemma ok_require a b : ok (require a b) = true -> ok a = true /\ ok b = true.
Proof. destruct a,b; simpl; intuition discriminate. Qed.
Lemma implication_join (P:Prop) a b :
  (ok a = true -> P) \/ (ok b = true -> P) -> ok (hull a b) = true -> P.
Proof. intros A B. apply ok_hull in B; intuition. Qed.
Lemma same_true xs ys : sameMode xs ys = true -> xs = ys.
Proof.
  revert ys. induction xs as [|[|] xs I]; intros [|[|] ys]; simpl;
    try discriminate; auto; intros; f_equal; auto.
Qed.
Lemma check_entry L lib d s c :
  ok (checkDef lib L d) = true -> lookup (modes d) s = Some c ->
  directions c = mode s /\ ok (checkMode L lib d c) = true.
Proof.
  intros H E. apply find_some in E as [A B]. split; [apply same_true,B|].
  unfold checkDef in H. destruct (modes d) as [|a ms] eqn:M; [discriminate|].
  destruct (wellFormed _ _); [|discriminate].
  eapply (choose_cases _ (a::ms) (checkMode L lib d) c
    (fun b => ok b = true -> ok (checkMode L lib d c) = true)); eauto.
  intros u v J K. apply ok_hull in K; intuition.
Qed.

Definition meets d (impl:frame -> trace) := forall s c,
  lookup (modes d) s = Some c ->
  covers (complete s) (Bounds (lower c) (upper c)) (impl s).
Theorem definition_sound L lib impl d :
  (forall i, soundAction L (lib i) (impl i)) ->
  (forall i s, stable s (impl i s)) ->
  incl (literals (body d)) L ->
  ok (checkDef lib L d) = true -> meets d (execute impl d).
Proof.
  intros S T B D s c E. destruct (check_entry _ _ _ _ _ D E) as [A H].
  unfold checkMode in H. rewrite A in H. unfold execute. rewrite E.
  set (P:=covers (complete s) (Bounds (lower c) (upper c))
          (bind (run impl (body d) s) finish)).
  refine (enumerate_cases (fun b => ok b = true -> P) (implication_join P) L _
    s (pin_inputs s) L (fun x=>x) (fun n r=>assess c (checkedBody lib d n r count))
    (incl_refl _) (identity L) _ _ _).
  - rewrite static_inputs,empty_inputs; intros v [].
  - intros m g [M [G R]] O. eapply pass; [exact O|].
    apply covered_complete; [|apply run_stable,T].
    pose proof (checked_sound L lib impl d S B m g s count unit M G (terminal _ _ _)) as V.
    rewrite bind_return in V; apply accounts_safe,V.
  - rewrite static_inputs. exact H.
Qed.


Lemma export_sound L lib impl d :
  (forall i, soundAction L (lib i) (impl i)) ->
  incl (exposed d) L -> meets d (execute impl d) ->
  soundAction L (exportMode opaque lib d) (execute impl d).
Proof.
  intros I B A n f s k h N F K. unfold exportMode,lookup. rewrite mode_code.
  fold (lookup (modes d) s). destruct (lookup (modes d) s) eqn:E; [|unfold execute; rewrite E; right; left; reflexivity].
  unfold exposed in B. destruct (visible d).
  - unfold execute. rewrite E. eapply checked_sound; eauto.
  - eapply opaque_sound; eauto.
Qed.

Theorem library_sound ds : ok (certify ds) = true ->
  forall L, incl (visibleValues ds) L -> forall i, soundAction L (interfaces ds i) (monitored ds i).
Proof.
  induction ds as [|d ds IH]; intros C L B i.
  - intros n f s k h N F K. right; left; reflexivity.
  - apply ok_require in C as [T H]. specialize (IH T). cbn [visibleValues] in B.
    destruct i; cbn [interfaces interfacesUsing monitored]; [|apply IH; eapply included_right;exact B].
    apply export_sound; [apply IH; eapply included_right;exact B|eapply included_left;exact B|].
    eapply (definition_sound (basis d ds) (interfaces ds) (monitored ds) d);
      [apply IH|apply monitored_stable| |exact H]; unfold basis; auto using incl_appl,incl_appr,incl_refl.
Qed.

(* The lookup and the proof refer to one definition and one library.
   Each suffix of a certified library is itself certified. *)
Theorem monitored_certified_modes d ds : ok (certify (d::ds)) = true ->
  meets d (monitored (d::ds) 0).
Proof.
  intros C. apply ok_require in C as [T H]. eapply (definition_sound (basis d ds) (interfaces ds) (monitored ds) d);
    [apply (library_sound ds T); unfold basis; auto using incl_appl,incl_appr,incl_refl|apply monitored_stable| |exact H];
    unfold basis; auto using incl_appl,incl_appr,incl_refl.
Qed.
Theorem query_evidence ds g s : ok (certify ds) = true ->
  accounts (infer ds g s) (run (monitored ds) g s).
Proof.
  intro T. unfold infer. destruct (certify ds) eqn:C; [|discriminate].
  set (L:= visibleValues ds ++ literals g).
  pose proof (inspect_sound L _ _ g (library_sound ds ltac:(rewrite C; reflexivity)
    L ltac:(apply incl_appl,incl_refl)) ltac:(apply incl_appr,incl_refl) L (fun x => x) s count unit
    (incl_refl _) (identity _) (terminal _ _ _)) as H.
  assert (E:code (fun x => x) s = s).
  { clear. unfold code. induction s as [|[|] s IH]; simpl; auto; f_equal; exact IH. }
  rewrite bind_return,E in H. exact H.
Qed.
Theorem monitored_infer_sound ds g s :
  covers (extends s) (infer ds g s) (run (monitored ds) g s).
Proof.
  destruct (ok (certify ds)) eqn:C; [|unfold infer; destruct (certify ds); [discriminate|exact I]].
  pose proof (accounts_safe _ _ (query_evidence ds g s C)) as H.
  destruct (infer ds g s); [|exact I].
  simpl in *. destruct H as [A B]. split; auto. rewrite Forall_forall in *.
  intros [r|e] V; [eapply run_stable; [apply monitored_stable|exact V]|apply (A _ V)].
Qed.
Print Assumptions monitored_certified_modes.
Print Assumptions monitored_infer_sound.


(* Replacing a certified hidden implementation cannot change a client's
   answer, even through intervening transparent definitions. Private
   literals are excluded from the client's enumeration basis as well. *)
Lemma hidden_interface newer earlier ms g h :
  let left := newer ++ Def Declared ms g :: earlier in
  let right := newer ++ Def Declared ms h :: earlier in
  interfaces left = interfaces right /\ visibleValues left = visibleValues right.
Proof.
  induction newer as [|d newer IH]; cbn [app interfaces interfacesUsing visibleValues].
  - split; reflexivity.
  - destruct IH as [A B]. now rewrite A,B.
Qed.
Theorem hidden_clients newer earlier ms g h q s :
  let left := newer ++ Def Declared ms g :: earlier in
  let right := newer ++ Def Declared ms h :: earlier in
  ok (certify left) = true -> ok (certify right) = true ->
  infer left q s = infer right q s.
Proof.
  cbn zeta. intros C D. unfold infer.
  destruct (hidden_interface newer earlier ms g h) as [A B]. rewrite A,B.
  destruct (certify (newer ++ Def Declared ms g :: earlier)),
           (certify (newer ++ Def Declared ms h :: earlier)); try discriminate; reflexivity.
Qed.
Print Assumptions hidden_clients.
