Require Export ModeChecker.
Import ListNotations.

Lemma get_code L f t s : injection L f -> litLimit t <= L ->
  get (code f s) t = option_map f (get s t).
Proof.
  intros [I F] H. destruct t as [i|n]; simpl in *.
  - revert i. induction s; intros [|i]; simpl; auto.
  - rewrite F by lia. reflexivity.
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
Lemma load_code L f ts s : injection L f -> argLimit ts <= L ->
  load (code f s) ts = code f (load s ts).
Proof.
  intros F. induction ts; simpl; auto. intros H. unfold argLimit in H. simpl in H.
  f_equal; [apply (get_code L); auto;lia|apply IHts; unfold argLimit; lia].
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
  rewrite (get_code L f (Slot i) s F) by (simpl; lia).
  destruct (get s (Slot i)) as [|]; reflexivity.
Qed.

Definition respects L n f (k:consumer) (h:frame -> trace) :=
  forall m g, later L n f m g -> forall s, safe (k m (code g s)) (h s).
Definition soundAction L (act:action) (impl:frame -> trace) :=
  forall n f s k h, L <= n -> injection L f -> respects L n f k h ->
    safe (act n (code f s) k) (bind (impl s) h).

Lemma bind_unit s k : bind (unit s) k = k s.
Proof. unfold bind. simpl. apply app_nil_r. Qed.
Lemma bind_app a b k : bind (a++b) k = bind a k ++ bind b k.
Proof. apply flat_map_app. Qed.

Definition liftAnswer f a :=
  match a with Give s => Give (code f s) | Fault e => Fault e end.
Lemma forward_sound L n f k h t :
  injection L f -> respects L n f k h ->
  safe (forward (map (liftAnswer f) t) n k) (bind t h).
Proof.
  intros F K. destruct t as [|[s|e] [|a t]]; try exact I; try apply empty_exact.
  change (safe (k n (code f s)) (bind (unit s) h)). rewrite bind_unit.
  apply K,this_world,F.
Qed.
Lemma eq_code L f s x y : injection L f -> litLimit x <= L -> litLimit y <= L ->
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
  literals g <= L -> soundAction L (inspect lib g) (run impl g).
Proof.
  intros Library. induction g; intros B n f s k h N F K; cbn [literals] in B;
    cbn [inspect run].
  - rewrite bind_unit. eapply K,this_world; auto.
  - apply empty_exact.
  - rewrite (eq_code L) by (auto;lia). eapply forward_sound; eauto.
  - unfold readSlot. rewrite (get_code L) by auto.
    destruct (get s x) as [|]; [|exact I].
    cbn [option_map present forward].
    rewrite bind_unit. apply (K n f (this_world L n f F)).
  - rewrite bind_app. apply plus_sound; [eapply IHg1|eapply IHg2]; eauto;lia.
  - rewrite bind_assoc. eapply IHg1; [lia|eauto|exact F|].
    intros m u E r. apply (IHg2 ltac:(lia) m u r k h).
    + destruct E as [M _]. lia.
    + apply E.
    + intros p v D. apply K. eapply later_trans; eauto.
  - rewrite bind_assoc. change (None::code f s) with (code f (None::s)).
    eapply IHg; eauto. intros m u E r. rewrite bind_unit.
    destruct r as [|a r]; [exact (K m u E [])|exact (K m u E r)].
  - rewrite (allowed_code L f args s F). unfold invoke.
    destruct (allowed s args); [|exact I]. rewrite bind_assoc.
    rewrite (load_code L f args s F B). eapply Library; [lia|exact F|].
    intros m u [M [U R]] r. rewrite bind_unit.
    rewrite <- (retains_frame _ _ _ s R (Nat.le_max_r _ _)),save_code.
    apply K. split; [lia|]. split; auto. intros a E. apply R;lia.
  - exact I.
Qed.

Lemma checked_sound L lib impl d :
  (forall i, soundAction L (lib i) (impl i)) ->
  literals (body d) <= L ->
  soundAction L (checkedBody lib d) (fun s => bind (run impl (body d) s) finish).
Proof.
  intros S B n f s k h N F K. unfold checkedBody. rewrite bind_assoc.
  eapply inspect_sound; eauto. intros m u E r.
  unfold finish. rewrite full_code. destruct (full r); [|exact I].
  rewrite bind_unit. exact (K m u E r).
Qed.

Theorem opaque_sound L c impl :
  forall n f s k h, L <= n -> injection L f -> respects L n f k h ->
  covers (complete s) (Bounds (lower c) (upper c)) (impl s) ->
  safe (opaque c n (code f s) k) (bind (impl s) h).
Proof.
  intros n f s k h N F K C. unfold opaque. eapply scale_sound; [exact C|].
  intros r R. rewrite <- code_fill.
  eapply (enumerate_cases (fun b => safe b (h r)) (fun a b => hull_sound _ a b (h r)) L _ r (pin_fill _ _ R)).
  - lia.
  - exact F.
  - rewrite code_fill,reserve_fill. lia.
  - intros m g [G [I T]]. apply K. split; [lia|]. split; auto.
    intros a A. apply T;lia.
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
  literals (body d) <= L ->
  ok (checkDef lib L d) = true -> meets d (execute impl d).
Proof.
  intros S T B D s c E. destruct (check_entry _ _ _ _ _ D E) as [A H].
  unfold checkMode in H. rewrite A in H. unfold execute. rewrite E.
  set (P:=covers (complete s) (Bounds (lower c) (upper c))
          (bind (run impl (body d) s) finish)).
  refine (enumerate_cases (fun b => ok b = true -> P) (implication_join P) L _
    s (pin_inputs s) L (fun x=>x) (fun n r=>assess c (checkedBody lib d n r count))
    (le_n _) (identity L) _ _ _).
  - rewrite static_inputs,empty_inputs; lia.
  - intros m g [M [G R]] O. eapply pass; [exact O|].
    apply covered_complete; [|apply run_stable,T].
    pose proof (checked_sound L lib impl d S B m g s count unit M G (terminal _ _ _)) as V.
    rewrite bind_return in V; exact V.
  - rewrite static_inputs. exact H.
Qed.


Lemma export_sound L lib impl d :
  (forall i, soundAction L (lib i) (impl i)) ->
  exposed d <= L -> meets d (execute impl d) ->
  soundAction L (exportMode lib d) (execute impl d).
Proof.
  intros I B A n f s k h N F K. unfold exportMode,lookup. rewrite mode_code.
  fold (lookup (modes d) s). destruct (lookup (modes d) s) eqn:E; [|exact Logic.I].
  unfold exposed in B. destruct (visible d).
  - unfold execute. rewrite E. eapply checked_sound; eauto.
  - eapply opaque_sound; eauto.
Qed.

Theorem library_sound ds : ok (certify ds) = true ->
  forall L, ceiling ds <= L -> forall i, soundAction L (interfaces ds i) (program ds i).
Proof.
  induction ds as [|d ds IH]; intros C L B i.
  - intros n f s k h N F K. exact I.
  - apply ok_require in C as [T H]. specialize (IH T). cbn [ceiling] in B.
    destruct i; cbn [interfaces program]; [|apply IH; lia].
    apply export_sound; [apply IH; lia|lia|].
    eapply (definition_sound (budget d ds) (interfaces ds) (program ds) d);
      [apply IH|apply program_stable| |exact H]; unfold budget; lia.
Qed.

(* The lookup and the proof refer to one definition and one library.
   Each suffix of a certified library is itself certified. *)
Theorem certified_modes d ds : ok (certify (d::ds)) = true ->
  meets d (program (d::ds) 0).
Proof.
  intros C. apply ok_require in C as [T H]. eapply (definition_sound (budget d ds) (interfaces ds) (program ds) d);
    [apply (library_sound ds T); unfold budget; lia|apply program_stable| |exact H];
    unfold budget; lia.
Qed.
Theorem infer_sound ds g s :
  covers (extends s) (infer ds g s) (run (program ds) g s).
Proof.
  unfold infer. destruct (certify ds) eqn:C; [|exact I].
  set (L:= Nat.max (ceiling ds) (literals g)).
  pose proof (inspect_sound L _ _ g (library_sound ds ltac:(rewrite C; reflexivity)
    L (Nat.le_max_l _ _)) (Nat.le_max_r _ _) L (fun x => x) s count unit
    (le_n _) (identity _) (terminal _ _ _)) as H.
  assert (E:code (fun x => x) s = s).
  { clear. unfold code. induction s as [|[|] s IH]; simpl; auto; f_equal; exact IH. }
  rewrite bind_return,E in H. destruct (inspect _ _ _ _ _) eqn:J; [|exact I].
  simpl in *. destruct H as [A B]. split; auto. rewrite Forall_forall in *.
  intros [r|e] V; [eapply run_stable; [apply program_stable|exact V]|apply (A _ V)].
Qed.
Print Assumptions certified_modes.
Print Assumptions infer_sound.


(* Replacing a certified hidden implementation cannot change a client's
   answer, even through intervening transparent definitions. Private
   literals are excluded from the client's enumeration budget as well. *)
Lemma hidden_interface newer earlier ms g h :
  let left := newer ++ Def Declared ms g :: earlier in
  let right := newer ++ Def Declared ms h :: earlier in
  interfaces left = interfaces right /\ ceiling left = ceiling right.
Proof.
  induction newer as [|d newer IH]; cbn [app interfaces ceiling].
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
