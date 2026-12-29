(* Following one answer at every call covers the whole run.

   [follow c] keeps only answer [c t] of the call made at tick t. If every
   such run ends well, so does the full run, and each of its answers is an
   answer of some such run. *)
Require Export RunLemmas.

Section Follow.
Variable calls : target -> proc.
Definition follow (c:nat -> nat) (d:bool) (t:nat) who xs : out (list (row val)) :=
  let* rows := calls who xs in
  if d then Good rows else match nth_error rows (c t) with Some r => Good [r] | None => Good [] end.
Notation full := (interp enact_val (exact calls) Tup set_val).
Notation one c := (interp enact_val (follow c) Tup set_val).

(* Where answers are counted there is nothing to choose. *)
Lemma settle_deep n : forall s ts, settle enact_val n s = Good ts -> Forall (fun t => deep t = deep s) ts.
Proof. intros s ts H. apply Forall_forall. intros t I. now destruct (settle_keeps _ _ _ H _ I) as (_&D&_). Qed.
Lemma rounds_ext (f g:vstate -> out (list vstate)) m item whole : keeps f ->
  (forall s, deep s = true -> f s = g s) -> forall cs done s, deep s = true ->
  rounds enact_val Tup set_val f m item whole cs done s = rounds enact_val Tup set_val g m item whole cs done s.
Proof.
  intros K E; induction cs as [|c cs IH]; intros done s D; simpl; auto. rewrite E by exact D.
  destruct (g _) as [us|h] eqn:G; [|reflexivity]. simpl. apply each_ext. intros u I.
  destruct (settled u); auto. destruct (slots u item); auto. apply IH. simpl.
  rewrite <-E in G by exact D. destruct (K _ _ G _ I) as (_&D'&_). simpl in D'. congruence.
Qed.
Lemma counted c g : forall s, deep s = true -> one c g s = full g s.
Proof.
  induction g; intros s D; simpl; auto.
  - now rewrite IHg1,IHg2.
  - rewrite IHg1 by auto. destruct (full g1 s) as [us|] eqn:E; simpl; auto. apply each_ext.
    intros u I. apply IHg2. destruct (interp_keeps _ _ _ _ E _ I) as (_&D'&_). congruence.
  - unfold ask. destruct (callable _ _ _); auto. rewrite D. unfold follow,exact. now destruct (calls _ _).
  - rewrite IHg1 by auto. destruct (full g1 _); simpl; auto. destruct a as [|u us]; auto. destruct (settled u); auto.
  - now rewrite IHg by auto.
  - now rewrite IHg by auto.
  - destruct (settled s); auto. rewrite IHg1 by auto. destruct (full g1 _); simpl; auto.
    destruct (forallb settled a); auto. apply rounds_ext; auto. intros; apply interp_keeps.
Qed.

Definition agree (c c':nat -> nat) lo hi := forall t, lo <= t < hi -> c' t = c t.
Definition reaches (m:out (list vstate)) u := (exists h, m = Halt h) \/ exists us, m = Good us /\ In u us.
Definition follows (F:vstate -> out (list vstate)) (G:(nat -> nat) -> vstate -> out (list vstate)) :=
  forall s, deep s = false ->
  (forall us, F s = Good us -> forall u, In u us -> deep u = false /\ tick s <= tick u /\
     exists c, forall c', agree c c' (tick s) (tick u) -> reaches (G c' s) u) /\
  (forall h, F s = Halt h -> exists c, forall c', (forall t, tick s <= t -> c' t = c t) -> exists h', G c' s = Halt h').
Lemma follows_same F : keeps F -> follows F (fun _ => F).
Proof.
  intros K s D; split.
  - intros us H u I. destruct (K _ _ H _ I) as (_&D'&T). repeat split; auto; [congruence|].
    exists (fun _ => 0). intros; right; eauto.
  - intros h H. exists (fun _ => 0). eauto.
Qed.
Definition splice (c d:nat -> nat) at_ t := if t <? at_ then c t else d t.
Lemma splice_low c d a c' lo hi : agree (splice c d a) c' lo hi -> a <= hi -> agree c c' lo a.
Proof. intros H A t T. rewrite H by lia. unfold splice. destruct (Nat.ltb_spec t a); [auto|lia]. Qed.
Lemma splice_high c d a c' lo hi : agree (splice c d a) c' lo hi -> lo <= a -> agree d c' a hi.
Proof. intros H A t T. rewrite H by lia. unfold splice. destruct (Nat.ltb_spec t a); [lia|auto]. Qed.
Lemma reaches_bind m (f:vstate -> out (list vstate)) u v : reaches m u -> reaches (f u) v ->
  reaches (bind m (each f)) v.
Proof.
  intros [(h&->)|(us&->&I)]; [left; simpl; eauto|]. intros R. simpl.
  destruct (each f us) as [ys|h] eqn:E; [|left; eauto]. right. exists ys; split; auto.
  destruct (each_all _ _ _ _ E I) as (zs&Z1&J). destruct R as [(h&H)|(vs&H&K)]; [congruence|].
  apply J. congruence.
Qed.
Lemma halts_bind m (f:vstate -> out (list vstate)) u h : reaches m u -> f u = Halt h -> exists h', bind m (each f) = Halt h'.
Proof.
  intros [(h'&->)|(us&->&I)] H; [simpl; eauto|]. simpl. destruct (each f us) as [ys|h'] eqn:E; eauto.
  destruct (each_all _ _ _ _ E I) as (zs&Z1&_). congruence.
Qed.
Lemma follows_seq F G F2 G2 : follows F G -> follows F2 G2 ->
  follows (fun s => bind (F s) (each F2)) (fun c s => bind (G c s) (each (G2 c))).
Proof.
  intros A B s D. destruct (A s D) as [A1 A2]. split.
  - intros vs H v I. apply bind_good in H as (us&U&H). apply (each_good _ _ _ H) in I as (u&zs&I&Z1&K).
    destruct (A1 _ U _ I) as (Du&Tu&c&C). destruct (B u Du) as [B1 _].
    destruct (B1 _ Z1 _ K) as (Dv&Tv&d&E). repeat split; auto; [lia|].
    exists (splice c d (tick u)). intros c' Ag. eapply reaches_bind.
    + apply C. eapply splice_low; eauto.
    + apply E. eapply splice_high; eauto.
  - intros h H. apply bind_halt in H as [H|(us&U&H)].
    + destruct (A2 _ H) as (c&C). exists c. intros c' Ag. destruct (C c' Ag) as (h'&->). simpl; eauto.
    + apply each_halt in H as (u&I&H). destruct (A1 _ U _ I) as (Du&Tu&c&C).
      destruct (B u Du) as [_ B2]. destruct (B2 _ H) as (d&E). exists (splice c d (tick u)). intros c' Ag.
      destruct (E c') as (h'&E').
      { intros t T. rewrite Ag by lia. unfold splice. destruct (Nat.ltb_spec t (tick u)); [lia|auto]. }
      eapply halts_bind; [|exact E']. apply C. intros t T. rewrite Ag by lia. unfold splice.
      destruct (Nat.ltb_spec t (tick u)); [auto|lia].
Qed.
Lemma follows_ext F G F' G' : (forall s, F' s = F s) -> (forall c s, G' c s = G c s) -> follows F G -> follows F' G'.
Proof.
  intros A B H s D. destruct (H s D) as [H1 H2]. split.
  - intros us E u I. rewrite A in E. destruct (H1 _ E _ I) as (X&Y&c&C). repeat split; auto. exists c. intros. rewrite B; auto.
  - intros h E. rewrite A in E. destruct (H2 _ E) as (c&C). exists c. intros. rewrite B; auto.
Qed.
(* A step that first changes the state, but not its mark or tick. *)
Lemma follows_move F G (move:vstate -> vstate) : (forall s, deep (move s) = deep s /\ tick (move s) = tick s) ->
  follows F G -> follows (fun s => F (move s)) (fun c s => G c (move s)).
Proof.
  intros M H s D. destruct (M s) as [M1 M2]. destruct (H (move s)) as [H1 H2]; [congruence|]. rewrite M2 in *. split; auto.
Qed.
Lemma follows_pick {A} (f:vstate -> A) F G : (forall a, follows (F a) (G a)) ->
  follows (fun s => F (f s) s) (fun c s => G (f s) c s).
Proof. intros H s D. exact (H (f s) s D). Qed.
Lemma follows_good (f:vstate -> list vstate) : (forall s u, In u (f s) -> deep u = deep s /\ tick u = tick s) ->
  follows (fun s => Good (f s)) (fun _ s => Good (f s)).
Proof.
  intros H s D; split; [|discriminate]. intros us [= <-] u I. destruct (H _ _ I) as [A B].
  repeat split; [congruence|lia|]. exists (fun _ => 0). intros; right; eauto.
Qed.
Lemma follows_stop r : follows (fun _ => stop r) (fun _ _ => stop r).
Proof. intros s D; split; [discriminate|]. intros h _. exists (fun _ => 0). intros; eexists; reflexivity. Qed.

Lemma follows_ask who args : follows (ask enact_val (exact calls) who args) (fun c => ask enact_val (follow c) who args).
Proof.
  intros s D. unfold ask. destruct (callable _ _ _); [|now apply follows_stop]. rewrite D.
  unfold exact, follow. destruct (calls who _) as [rows|h0] eqn:C; simpl;
    [|split; [discriminate|]; intros; exists (fun _ => 0); eauto].
  set (next r := wake enact_val _). split.
  - intros us H u I. apply (each_good _ _ _ H) in I as (r&zs&I&Z1&K).
    destruct (wake_keeps _ _ Z1 _ K) as (_&D'&T). simpl in D',T. repeat split; [auto|lia|].
    destruct (In_nth_error _ _ I) as (n&N). exists (fun _ => n). intros c' Ag. rewrite Ag by lia. cbv beta. unfold row in *. rewrite N.
    right. exists zs. split; [|exact K]. cbn [bind each]. rewrite Z1. cbn [bind]. now rewrite app_nil_r.
  - intros h H. apply each_halt in H as (r&I&H). destruct (In_nth_error _ _ I) as (n&N).
    exists (fun _ => n). intros c' Ag. rewrite Ag by lia. cbv beta. unfold row in *. rewrite N. exists h.
    cbn [bind each]. now rewrite H.
Qed.
Lemma follows_rounds F G m item whole : follows F G -> forall cs done,
  follows (rounds enact_val Tup set_val F m item whole cs done)
          (fun c => rounds enact_val Tup set_val (G c) m item whole cs done).
Proof.
  intros B cs; induction cs as [|q cs IH]; intros done; simpl.
  - apply (follows_same (fun s => collect enact_val Tup set_val s whole (rev done))). apply collect_keeps.
  - (* The next round starts from outer slots that depend on this state. *)
    apply (follows_pick (@slots val)
      (fun sl s => bind (F (with_slots s (over m (slots s) (slots q)))) (each (fun u => match settled u, slots u item with
          | true,Some v => rounds enact_val Tup set_val F m item whole cs (v::done)
              (St (over m (slots u) sl) [] (floor u) (deep u) (tick u)) | _,_ => stop Waiting end)))
      (fun sl c s => bind (G c (with_slots s (over m (slots s) (slots q)))) (each (fun u => match settled u, slots u item with
          | true,Some v => rounds enact_val Tup set_val (G c) m item whole cs (v::done)
              (St (over m (slots u) sl) [] (floor u) (deep u) (tick u)) | _,_ => stop Waiting end)))).
    intros sl. apply (follows_seq (fun s => F (with_slots s _)) (fun c s => G c (with_slots s _))).
    + apply (follows_move F G (fun s => with_slots s (over m (slots s) (slots q)))); auto.
    + intros u D. destruct (settled u); [|now apply follows_stop]. destruct (slots u item) as [v|]; [|now apply follows_stop].
      exact (IH (v::done) (St (over m (slots u) sl) [] (floor u) (deep u) (tick u)) D).
Qed.
Lemma follows_interp g : follows (full g) (fun c => one c g).
Proof.
  induction g; simpl.
  - apply (follows_good (fun s => [s])). intros s u [<-|[]]; auto.
  - apply (follows_good (fun s => [])). intros s u [].
  - apply (follows_same (fun s => wake enact_val (St (slots s) (parked s ++ [e]) (floor s) (deep s) (tick s)))).
    intros s ts H t I. exact (wake_keeps _ _ H _ I).
  - intros s D. destruct (IHg1 s D) as [A1 A2]. destruct (IHg2 s D) as [B1 B2]. split.
    + intros us H u I. apply bind_good in H as (xs&X&H). apply bind_good in H as (ys&Y&H). injection H as <-.
      apply in_app_iff in I as [I|I]; [destruct (A1 _ X _ I) as (P&Q&c&C)|destruct (B1 _ Y _ I) as (P&Q&c&C)];
        repeat split; auto; exists c; intros c' Ag; destruct (C c' Ag) as [(h&H)|(vs&H&J)];
        destruct (one c' g1 s) as [vs1|] eqn:E1; try discriminate; simpl; try (left; eauto; fail);
        destruct (one c' g2 s) as [vs2|] eqn:E2; try discriminate; simpl; try (left; eauto; fail);
        right; eexists; split; try reflexivity; apply in_app_iff; injection H as ->; auto.
    + intros h H. apply bind_halt in H as [H|(xs&X&H)].
      * destruct (A2 _ H) as (c&C). exists c. intros c' Ag. destruct (C c' Ag) as (h'&->). simpl; eauto.
      * apply bind_halt in H as [H|(ys&Y&H)]; [|discriminate]. destruct (B2 _ H) as (c&C). exists c. intros c' Ag.
        destruct (C c' Ag) as (h'&->). destruct (one c' g1 s); simpl; eauto.
  - apply follows_seq; auto.
  - apply follows_ask.
  - eapply follows_ext; [reflexivity| |].
    { intros c s. rewrite counted by reflexivity. reflexivity. }
    intros s D. destruct (full g1 (inner m s)) as [[|u us]|h] eqn:E; simpl.
    + now apply IHg3.
    + destruct (settled u); [|now apply follows_stop]. exact (IHg2 (with_slots s (slots u)) D).
    + split; [discriminate|]. intros; exists (fun _ => 0); eauto.
  - eapply follows_ext; [reflexivity| |apply follows_same; exact (interp_keeps _ (Once may_fail m g))].
    intros c s. simpl. now rewrite counted by reflexivity.
  - eapply follows_ext; [reflexivity| |apply follows_same; exact (interp_keeps _ (All m g item whole))].
    intros c s. simpl. now rewrite counted by reflexivity.
  - eapply follows_ext; [reflexivity| |].
    { intros c s. rewrite counted by reflexivity. reflexivity. }
    intros s D. destruct (settled s); [|now apply follows_stop].
    destruct (full g1 (inner m s)) as [us|h]; simpl; [|split; [discriminate|]; intros; exists (fun _ => 0); eauto].
    destruct (forallb settled us); [|now apply follows_stop]. now apply follows_rounds.
Qed.

Theorem invoke_counted c g xs : invoke enact_val (follow c) Tup set_val g true xs = invoke enact_val (exact calls) Tup set_val g true xs.
Proof. unfold invoke. now rewrite counted. Qed.
Theorem invoke_followed (R:row val -> Prop) g xs :
  (forall c, exists rows, invoke enact_val (follow c) Tup set_val g false xs = Good rows /\ Forall R rows) ->
  exists rows, invoke enact_val (exact calls) Tup set_val g false xs = Good rows /\ Forall R rows.
Proof.
  intros H. unfold invoke in *. set (finish u := let* r := leave (length xs) u in Good [r]) in *.
  destruct (follows_interp g (start xs false) eq_refl) as [A B].
  destruct (full g (start xs false)) as [us|h] eqn:E.
  - assert (P: forall u, In u us -> exists r, finish u = Good [r] /\ R r).
    { intros u I. destruct (A _ eq_refl _ I) as (_&_&c&C). specialize (C c (fun _ _ => eq_refl)).
      destruct (H c) as (rows&G&F). destruct C as [(h&C)|(vs&C&J)]; rewrite C in G; [discriminate|]. simpl in G.
      destruct (each_all _ _ _ _ G J) as (zs&Z1&K). unfold finish in Z1. apply bind_good in Z1 as (r&L&Z1).
      injection Z1 as <-. exists r. unfold finish. rewrite L. split; auto.
      rewrite Forall_forall in F. apply F,K. now left. }
    clear - P. simpl. induction us as [|u us IH]; [exists []; split; auto|].
    destruct (P u (or_introl eq_refl)) as (r&E&Rr). destruct IH as (rows&E'&F); [intros; apply P; now right|].
    exists (r::rows). cbn [each]. rewrite E. cbn [bind]. rewrite E'. split; [reflexivity|constructor; auto].
  - destruct (B _ eq_refl) as (c&C). destruct (C c (fun _ _ => eq_refl)) as (h'&C').
    destruct (H c) as (rows&G&_). rewrite C' in G. discriminate.
Qed.
End Follow.
