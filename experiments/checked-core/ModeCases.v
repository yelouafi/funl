(* Only equality is observable. Keep the actual visible constants and
   saved values. Every other number is represented by one fresh code.
   A repeat of an existing choice does not introduce a new class. *)
Require Export ModeFrames.
Import ListNotations.

Definition support := list nat.
Definition code (f:nat -> nat) (s:frame) := map (option_map f) s.
Definition injection (L:support) (f:nat -> nat) :=
  (forall a b, f a = f b -> a = b) /\ (forall a, In a L -> f a = a).
Definition retains (n:support) (f g:nat -> nat) := forall a, In (f a) n -> g a = f a.
Definition later L n f m g := incl n m /\ injection L g /\ retains n f g.
Lemma this_world L n f : injection L f -> later L n f n f.
Proof. unfold later,retains; auto using incl_refl. Qed.
Lemma later_trans L n f m g p h :
  later L n f m g -> later L m g p h -> later L n f p h.
Proof.
  intros [N [G R]] [M [H S]]. split; [eapply incl_tran; eauto|]. split; auto.
  intros a B. rewrite S; rewrite R by auto; auto.
Qed.

Lemma included_left (a b c:support) : incl (a++b) c -> incl a c.
Proof. intros H x E. apply H,in_or_app; auto. Qed.
Lemma included_right (a b c:support) : incl (a++b) c -> incl b c.
Proof. intros H x E. apply H,in_or_app; auto. Qed.

Definition swap (a b x:nat) :=
  if x =? a then b else if x =? b then a else x.
Lemma undo a b x : swap a b (swap a b x) = x.
Proof.
  destruct (Nat.eq_dec a b) as [->|D].
  - unfold swap. destruct (Nat.eq_dec x b) as [->|E]; [now rewrite !Nat.eqb_refl|].
    apply Nat.eqb_neq in E. now rewrite !E.
  - assert (ab: swap a b a = b) by (unfold swap; now rewrite Nat.eqb_refl).
    assert (ba: swap a b b = a) by (unfold swap; rewrite (proj2 (Nat.eqb_neq b a) (not_eq_sym D)), Nat.eqb_refl; auto).
    destruct (Nat.eq_dec x a) as [->|A]; [now rewrite ab,ba|].
    destruct (Nat.eq_dec x b) as [->|B]; [now rewrite ba,ab|].
    apply Nat.eqb_neq in A,B. unfold swap. now rewrite A,B,A,B.
Qed.
Definition freshCode (n:support) := S (fold_right Nat.max 0 n).
Definition choices n := freshCode n :: nodup Nat.eq_dec n.
Lemma unused n : ~ In (freshCode n) n.
Proof.
  assert (B:forall x, In x n -> x <= fold_right Nat.max 0 n).
  { induction n; simpl; intros x H; [contradiction|].
    destruct H as [->|H]; [lia|specialize (IHn _ H);lia]. }
  intro H. specialize (B _ H). unfold freshCode in B. lia.
Qed.
Lemma allocate L n f a : incl L n -> injection L f ->
  exists g, later L n f (g a::n) g /\ In (g a) (choices n).
Proof.
  intros N F. destruct (in_dec Nat.eq_dec (f a) n) as [A|A].
  - exists f. unfold later, retains. split.
    + repeat split; auto using incl_tl,incl_refl; apply F.
    + right. apply nodup_In,A.
  - set (z:=freshCode n). assert (Z:~In z n) by apply unused.
    exists (fun b => swap (f a) z (f b)). destruct F as [I K].
    assert (fixes:forall x, In x n -> swap (f a) z x = x).
    { intros x H. unfold swap. destruct (x =? f a) eqn:D.
      - apply Nat.eqb_eq in D; congruence.
      - destruct (x =? z) eqn:E; auto. apply Nat.eqb_eq in E; congruence. }
    split.
    + split; [apply incl_tl,incl_refl|]. split.
      * split.
        -- intros x y E. apply I. apply (f_equal (swap (f a) z)) in E.
           now rewrite !undo in E.
        -- intros x H. rewrite (K x H). apply fixes,N,H.
      * intros b H; apply fixes,H.
    + left. unfold swap. now rewrite Nat.eqb_refl.
Qed.
Definition saved (x:cell) : support := match x with Some n => [n] | None => [] end.
Definition held (s:frame) := flat_map saved s.
Lemma retains_one n f g a : retains n f g -> incl (saved (option_map f a)) n ->
  option_map g a = option_map f a.
Proof. destruct a; simpl; auto. intros R H. f_equal. apply R,H. now left. Qed.
Lemma retains_frame n f g s : retains n f g -> incl (held (code f s)) n ->
  code g s = code f s.
Proof.
  intros R. induction s; [auto|]. intros A. cbn [held flat_map code map] in *.
  f_equal; [eapply retains_one; [exact R|eapply included_left;exact A]|].
  apply IHs. eapply included_right; exact A.
Qed.

(* Some a keeps a known entry (including an unbound slot).
   None requests an arbitrary ground number. *)
Definition pattern := list (option cell).
Definition pin (p:option cell) (a:cell) :=
  match p with Some x => x = a | None => present a = true end.
Definition rename (f:nat -> nat) (ps:pattern) := map (option_map (option_map f)) ps.
Definition reserve (ps:pattern) := flat_map (fun p => match p with
  | Some a => saved a | None => [] end) ps.
Definition consumer := support -> frame -> result.
Fixpoint visit {A:Type} (branch:list nat -> (nat -> A) -> A)
    (ps:pattern) n (k:support -> frame -> A) : A :=
  match ps with
  | [] => k n []
  | Some a::qs => visit branch qs n (fun m r => k m (a::r))
  | None::qs => branch (choices n) (fun x =>
       visit branch qs (x::n) (fun m r => k m (Some x::r)))
  end.
Definition enumerate := visit (@choose nat).

Lemma rename_kept ps n f g : retains n f g -> incl (reserve (rename f ps)) n ->
  rename g ps = rename f ps.
Proof.
  intro R. induction ps as [|[a|] ps IH]; simpl; auto.
  - intro A. f_equal.
    + f_equal. apply (retains_one n); auto. eapply included_left;exact A.
    + apply IH. eapply included_right; exact A.
  - intro A. now rewrite IH.
Qed.

Lemma visit_cases op (Q:result -> Prop)
    (join:forall a b, Q a \/ Q b -> Q (op a b))
    L ps s : Forall2 pin ps s ->
  forall n f (k:consumer), incl L n -> injection L f ->
  incl (reserve (rename f ps)) n ->
  (forall m g, later L n f m g -> Q (k m (code g s))) ->
  Q (visit (@foldCases op nat) (rename f ps) n k).
Proof.
  intros H. induction H as [|p a ps s A E IH]; intros n f k B F W K.
  - apply (K n f), this_world; auto.
  - destruct p as [b|]; simpl in A; cbn [reserve rename flat_map map option_map] in W.
    + subst b. simpl. eapply IH; [exact B|exact F|eapply included_right; exact W|].
      intros m g J. specialize (K m g J). simpl in K.
      rewrite (retains_one n f g a) in K; [exact K|apply J|eapply included_left;exact W].
    + destruct a as [a|]; [|discriminate].
      destruct (allocate L n f a B F) as [g [D V]].
      cbn [rename map option_map visit]. apply fold_cases with (x:=g a); [apply join|exact V|].
      pose proof (rename_kept ps n f g (proj2 (proj2 D)) W) as R.
      unfold rename in R. rewrite <- R.
      eapply IH; [apply incl_tl;exact B|apply D|unfold rename; rewrite R;apply incl_tl;exact W|].
      intros m h J. specialize (K m h (later_trans _ _ _ _ _ _ _ D J)).
      simpl in K. rewrite (proj2 (proj2 J) a) in K by (left;auto). exact K.
Qed.

Definition enumerate_cases := visit_cases hull.
Definition inputs ms : pattern := map (fun b:bool => if b then None else Some None) ms.
Definition fill (s:frame) : pattern :=
  map (fun a => if present a then Some a else None) s.
Lemma pin_inputs s : Forall2 pin (inputs (mode s)) s.
Proof. induction s as [|[a|] s I]; constructor; auto; reflexivity. Qed.
Lemma static_inputs f ms : rename f (inputs ms) = inputs ms.
Proof. induction ms as [|[|] ms I]; simpl; congruence. Qed.
Lemma empty_inputs ms : reserve (inputs ms) = [].
Proof. induction ms as [|[|] ms I]; simpl; congruence. Qed.
Lemma pin_fill s r : complete s r -> Forall2 pin (fill s) r.
Proof.
  intros [E F]. induction E as [|[a|] x t r K E I]; simpl; constructor;
    simpl in *; apply andb_true_iff in F; unfold keeps in *; intuition congruence.
Qed.
Lemma code_fill f s : rename f (fill s) = fill (code f s).
Proof. induction s as [|[a|] s I]; simpl in *; auto; f_equal; exact I. Qed.
Lemma reserve_fill s : reserve (fill s) = held s.
Proof. induction s as [|[a|] s I]; simpl in *; auto; rewrite I; reflexivity. Qed.
