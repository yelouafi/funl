(* Numbers matter only through equality. Reserve codes for the literals.
   At each unknown input we try all existing codes and one new code.
   An injective relabelling sends any concrete run to one of these cases. *)
Require Export ModeFrames.
Import ListNotations.

Definition code (f:nat -> nat) (s:frame) := map (option_map f) s.
Definition injection L (f:nat -> nat) :=
  (forall a b, f a = f b -> a = b) /\ (forall a, a < L -> f a = a).
Definition retains n (f g:nat -> nat) := forall a, f a < n -> g a = f a.
Definition later L n f m g := n <= m /\ injection L g /\ retains n f g.
Lemma this_world L n f : injection L f -> later L n f n f.
Proof. unfold later,retains; auto. Qed.
Lemma later_trans L n f m g p h :
  later L n f m g -> later L m g p h -> later L n f p h.
Proof.
  intros [N [G R]] [M [H S]]. split; [lia|]. split; auto.
  intros a B. rewrite S; rewrite R by auto; lia.
Qed.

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
Lemma allocate L n f a : L <= n -> injection L f ->
  exists g, later L n f (S n) g /\ g a <= n.
Proof.
  intros N F. destruct (le_dec (f a) n).
  - exists f. unfold later, retains. intuition lia.
  - exists (fun b => swap (f a) n (f b)).
    destruct F as [I K]. split.
    + split; [lia|]. split.
      * split.
        -- intros x y E. apply I. apply (f_equal (swap (f a) n)) in E.
           now rewrite !undo in E.
        -- intros x H. rewrite (K x) by auto. unfold swap.
           rewrite (proj2 (Nat.eqb_neq x (f a)) ltac:(lia)), (proj2 (Nat.eqb_neq x n) ltac:(lia)). auto.
      * intros x H. unfold swap. rewrite (proj2 (Nat.eqb_neq (f x) (f a)) ltac:(lia)), (proj2 (Nat.eqb_neq (f x) n) ltac:(lia)). auto.
    + unfold swap. rewrite Nat.eqb_refl. lia.
Qed.
Definition sizeCell (x:cell) := match x with Some n => S n | None => 0 end.
Fixpoint limit (s:frame) := match s with
  | [] => 0 | x::xs => Nat.max (sizeCell x) (limit xs) end.
Lemma retains_one n f g a : retains n f g -> sizeCell (option_map f a) <= n ->
  option_map g a = option_map f a.
Proof. destruct a; simpl; auto. Qed.
Lemma retains_frame n f g s : retains n f g -> limit (code f s) <= n ->
  code g s = code f s.
Proof.
  intros R. induction s; simpl; auto. intros A.
  f_equal; [eapply retains_one; eauto; lia|apply IHs; lia].
Qed.

(* Some a keeps a known entry (including an unbound slot).
   None requests an arbitrary ground number. *)
Definition pattern := list (option cell).
Definition pin (p:option cell) (a:cell) :=
  match p with Some x => x = a | None => present a = true end.
Definition rename (f:nat -> nat) (ps:pattern) := map (option_map (option_map f)) ps.
Fixpoint reserve (ps:pattern) :=
  match ps with
  | [] => 0
  | p::ps => Nat.max (match p with Some a => sizeCell a | None => 0 end) (reserve ps)
  end.
Definition consumer := nat -> frame -> result.
(* The checker folds by hull. An optional diagnostic view collects
   the same cases, including the input responsible for a bad count. *)
Fixpoint visit {A:Type} (branch:list nat -> (nat -> A) -> A)
    (ps:pattern) n (k:nat -> frame -> A) : A :=
  match ps with
  | [] => k n []
  | Some a::qs => visit branch qs n (fun m r => k m (a::r))
  | None::qs => branch (seq 0 (S n)) (fun x =>
       visit branch qs (S n) (fun m r => k m (Some x::r)))
  end.

Definition enumerate := visit (@choose nat).

Lemma visit_cases op (Q:result -> Prop)
    (join:forall a b, Q a \/ Q b -> Q (op a b))
    L ps s : Forall2 pin ps s ->
  forall n f (k:consumer), L <= n -> injection L f ->
  reserve (rename f ps) <= n ->
  (forall m g, later L n f m g -> Q (k m (code g s))) ->
  Q (visit (@foldCases op nat) (rename f ps) n k).
Proof.
  intros H. induction H as [|p a ps s A E IH]; intros n f k B F W K.
  - apply (K n f), this_world; auto.
  - destruct p as [b|]; simpl in A; simpl in W.
    + subst b. simpl. eapply IH; [exact B|exact F|lia|].
      intros m g J. specialize (K m g J). simpl in K.
      rewrite (retains_one n f g a) in K by (try apply J; lia). exact K.
    + destruct a as [a|]; [|discriminate].
      destruct (allocate L n f a B F) as [g [D V]].
      cbn [rename map option_map visit]. apply fold_cases with (x:=g a); [apply join|apply in_seq; lia|].
      assert (R:rename g ps = rename f ps).
      { clear IH E K. destruct D as [_ [_ R]]. induction ps as [|[u|] ps I]; simpl; auto.
        all: simpl in W; f_equal; try (apply I; lia).
        f_equal. apply (retains_one n f g u); auto; lia. }
      unfold rename in R. rewrite <- R. eapply IH; [lia|apply D|unfold rename in *; rewrite R;lia|].
      intros m h J. specialize (K m h (later_trans _ _ _ _ _ _ _ D J)).
      simpl in K. rewrite (proj2 (proj2 J) a) in K by lia. exact K.
Qed.

Definition enumerate_cases := visit_cases hull.
Definition inputs ms : pattern := map (fun b:bool => if b then None else Some None) ms.
Definition fill (s:frame) : pattern :=
  map (fun a => if present a then Some a else None) s.
Lemma pin_inputs s : Forall2 pin (inputs (mode s)) s.
Proof. induction s as [|[a|] s I]; constructor; auto; reflexivity. Qed.
Lemma static_inputs f ms : rename f (inputs ms) = inputs ms.
Proof. induction ms as [|[|] ms I]; simpl; congruence. Qed.
Lemma empty_inputs ms : reserve (inputs ms) = 0.
Proof. induction ms as [|[|] ms I]; simpl; congruence. Qed.
Lemma pin_fill s r : complete s r -> Forall2 pin (fill s) r.
Proof.
  intros [E F]. induction E as [|[a|] x t r K E I]; simpl; constructor;
    simpl in *; apply andb_true_iff in F; unfold keeps in *; intuition congruence.
Qed.
Lemma code_fill f s : rename f (fill s) = fill (code f s).
Proof. induction s as [|[a|] s I]; simpl in *; auto; f_equal; exact I. Qed.
Lemma reserve_fill s : reserve (fill s) = limit s.
Proof. induction s as [|[a|] s I]; simpl in *; auto; rewrite I; reflexivity. Qed.
