(* What holds of every run on values. *)
Require Export Run.

Lemma bind_good {A B} (m:out A) (f:A -> out B) b : bind m f = Good b -> exists a, m = Good a /\ f a = Good b.
Proof. destruct m; simpl; [eauto|discriminate]. Qed.
Lemma bind_halt {A B} (m:out A) (f:A -> out B) h : bind m f = Halt h -> m = Halt h \/ exists a, m = Good a /\ f a = Halt h.
Proof. destruct m; simpl; intros H; [right; eauto|left; congruence]. Qed.
Lemma each_good {A B} (f:A -> out (list B)) xs : forall ys, each f xs = Good ys ->
  forall y, In y ys <-> exists x zs, In x xs /\ f x = Good zs /\ In y zs.
Proof.
  induction xs as [|x xs IH]; intros ys H; simpl in H.
  - injection H as <-. split; [intros []|intros (x&?&[]&_)].
  - apply bind_good in H as (a&A1&H). apply bind_good in H as (b&B1&H). injection H as <-.
    intros y. rewrite in_app_iff,(IH _ B1). split.
    + intros [I|(x'&zs&I&E&J)]; [exists x,a|exists x',zs]; simpl; auto.
    + intros (x'&zs&[<-|I]&E&J); [left; congruence|right; eauto].
Qed.
Lemma each_halt {A B} (f:A -> out (list B)) xs h : each f xs = Halt h -> exists x, In x xs /\ f x = Halt h.
Proof.
  induction xs as [|x xs IH]; simpl; [discriminate|]. intros H.
  apply bind_halt in H as [H|(a&_&H)]; [eauto|]. apply bind_halt in H as [H|(b&_&H)]; [|discriminate].
  destruct (IH H) as (y&I&E); eauto.
Qed.
Lemma each_all {A B} (f:A -> out (list B)) xs ys x : each f xs = Good ys -> In x xs -> exists zs, f x = Good zs /\ incl zs ys.
Proof.
  revert ys; induction xs as [|a xs IH]; intros ys H; [intros []|]. simpl in H.
  apply bind_good in H as (z&Z1&H). apply bind_good in H as (b&B1&H). injection H as <-.
  intros [<-|I].
  - exists z; split; auto. apply incl_appl,incl_refl.
  - destruct (IH _ B1 I) as (zs&E&J). exists zs; split; auto. now apply incl_appr.
Qed.
Lemma each_ext {A B} (f g:A -> out (list B)) xs : (forall x, In x xs -> f x = g x) -> each f xs = each g xs.
Proof.
  induction xs as [|x xs IH]; intros H; simpl; auto. rewrite (H x) by now left.
  rewrite IH; auto. intros; apply H; now right.
Qed.

Notation vstate := (state val).
(* A step of a run keeps what is known, the mark and the floor. *)
Definition extends (s t:vstate) :=
  (forall i v, slots s i = Some v -> slots t i = Some v) /\ deep t = deep s /\ tick s <= tick t.
Lemma extends_refl s : extends s s. Proof. repeat split; auto. Qed.
Lemma extends_trans s t u : extends s t -> extends t u -> extends s u.
Proof. intros (A&B&C) (D&E&F); repeat split; auto; [congruence|lia]. Qed.
Definition keeps (f:vstate -> out (list vstate)) := forall s ts, f s = Good ts -> forall t, In t ts -> extends s t.

Lemma set_keeps s i v ts : set_val s i v = Good ts -> forall t, In t ts -> forall j w, s j = Some w -> t j = Some w.
Proof.
  unfold set_val. destruct (s i) eqn:E; intros [= <-] t I j w J.
  - destruct (val_eqb _ _); [destruct I as [<-|[]]; auto|destruct I].
  - destruct I as [<-|[]]. unfold write. destruct (Nat.eqb_spec i j); [congruence|auto].
Qed.
Lemma set_all_keeps ids : forall s vs ts, set_all set_val s ids vs = Good ts ->
  forall t, In t ts -> forall j w, s j = Some w -> t j = Some w.
Proof.
  induction ids as [|i ids IH]; intros s vs ts H t I j w J; [injection H as <-; destruct I as [<-|[]]; auto|].
  destruct vs; [injection H as <-; destruct I as [<-|[]]; auto|]. simpl in H.
  apply bind_good in H as (us&U&H). apply (each_good _ _ _ H) in I as (u&zs&I&Z1&K).
  eapply IH; eauto using set_keeps.
Qed.
Lemma enact_keeps e s ts : enact_val e s = Good ts -> forall t, In t ts -> forall j w, s j = Some w -> t j = Some w.
Proof.
  intros H t I j w J. destruct e; simpl in H.
  all: repeat match type of H with
    | (match ?x with _ => _ end) = _ => destruct x eqn:?; try discriminate end.
  all: first [eapply set_keeps; eassumption | eapply set_all_keeps; eassumption
             | injection H as <-; match type of I with context [if ?b then _ else _] => destruct b | _ => idtac end;
               simpl in I; intuition subst; auto].
Qed.
Lemma settle_keeps n : keeps (settle enact_val n).
Proof.
  induction n; intros s ts H t I; simpl in H; [injection H as <-; destruct I as [<-|[]]; apply extends_refl|].
  destruct (pick _ _ _) as [[e rest]|]; [|injection H as <-; destruct I as [<-|[]]; apply extends_refl].
  apply bind_good in H as (us&U&H). apply (each_good _ _ _ H) in I as (u&zs&I&Z1&K).
  specialize (IHn _ _ Z1 _ K). eapply extends_trans; [|exact IHn].
  repeat split; auto. simpl. intros; eapply enact_keeps; eauto.
Qed.
Lemma wake_keeps : keeps (wake enact_val). Proof. intros s; apply settle_keeps. Qed.
Lemma collect_keeps whole xs : keeps (fun s => collect enact_val Tup set_val s whole xs).
Proof.
  intros s ts H t I. unfold collect in H. destruct (free _ _ _); [|discriminate].
  apply bind_good in H as (us&U&H). apply (each_good _ _ _ H) in I as (u&zs&I&Z1&K).
  apply (wake_keeps _ _ Z1) in K. eapply extends_trans; [|exact K]. repeat split; auto. simpl.
  intros; eapply set_keeps; eauto.
Qed.
Lemma save_keeps ids : forall s r j (w:val), s j = Some w -> save s ids r j = Some w.
Proof.
  induction ids as [|i ids IH]; intros s [|[v|] r] j w J; simpl; auto. apply IH.
  unfold known. destruct (s i) eqn:E; auto. unfold write. destruct (Nat.eqb_spec i j); [congruence|auto].
Qed.

Section Calls.
Variable call : bool -> nat -> target -> row val -> out (list (row val)).
Lemma ask_keeps who args : keeps (ask enact_val call who args).
Proof.
  intros s ts H t I. unfold ask in H. destruct (callable _ _ _); [|discriminate].
  apply bind_good in H as (rows&_&H). apply (each_good _ _ _ H) in I as (r&zs&_&Z1&K).
  apply (wake_keeps _ _ Z1) in K. eapply extends_trans; [|exact K]. repeat split; simpl; auto. intros; now apply save_keeps.
Qed.
Lemma rounds_keeps body m item whole : keeps body -> forall cs done, keeps (rounds enact_val Tup set_val body m item whole cs done).
Proof.
  intros B cs; induction cs as [|c cs IH]; intros done s ts H t I; simpl in H.
  - eapply collect_keeps; eauto.
  - apply bind_good in H as (us&U&H). apply (each_good _ _ _ H) in I as (u&zs&I&Z1&K).
    destruct (settled u); [|discriminate]. destruct (slots u item); [|discriminate].
    destruct (B _ _ U _ I) as (F&D&T). simpl in F,D,T.
    apply (IH _ _ _ Z1) in K.
    eapply extends_trans; [|exact K]. repeat split; simpl; auto.
    intros i w W. unfold over. destruct (i <? m) eqn:L; auto. apply F. unfold over. now rewrite L.
Qed.
Lemma interp_keeps g : keeps (interp enact_val call Tup set_val g).
Proof.
  induction g; intros s ts H t I; simpl in H.
  - injection H as <-. destruct I as [<-|[]]. apply extends_refl.
  - injection H as <-. destruct I.
  - apply (wake_keeps _ _ H) in I. exact I.
  - apply bind_good in H as (xs&A&H). apply bind_good in H as (ys&B&H). injection H as <-.
    apply in_app_iff in I as [I|I]; eauto.
  - apply bind_good in H as (us&A&H). apply (each_good _ _ _ H) in I as (u&zs&I&Z1&K).
    eapply extends_trans; eauto.
  - eapply ask_keeps; eauto.
  - apply bind_good in H as (us&A&H). destruct us as [|u us]; [eauto|].
    destruct (settled u); [|discriminate]. destruct (IHg1 _ _ A u (or_introl eq_refl)) as (F&_&_).
    destruct (IHg2 _ _ H _ I) as (F'&D&T). repeat split; auto.
    intros i v J. apply F'. exact (F i v J).
  - apply bind_good in H as (us&A&H). destruct us as [|u [|? ?]]; [destruct may_fail; [|discriminate]| |discriminate].
    + injection H as <-. destruct I.
    + destruct (settled u); [|discriminate]. injection H as <-. destruct I as [<-|[]].
      destruct (IHg _ _ A u (or_introl eq_refl)) as (F&_&_). repeat split; auto.
  - apply bind_good in H as (us&A&H). apply bind_good in H as (vs&V&H). eapply collect_keeps; eauto.
  - destruct (settled s); [|discriminate]. apply bind_good in H as (us&A&H).
    destruct (forallb settled us); [|discriminate]. eapply rounds_keeps; eauto.
Qed.
End Calls.

(* The rows of a call repeat its known arguments. *)
Lemma invoke_rows call g d xs rows : invoke enact_val call Tup set_val g d xs = Good rows ->
  Forall (fun r => length r = length xs /\ Forall (fun x => known (fun _:nat => x) 0 = true) r /\
                   forall i v, nth i xs None = Some v -> nth i r None = Some v) rows.
Proof.
  intros H. unfold invoke in H. apply bind_good in H as (us&A&H). apply Forall_forall. intros r I.
  apply (each_good _ _ _ H) in I as (u&zs&I&Z1&K). apply bind_good in Z1 as (r'&L&Z1). injection Z1 as <-.
  destruct K as [<-|[]]. unfold leave in L. destruct (settled u && _) eqn:E; [|discriminate]. injection L as <-.
  apply andb_true_iff in E as [_ E]. rewrite forallb_forall in E. unfold load. rewrite map_length,seq_length.
  repeat split; auto.
  - apply Forall_forall. intros x X. apply in_map_iff in X as (i&<-&X). exact (E _ X).
  - intros i v N. destruct (Nat.lt_ge_cases i (length xs)) as [L|L]; [|rewrite nth_overflow in N; [discriminate|auto]].
    rewrite (nth_indep _ None (slots u 0)) by now rewrite map_length,seq_length.
    rewrite map_nth,seq_nth by auto. destruct (interp_keeps _ _ _ _ A _ I) as (F&_&_). now apply F.
Qed.
