Require Export ModeCounts.
Import ListNotations.

Definition keeps (x y:cell) := x = None \/ x = y.
Definition extends := Forall2 keeps.
Definition complete s r := extends s r /\ full r = true.
Definition stable s t := forall r, In (Give r) t -> extends s r.
Lemma ex_id s : extends s s.
Proof. induction s; constructor; auto. right; auto. Qed.
Lemma ex_trans s r t : extends s r -> extends r t -> extends s t.
Proof.
  intros A. revert t. induction A; intros t Ht; inversion Ht; subst; constructor; auto.
  unfold keeps in *. intuition congruence.
  apply IHA,H4.
Qed.
Lemma get_ex s r t : extends s r -> keeps (get s t) (get r t).
Proof.
  destruct t; [|right; reflexivity]. simpl. intros A. revert i.
  induction A; intros [|i]; simpl; auto; left; reflexivity.
Qed.
Lemma write_ex s t a : keeps (get s t) a -> extends s (write s t a).
Proof.
  destruct t; simpl; [|apply (fun _ => ex_id _)].
  revert i. induction s as [|b s I]; intros [|i] H; simpl in *; constructor; auto using ex_id.
  apply ex_id. right; auto. apply I,H.
Qed.
Lemma nth_put_same s i a : i < length s -> nth i (put i a s) None = a.
Proof. revert i; induction s; intros [|i] E; simpl in *; try lia; auto. apply IHs; lia. Qed.
Lemma nth_put_other s i j a : i <> j -> nth i (put j a s) None = nth i s None.
Proof. revert i j; induction s; intros [|i] [|j] E; simpl; auto; congruence. Qed.
Lemma put_length s i a : length (put i a s) = length s.
Proof. revert i; induction s; intros [|i]; simpl; auto. Qed.
Lemma put_id s i : put i (nth i s None) s = s.
Proof. revert i; induction s; intros [|i]; simpl; auto. rewrite IHs. reflexivity. Qed.
Lemma write_id s t : write s t (get s t) = s.
Proof. destruct t; simpl; auto using put_id. Qed.

Lemma save_step s t ts a : distinct (outputs s (t::ts)) = true ->
  keeps (get s t) a ->
  distinct (outputs (write s t a) ts) = true /\
  load (write s t a) ts = load s ts.
Proof.
  intros D K.
    destruct (get s t) as [v|] eqn:V.
    + assert (Y : get s t = a) by (rewrite V; destruct K; congruence).
      rewrite <- Y,write_id. split; [|reflexivity].
      destruct t; simpl in D; auto. unfold outputs in *. simpl in V. rewrite V in D. exact D.
    + destruct t; [|discriminate].
      unfold outputs in D. simpl in V,D. rewrite V in D. simpl in D.
      apply andb_true_iff in D as [N D]. apply negb_true_iff in N.
      assert (G:forall u, In u ts -> get (put i a s) u = get s u).
      { intros [j|n] H; simpl; auto. apply nth_put_other. intros ->.
        assert (P:existsb (Nat.eqb i) (outputs s ts) = true).
        { apply existsb_exists. exists i. split; [|apply Nat.eqb_refl].
          apply in_flat_map. exists (Slot i). split; auto. simpl. rewrite V. simpl; auto. }
        unfold outputs in P; congruence. }
      split.
      * unfold outputs. rewrite <- D. apply f_equal. rewrite !flat_map_concat_map; f_equal; apply map_ext_in.
        intros u H. rewrite G by assumption. reflexivity.
      * unfold load. apply map_ext_in; exact G.
Qed.

Lemma save_ex s ts r : distinct (outputs s ts) = true ->
  extends (load s ts) r -> extends s (save s ts r).
Proof.
  revert s r. induction ts as [|t ts I]; intros s r D E; inversion E; subst.
  - apply ex_id.
  - simpl. match goal with H:keeps _ _ |- _ => rename H into K end.
    apply ex_trans with (r:=write s t y); [apply write_ex,K|].
    destruct (save_step s t ts y D K) as [N G].
    apply I; auto. rewrite G. assumption.
Qed.

Lemma bind_stable s t k : stable s t ->
  (forall r, stable r (k r)) -> stable s (bind t k).
Proof.
  intros A B r H. apply in_flat_map in H as [[u|e] [I J]].
  - eapply ex_trans; [apply A,I|apply B,J].
  - simpl in J. intuition discriminate.
Qed.
Lemma primitive_stable s x y : stable s (equate s x y).
Proof.
  unfold equate. destruct (_ && _); [|intros r [H|[]]; discriminate].
  destruct (get s x) eqn:X, (get s y) eqn:Y;
    destruct x,y; try destruct (_ =? _); intros r H; simpl in H; try contradiction;
    destruct H as [H|[]]; inversion H; subst; auto using ex_id;
    try (apply (write_ex s (Slot _)); simpl; left; assumption).
Qed.
Lemma run_stable f (F:forall id s, stable s (f id s)) g s :
  stable s (run f g s).
Proof.
  revert s. induction g; intros s; cbn [run].
  - intros r [H|[]]. inversion H; apply ex_id.
  - intros r [].
  - apply primitive_stable.
  - unfold readSlot. destruct (present _); intros r [H|[]]; inversion H; apply ex_id.
  - intros r H. apply in_app_or in H. destruct H; [apply IHg1|apply IHg2]; auto.
  - apply bind_stable; auto.
  - intros r H. apply in_flat_map in H as [[u|e] [A [B|[]]]]; inversion B; subst.
    specialize (IHg _ _ A). inversion IHg. assumption.
  - unfold invoke,allowed. destruct (_ && _) eqn:A; [|intros r [H|[]]; discriminate].
    apply andb_true_iff in A as [_ D]. intros r H.
    apply in_flat_map in H as [[u|e] [B [C|[]]]]; inversion C; subst.
    apply save_ex; auto. eapply F,B.
  - intros r [H|[]]; discriminate.
Qed.
Lemma finish_stable s t : stable s t -> forall r,
  In (Give r) (bind t finish) -> complete s r.
Proof.
  intros H r I. apply in_flat_map in I as [[u|e] [A B]]; simpl in B.
  - unfold finish in B. destruct (full u) eqn:F; destruct B as [B|[]]; inversion B; subst.
    split; auto.
  - intuition discriminate.
Qed.
Lemma monitored_stable ds : forall id s, stable s (monitored ds id s).
Proof.
  induction ds as [|d ds I]; intros [|i] s; cbn [monitored]; try apply I;
    try (intros r [H|[]]; discriminate).
  unfold execute. destruct (lookup _ _); [|intros r [H|[]]; discriminate].
  intros r H. eapply (finish_stable s _ (run_stable _ I _ _) r) in H. exact (proj1 H).
Qed.
