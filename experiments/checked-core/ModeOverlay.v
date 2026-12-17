(* Fixing some fresh slots is an overlay. A conflict removes the row.
   The proof must commute this operation past copying call results back
   to the caller, including the case where the conflict drops the row. *)
Require Export ModeSound.
Import ListNotations.

Definition compatible (x y:cell) :=
  match x,y with Some a,Some b => a =? b | _,_ => true end.
Definition prefer (x y:cell) := match x with Some _ => x | None => y end.
Fixpoint overlay (s p:frame) : option frame :=
  match s,p with
  | [],[] => Some []
  | x::s,y::p => if compatible x y
                 then option_map (cons (prefer x y)) (overlay s p)
                 else None
  | _,_ => None end.

Lemma overlay_cons x s y p b : overlay (x::s) (y::p) = Some b ->
  exists r, b = prefer x y::r /\ compatible x y = true /\ overlay s p = Some r.
Proof.
  simpl. destruct (compatible x y), (overlay s p) as [r|]; try discriminate.
  intros A. inversion A. exists r. auto.
Qed.
Lemma overlay_ext s p b : overlay s p = Some b -> extends s b.
Proof.
  revert p b. induction s as [|x s IH]; intros [|y p] b H; try discriminate.
  - inversion H; constructor.
  - apply overlay_cons in H as [r [-> [_ A]]].
    constructor; [destruct x; [right|left]; reflexivity|apply (IH p r A)].
Qed.
Lemma overlay_get s p b t : overlay s p = Some b ->
  get b t = prefer (get s t) (get p t).
Proof.
  destruct t; [|reflexivity]. simpl. revert p b i.
  induction s as [|x s IH]; intros [|y p] b i H; try discriminate.
  - inversion H. destruct i; reflexivity.
  - apply overlay_cons in H as [r [-> [_ A]]]. destruct i; simpl; eauto.
Qed.
Lemma overlay_full s p b : full s = true -> overlay s p = Some b -> s = b.
Proof.
  intros F H. apply overlay_ext in H. induction H as [|[x|] y s r E T IH]; auto;
    simpl in F; try discriminate. unfold keeps in E. f_equal; intuition congruence.
Qed.
Lemma overlay_conflict s p r :
  overlay s p = None -> extends s r -> overlay r p = None.
Proof.
  intros A E. revert p A. induction E as [|x y t r K E IH]; intros [|v p] A; auto.
  simpl in *. destruct (compatible x v) eqn:V.
  - destruct (overlay t p) eqn:B; [discriminate|].
    rewrite (IH p B). destruct (compatible y v); reflexivity.
  - destruct K as [-> | ->]; [discriminate|]. rewrite V. reflexivity.
Qed.
Lemma overlay_write s p b t a : overlay s p = Some b ->
  validTerm s t = true -> keeps (get s t) (Some a) ->
  overlay (write s t (Some a)) p =
    if compatible (Some a) (get p t) then Some (write b t (Some a)) else None.
Proof.
  destruct t as [i|v].
  - simpl. revert i p b. induction s as [|x s IH]; intros i [|y p] b H V K;
      try discriminate; apply overlay_cons in H as [r [-> [C E]]].
    destruct i as [|i]; simpl in *.
    + rewrite E. destruct (compatible (Some a) y); reflexivity.
    + rewrite C, (IH i p r E V K).
      destruct (nth i p None) as [v|]; [destruct (a =? v)|]; reflexivity.
  - intros E _ [D|D]; [discriminate|]. inversion D; subst.
    simpl. now rewrite Nat.eqb_refl.
Qed.
Lemma valid_write s ts t a :
  forallb (validTerm (write s t a)) ts = forallb (validTerm s) ts.
Proof.
  induction ts as [|[i|x] ts IH]; simpl; auto. rewrite IH.
  destruct t; simpl; auto. rewrite put_length. reflexivity.
Qed.

Theorem overlay_save ts s p b r :
  overlay s p = Some b -> allowed s ts = true -> complete (load s ts) r ->
  overlay (save s ts r) p = option_map (save b ts) (overlay r (load p ts)).
Proof.
  revert s b r. induction ts as [|t ts IH]; intros s b r E A [X F]; inversion X; subst.
  - exact E.
  - match goal with H:keeps _ _ |- _ => rename H into K end.
    destruct y as [a|]; [|discriminate]. simpl in F.
    unfold allowed in A. apply andb_true_iff in A as [V D].
    apply andb_true_iff in V as [V W].
    destruct (save_step s t ts (Some a) D K) as [N G].
    pose proof (overlay_write s p b t a E V K) as H.
    cbn [save load map overlay]. destruct (compatible (Some a) (get p t)) eqn:C.
    + rewrite IH with (b:=write b t (Some a)).
      * unfold load. match goal with |- context [overlay ?zs (map (get p) ts)] => destruct (overlay zs (map (get p) ts)); reflexivity end.
      * exact H.
      * unfold allowed. rewrite valid_write,N,andb_true_r; exact W.
      * split; auto. rewrite G. assumption.
    + apply overlay_conflict with (s:=write s t (Some a)); auto.
      apply save_ex; auto. rewrite G. assumption.
Qed.

Lemma overlay_compatible s p b t : overlay s p = Some b ->
  compatible (get s t) (get p t) = true.
Proof.
  destruct t as [i|a]; [|simpl; intros; apply Nat.eqb_refl]. revert p b i.
  induction s as [|x s IH]; intros [|y p] b [|i] H; try discriminate; auto;
    apply overlay_cons in H as [r [_ [C A]]]; [exact C|apply (IH p r i A)].
Qed.
Lemma overlay_load s p b ts : overlay s p = Some b ->
  overlay (load s ts) (load p ts) = Some (load b ts).
Proof.
  intro E. induction ts as [|t ts IH]; auto.
  change (overlay (get s t::load s ts) (get p t::load p ts) = Some (get b t::load b ts)).
  cbn [overlay]. rewrite (overlay_compatible s p b t E), IH, (overlay_get s p b t E).
  reflexivity.
Qed.
Lemma valid_overlay s p b t : overlay s p = Some b -> validTerm b t = validTerm s t.
Proof.
  intros E. apply overlay_ext in E. destruct t; simpl; auto.
  assert (length s = length b) by (induction E; simpl; congruence).
  now rewrite H.
Qed.
