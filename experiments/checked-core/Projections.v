(* Recover the earlier counts by forgetting order and argument identity.
   A shared call table is irrelevant on the old fragment. *)
Require Import Core Relational ShapeCounts.
From Coq Require Import List Bool Arith.
Import ListNotations.

Fixpoint settled a : Prop :=
  match a with
  | Ended | Faulted => True
  | Yield _ r => settled r
  | Paused | Unknown => False
  end.
Lemma settled_choice a b : settled a -> settled b -> settled (choice a b).
Proof. induction a; simpl; auto. Qed.
Lemma settled_sequence a k :
  settled a -> (forall t, settled (k t)) -> settled (sequence a k).
Proof. induction a; simpl; auto using settled_choice. Qed.
Lemma settled_gather a : settled a -> settled (gather a).
Proof. induction a; simpl; auto. destruct (numeric t); simpl; auto. Qed.
Lemma settled_check a : settled a -> settled (exactlyOne a).
Proof. destruct a; simpl; auto. destruct a; simpl; auto. Qed.

Lemma supported_settled e : supported e = true ->
  forall calls ctx t, settled (analyze calls e ctx t).
Proof.
  induction e; cbn [supported]; intros H calls ctx u; try discriminate;
    try apply andb_true_iff in H as [A B]; cbn [analyze];
    try solve [simpl; auto using settled_choice, settled_sequence, settled_check, settled_gather].
  - destruct v; exact I.
  - destruct u; exact I.
  - destruct u; exact I.
  - destruct (nth_error ctx index); exact I.
  - destruct (nth_error ctx index) as [[]|],u; exact I.
  - destruct (nth_error ctx index) as [[]|],u; exact I.
Qed.

Definition kindTag t := if numeric t then Numeric else Tupled.
Fixpoint forgetOrder a : result :=
  match a with
  | Ended => noneGiven
  | Yield t r => combineCounts (giveOne (kindTag t)) (forgetOrder r)
  | _ => None
  end.

Lemma forget_models n a s : models n a s -> settled a -> forgetOrder a = observe s.
Proof.
  intro H. induction H; simpl; try tauto.
  intro S. rewrite IHmodels by exact S. destruct t,v; simpl in *; tauto.
Qed.

(* Any input tag and context, including aliases of Entry and constants. *)
Definition exampleValue t :=
  match t with Constant k => Num k | PlainTuple => Tup [] | _ => Num 0 end.
Lemma example_tracks t : tracks 0 t (exampleValue t).
Proof. destruct t; constructor. Qed.
Lemma example_kinds ctx : map kindOf (map exampleValue ctx) = map kindTag ctx.
Proof. induction ctx as [|t ctx IH]; [reflexivity|]. destruct t; cbn [map]; rewrite IH; reflexivity. Qed.

Lemma supported_constant e : supported e = true ->
  forall calls calls' ctx t, analyze calls e ctx t = analyze calls' e ctx t.
Proof.
  induction e; intros H calls calls' ctx u; cbn [supported] in H; try discriminate;
    cbn [analyze]; try reflexivity; try apply andb_true_iff in H as [A B];
    try solve [now rewrite (IHe H calls calls')].
  - now rewrite (IHe1 A calls calls'), (IHe2 B calls calls').
  - rewrite (IHe1 A calls calls'). induction (analyze calls' e1 ctx u) as [| | | |v r IH];
      simpl; auto. now rewrite (IHe2 B calls calls'), IH.
  - rewrite (IHe1 A calls calls'). induction (analyze calls' e1 ctx u) as [| | | |v r IH];
      simpl; auto. now rewrite (IHe2 B calls calls'), IH.
Qed.

Theorem profile_projection e : supported e = true ->
  forall calls ctx t,
  forgetOrder (analyze calls e ctx t) = profile e (map kindTag ctx) (kindTag t).
Proof.
  intros S calls ctx t. rewrite (supported_constant _ S calls (fun _ => Paused)).
  assert (C : consistent 0 (fun _ => Paused) (fun _ => Cut)) by (intros u v H; constructor).
  assert (V : Forall2 (tracks 0) ctx (map exampleValue ctx)).
  { induction ctx; simpl; constructor; auto using example_tracks. }
  rewrite (forget_models _ _ _ (analyze_sound _ _ _ C e _ _ _ _ V (example_tracks t))
    (supported_settled _ S _ _ _)), (profile_exact _ S), example_kinds.
  destruct t; reflexivity.
Qed.

Lemma settled_within a : settled a ->
  within a = Some (satisfies signature (forgetOrder a)).
Proof.
  destruct a as [| | | |t [| | | |u r]]; simpl; try contradiction; try reflexivity.
  - destruct t; reflexivity.
  - destruct (forgetOrder r) as [[i j]|]; [|destruct t,u; reflexivity].
    destruct t,u; unfold satisfies, signature, subcount, optional, cardinal; simpl;
      rewrite ?Nat.add_succ_r; reflexivity.
Qed.

Lemma every_same b : everyReply (fun _ => Some b) = Some b.
Proof. destruct b; reflexivity. Qed.
Theorem verdict_projection k e : supported e = true ->
  openCheck k e = verdict Number signature [] e.
Proof.
  intro S. unfold verdict, openCheck. rewrite S. cbn [checkKinds].
  rewrite <- every_same. apply every_ext. intro a.
  rewrite <- every_same. apply every_ext. intro b.
  rewrite settled_within by now apply supported_settled.
  rewrite profile_projection by exact S. reflexivity.
Qed.

Print Assumptions profile_projection.
Print Assumptions verdict_projection.
