(* Bounds apply to complete finite traces. Every successful approximation
   also excludes faults. Alternatives add, cases take a hull. *)
Require Export ModeCore.
Import ListNotations.

Inductive result := Bounds (lo:nat) (hi:option nat) | Problem (e:issue).
Definition exact n := Bounds n (Some n).
Definition priority e :=
  match e with
  | Inconclusive => 0 | Outside => 1 | MissingMode => 2 | Aliased => 3
  | FreshLink => 4 | CountViolation => 5 | OpenReturn => 6
  | WrongShape => 7 | BadRead => 8 end.
Definition worst e f := if priority e <? priority f then f else e.
Definition both op a b :=
  match a,b with
  | Bounds l u, Bounds m v => op l u m v
  | Problem e, Problem f => Problem (worst e f)
  | Problem e,_ | _,Problem e => Problem e
  end.
Definition onUpper (op:nat -> nat -> nat) u v :=
  match u,v with Some n,Some m => Some (op n m) | _,_ => None end.
Definition plus := both (fun l u m v => Bounds (l+m) (onUpper Nat.add u v)).
Definition hull := both (fun l u m v => Bounds (Nat.min l m) (onUpper Nat.max u v)).
Definition product u v :=
  match u,v with
  | Some 0,_ | _,Some 0 => Some 0
  | _,_ => onUpper Nat.mul u v end.
Definition scale l u b :=
  match u with
  | Some 0 => exact 0
  | _ => match b with
    | Problem e => Problem e
    | Bounds m v => Bounds (l*m) (product u v) end
  end.
Definition within (u:option nat) n := match u with Some m => n <= m | None => True end.
Definition clean (P:frame -> Prop) (a:answer) :=
  match a with Give s => P s | Fault _ => False end.
Definition covers (P:frame -> Prop) b (t:trace) :=
  match b with
  | Bounds l u => Forall (clean P) t /\ l <= length t /\ within u (length t)
  | Problem _ => True
  end.
Definition safe := covers (fun _ => True).
Definition upto (u v:option nat) :=
  match u,v with _,None => true | None,Some _ => false | Some a,Some b => a <=? b end.
Definition below u n := match u with Some k => k <? n | None => false end.
Definition assess c b :=
  match b with
  | Problem e => Problem e
  | Bounds l u =>
      if (lower c <=? l) && upto u (upper c) then exact 0
      else if below u (lower c) || below (upper c) l then Problem CountViolation
      else Problem Inconclusive
  end.
Definition ok b := match b with Bounds _ _ => true | _ => false end.

Lemma pass c b P t : ok (assess c b) = true -> covers P b t ->
  covers P (Bounds (lower c) (upper c)) t.
Proof.
  destruct b as [l u|e]; simpl; try discriminate.
  destruct ((lower c <=? l) && upto u (upper c)) eqn:H.
  - apply andb_true_iff in H as [L U]. apply Nat.leb_le in L.
    intros _ [A [B C]]. split; auto. split; [lia|].
    destruct u, (upper c); simpl in *; try discriminate; auto.
    apply Nat.leb_le in U. lia.
  - destruct (_ || _); discriminate.
Qed.
Lemma empty_exact P : covers P (exact 0) [].
Proof. repeat split; constructor. Qed.
Lemma singleton_exact (P:frame -> Prop) s : P s -> covers P (exact 1) (unit s).
Proof. intro H. repeat split; try constructor. exact H. constructor. Qed.
Lemma plus_sound P a b t r :
  covers P a t -> covers P b r -> covers P (plus a b) (t++r).
Proof.
  destruct a as [l u|], b as [m v|]; simpl; auto.
  intros [A [B C]] [D [E F]]. rewrite app_length, Forall_app.
  destruct u,v; simpl in *; intuition lia.
Qed.
Lemma hull_sound P a b t :
  covers P a t \/ covers P b t -> covers P (hull a b) t.
Proof.
  destruct a as [l u|], b as [m v|]; simpl; auto.
  destruct u,v; simpl in *; intuition lia.
Qed.
Definition choose {X} (xs:list X) (f:X -> result) :=
  match xs with
  | [] => Problem Outside
  | x::tail => fold_right (fun y r => hull (f y) r) (f x) tail
  end.
Lemma choose_cases X (xs:list X) f x (Q:result -> Prop) :
  (forall a b, Q a \/ Q b -> Q (hull a b)) ->
  In x xs -> Q (f x) -> Q (choose xs f).
Proof.
  intro J. destruct xs as [|a xs]; [contradiction|]. unfold choose. induction xs as [|b xs I].
  - intros [->|[]]; auto.
  - intros [E|[E|E]] H; apply J.
    + right. apply I; auto. left; auto.
    + left. congruence.
    + right. apply I; auto. right; auto.
Qed.
Lemma bind_assoc t f g :
  bind (bind t f) g = bind t (fun s => bind (f s) g).
Proof.
  induction t as [|[s|e] t IH]; unfold bind in *; simpl; auto.
  - rewrite flat_map_app, IH. reflexivity.
  - rewrite IH. reflexivity.
Qed.
Lemma bounded_repeat P t k m v :
  Forall (clean P) t ->
  (forall s, P s -> safe (Bounds m v) (k s)) ->
  Forall (clean (fun _ => True)) (bind t k) /\
  length t*m <= length (bind t k) /\
  (forall n, v = Some n -> length (bind t k) <= length t*n).
Proof.
  intros H K. induction H as [|[s|e] t H T [A [B C]]]; try contradiction.
  - simpl. repeat split; auto.
  - destruct (K s H) as [D [E F]].
    change (bind (Give s::t) k) with (k s ++ bind t k).
    rewrite Forall_app, app_length. split; auto.
    split; simpl; [lia|]. intros n ->. specialize (C n eq_refl).
    unfold within in F. lia.
Qed.
Lemma scale_sound P l u t k b :
  covers P (Bounds l u) t -> (forall s, P s -> safe b (k s)) ->
  safe (scale l u b) (bind t k).
Proof.
  intros [A [B C]] K.
  destruct (Nat.eq_dec (length t) 0) as [E|E].
  - apply length_zero_iff_nil in E. subst. simpl in B.
    destruct u as [[|n]|], b as [m v|]; simpl; auto;
      try (destruct v as [[|v]|]); simpl; repeat split; try constructor; nia.
  - assert (u <> Some 0) by (intros ->; simpl in C; lia).
    destruct b as [m v|].
    + destruct (bounded_repeat P t k m v A K) as [Safe [L U]].
      destruct u as [[|n]|],v as [[|p]|]; simpl in *; try contradiction;
      split; auto; split; try exact I; try nia.
      all: first [specialize (U 0 eq_refl) | specialize (U (S p) eq_refl)]; nia.
    + destruct u as [[|n]|]; try contradiction; exact I.
Qed.
