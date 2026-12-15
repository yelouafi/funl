(* Decide equality of circuits on ALL four-row tables. Separate the
   finitely many tags from the eight arbitrary natural endpoints. *)
Require Import Sizes CheckedCore ClassCircuit FiniteObservation CountObservation.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Inductive tag := Bad | Quiet | Answers (c : category) (bounded : bool).
Definition tags := [Quiet;Bad] ++
  flat_map (fun c => [Answers c true; Answers c false])
    [Exact Zero;Exact Pos;Exact Empty;Exact Cons;Group Number;Group Tuple;Group Any].
Lemma all_tags : forall t, In t tags.
Proof. intros [| |[[| | |]|[| |]] []]; vm_compute; intuition. Qed.

Definition entryAt t x w :=
  match t with
  | Bad => Unproved
  | Quiet => Silent
  | Answers c b => Stream c (B (readNat (x,true) w) (if b then Some (readNat (x,false) w) else None))
  end.
Definition consumer (t : four tag) w := tabulate (fun x => entryAt (atRow t x) x w).
Definition label p :=
  match p with
  | Unproved => Bad | Silent => Quiet
  | Stream c b => Answers c (match hi b with Some _ => true | None => false end)
  end.
Definition endpoint p (lower : bool) :=
  match p with
  | Stream _ b => if lower then lo b else match hi b with Some n => n | None => 0 end
  | _ => 0 end.
Lemma consumer_full (k : table) : exists t w, consumer t w = k.
Proof.
  destruct (encode (fun i => endpoint (k (fst i)) (snd i))) as [w H].
  exists (pack (fun a => label (k a))), w.
  apply table_ext. intro a. unfold consumer. rewrite entry, pack_row.
  unfold entryAt. rewrite !H. cbn [fst snd]. destruct (k a) as [| |c [l [h|]]]; reflexivity.
Qed.

(* Each piece has a fixed tag and linear finite endpoints. A piecewise
   result takes a test on such pieces and builds a machine for that test.
   This keeps the splitting proof independent of the final observation. *)
Inductive piece := Failed | NoneOut | Flow (c : category) (l : linear) (h : option linear).
Definition upper h w := option_map (fun r => total r w) h.
Definition valueOf p w :=
  match p with
  | Failed => Unproved | NoneOut => Silent
  | Flow c l h => Stream c (B (total l w) (upper h w))
  end.
Definition pieces (f : word -> effect) :=
  forall P : word -> effect -> Prop,
    (forall p, regular (fun w => P w (valueOf p w))) ->
    regular (fun w => P w (f w)).
Definition simple p : pieces (valueOf p) := fun _ K => K p.
Definition same_piece f p (E : forall w, valueOf p w = f w) : pieces f.
Proof.
  intros P K. refine (change_test _ (K p) _). intro w. now rewrite E.
Defined.
Definition split_choice (l r : linear) f g h (F : pieces f) (G : pieces g)
    (L : forall w, total l w <= total r w -> f w = h w)
    (R : forall w, total r w < total l w -> g w = h w) : pieces h.
Proof.
  intros P K. refine (change_test _ (choose (compare_sums l r) (F P K) (G P K)) _).
  intro w. destruct (le_dec (total l w) (total r w)) as [A|A].
  - rewrite (L _ A). tauto.
  - rewrite (R w ltac:(lia)). tauto.
Defined.

Definition add_piece p r :
  pieces (fun w => together (valueOf p w) (valueOf r w)).
Proof.
  destruct p as [| |c l h], r as [| |d m n];
    try apply (simple Failed); try apply (simple NoneOut);
    try apply (simple (Flow c l h)); try apply (simple (Flow d m n)).
  refine (same_piece _ (Flow (merge c d) (l++m)
    (match h,n with Some a,Some b => Some (a++b) | _,_ => None end)) _).
  intro w. destruct h,n; cbn [valueOf together plus lift2 upper option_map lo hi];
    now rewrite !total_app.
Defined.

Definition high_hull c l a b : pieces (fun w =>
    Stream c (B (total l w) (lift2 Nat.max (upper a w) (upper b w)))).
Proof.
  destruct a as [u|], b as [v|]; try apply (simple (Flow c l None)).
  refine (split_choice u v _ _ _ (simple (Flow c l (Some v))) (simple (Flow c l (Some u))) _ _);
    intros w H; cbn [valueOf upper option_map lift2]; f_equal; f_equal; f_equal; lia.
Defined.
Definition hull_piece c l a m b : pieces (fun w =>
    Stream c (hull (B (total l w) (upper a w)) (B (total m w) (upper b w)))).
Proof.
  refine (split_choice l m _ _ _ (high_hull c l a b) (high_hull c m a b) _ _);
    intros w H; unfold hull; cbn [lo hi]; f_equal; f_equal; lia.
Defined.
Definition branch_piece p r :
  pieces (fun w => either (valueOf p w) (valueOf r w)).
Proof.
  destruct p as [| |c l h], r as [| |d m n];
    try apply (simple Failed); try apply (simple NoneOut).
  - apply (hull_piece d [] (Some []) m n).
  - apply (hull_piece c l h [] (Some [])).
  - apply (hull_piece (merge c d) l h m n).
Defined.

Fixpoint copies n (l : linear) := match n with 0 => [] | S m => l ++ copies m l end.
Lemma copies_count n l w : total (copies n l) w = n * total l w.
Proof. induction n; cbn [copies Nat.mul]; [reflexivity|now rewrite total_app, IHn]. Qed.
Definition high_product c l a b : pieces (fun w =>
    Stream c (B (total l w) (upperProduct a (upper b w)))).
Proof.
  destruct a as [u|], b as [v|].
  - refine (same_piece _ (Flow c l (Some (copies u v))) _).
    intro w. cbn [valueOf upper option_map upperProduct]. rewrite copies_count. destruct u; reflexivity.
  - destruct u; [apply (simple (Flow c l (Some [])))|apply (simple (Flow c l None))].
  - (* Infinity times zero is zero. The finite endpoint may depend on w. *)
    refine (split_choice v [] _ _ _ (simple (Flow c l (Some []))) (simple (Flow c l None)) _ _);
      intros w H; cbn [valueOf upper option_map upperProduct] in *;
      destruct (total v w); [reflexivity|simpl in H; lia|simpl in H; lia|reflexivity].
  - apply (simple (Flow c l None)).
Defined.
Definition scale_piece b p : pieces (fun w => scale b (valueOf p w)).
Proof.
  destruct p as [| |c l h]; [apply (simple Failed)|apply (simple NoneOut)|].
  intros P K. refine (change_test _ (high_product c (copies (lo b) l) (hi b) h P K) _).
  intro w. rewrite copies_count. reflexivity.
Defined.

Definition read_pieces t x : pieces (fun w => evalCircuit (Read x) (consumer t w)).
Proof.
  intros P K. refine (change_test _
    (K (match atRow t x with
      | Bad => Failed | Quiet => NoneOut
      | Answers c b => Flow c [(x,true)] (if b then Some [(x,false)] else None) end)) _).
  intro w. cbn [evalCircuit]. unfold consumer. rewrite entry.
  destruct (atRow t x) as [| |c []]; cbn [valueOf entryAt upper option_map total];
    now rewrite ?Nat.add_0_r.
Defined.
Definition circuit_pieces t c : pieces (fun w => evalCircuit c (consumer t w)).
Proof.
  induction c; cbn [evalCircuit].
  - apply read_pieces.
  - apply (simple NoneOut).
  - apply (simple Failed).
  - intros P K. apply (IHc1 (fun w p => P w (together p (evalCircuit c2 (consumer t w))))).
    intro p. apply (IHc2 (fun w r => P w (together (valueOf p w) r))).
    intro r. apply (add_piece p r P K).
  - intros P K. apply (IHc1 (fun w p => P w (either p (evalCircuit c2 (consumer t w))))).
    intro p. apply (IHc2 (fun w r => P w (either (valueOf p w) r))).
    intro r. apply (branch_piece p r P K).
  - intros P K. apply (IHc (fun w p => P w (scale n p))).
    intro p. apply (scale_piece n p P K).
Defined.

Definition slot_eq (i j : slot) : {i = j}+{i <> j}.
Proof. decide equality; decide equality. Defined.
Definition same_total a b : regular (fun w => total a w = total b w).
Proof.
  destruct (list_eq_dec slot_eq a b) as [E|N].
  { refine (change_test _ (constant column (left I)) _). intro w. rewrite E. easy. }
  refine (change_test _ (conjunction (compare_sums a b) (compare_sums b a)) _).
  intro w. lia.
Defined.
Definition same_upper a b : regular (fun w => upper a w = upper b w).
Proof.
  destruct a as [l|], b as [m|].
  - refine (change_test _ (same_total l m) _). intro w. cbn [upper option_map]. intuition congruence.
  - refine (change_test _ (constant column (right (fun a : False => a))) _). intro w. intuition discriminate.
  - refine (change_test _ (constant column (right (fun a : False => a))) _). intro w. intuition discriminate.
  - exact (constant column (left eq_refl)).
Defined.
Definition category_eq (a b : category) : {a = b}+{a <> b}.
Proof. decide equality; decide equality. Defined.
Definition same_piece_value p r : regular (fun w => valueOf p w = valueOf r w).
Proof.
  destruct p as [| |c l h], r as [| |d m n];
    try exact (constant column (left eq_refl));
    try solve [refine (change_test _ (constant column (right (fun a : False => a))) _);
               intro w; intuition discriminate].
  refine (change_test _ (conjunction (constant column (category_eq c d))
    (conjunction (same_total l m) (same_upper h n))) _).
  intro w. cbn [valueOf]. intuition congruence.
Defined.
Definition compare_at t a b :
  regular (fun w => evalCircuit a (consumer t w) = evalCircuit b (consumer t w)).
Proof.
  apply (circuit_pieces t a (fun w p => p = evalCircuit b (consumer t w))).
  intro p. apply (circuit_pieces t b (fun w r => valueOf p w = r)).
  intro r. apply same_piece_value.
Defined.

Definition circuit_eq (a b : circuit) : {a = b}+{a <> b}.
Proof. decide equality; decide equality; decide equality; decide equality. Defined.
(* Enumerate only the tags read by either circuit. A missed row has
   no effect on the answer. Stop on the first unequal observation. *)
Definition atom_eq (x y : atom) : {x = y}+{x <> y}.
Proof. decide equality. Defined.
Fixpoint reads c (x : atom) :=
  match c with
  | Read y => if atom_eq x y then true else false
  | Stop | Reject => false
  | Both a b | Branch a b => reads a x || reads b x
  | Scale _ a => reads a x
  end.
Lemma read_support c (k h : table) : (forall x, reads c x = true -> k x = h x) ->
    evalCircuit c k = evalCircuit c h.
Proof.
  induction c; intros A; cbn [evalCircuit]; try reflexivity.
  - apply A. cbn [reads]. destruct (atom_eq x x); congruence.
  - f_equal; [apply IHc1|apply IHc2]; intros y Y; apply A; cbn [reads]; rewrite Y; now destruct (reads c1 y).
  - f_equal; [apply IHc1|apply IHc2]; intros y Y; apply A; cbn [reads]; rewrite Y; now destruct (reads c1 y).
  - apply f_equal, IHc, A.
Qed.
Definition choices a b x := if reads a x || reads b x then tags else [Bad].
Definition relevant a b t x := if reads a x || reads b x then atRow t x else Bad.
Lemma relevant_in a b t x : In (relevant a b t x) (choices a b x).
Proof. unfold relevant, choices. destruct (_ || _); [apply all_tags|now left]. Qed.
Lemma restrict_consumer a b t w c : c = a \/ c = b ->
  evalCircuit c (consumer (pack (relevant a b t)) w) = evalCircuit c (consumer t w).
Proof.
  intro E. apply read_support. intros x X. unfold consumer. rewrite !entry, pack_row.
  unfold relevant. destruct E as [->| ->]; rewrite X; now destruct (reads a x).
Qed.
Definition circuitSame a b :=
  if circuit_eq a b then true else
    everyItem (fun z => everyItem (fun p => everyItem (fun e => everyItem (fun c =>
      universal columns8 (compare_at (Four z p e c) a b))
      (choices a b Cons)) (choices a b Empty)) (choices a b Pos)) (choices a b Zero).
Theorem circuitSame_iff a b :
  circuitSame a b = true <-> forall k, evalCircuit a k = evalCircuit b k.
Proof.
  unfold circuitSame. destruct (circuit_eq a b) as [->|N]; [easy|]. split.
  - intros A k. destruct (consumer_full k) as [t [w <-]].
    rewrite <- (restrict_consumer a b t w a (or_introl eq_refl)),
            <- (restrict_consumer a b t w b (or_intror eq_refl)).
    apply (proj1 (universal_iff _ columns_full (compare_at (pack (relevant a b t)) a b))).
    rewrite everyItem_iff in A. specialize (A _ (relevant_in a b t Zero)).
    rewrite everyItem_iff in A. specialize (A _ (relevant_in a b t Pos)).
    rewrite everyItem_iff in A. specialize (A _ (relevant_in a b t Empty)).
    rewrite everyItem_iff in A. exact (A _ (relevant_in a b t Cons)).
  - intro A. repeat (rewrite everyItem_iff; intros ? _).
    apply (universal_iff _ columns_full). intro w. apply A.
Qed.
Print Assumptions consumer_full.
Print Assumptions circuitSame_iff.
