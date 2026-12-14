(* Substitution of values, never of searches. The existing syntax only
   accepts an index in AddVar and ConsVar. A constant operand for either
   is represented with a local binding of the literal. *)
Require Import Core StreamBounds StreamInclusion Discipline.
From Coq Require Import List.
Import ListNotations.

Inductive slot := Local (i : nat) | Constant (v : value).
Definition slotMap := nat -> slot.
Definition shiftSlot s := match s with Local i => Local (S i) | _ => s end.
Definition under (s : slotMap) : slotMap := fun i =>
  match i with 0 => Local 0 | S j => shiftSlot (s j) end.
Definition replace v : slotMap := fun i =>
  match i with 0 => Constant v | S j => Local j end.
Definition shift : slotMap := fun i => Local (S i).

Definition operand op s :=
  match s with
  | Local j => op j
  | Constant v => LetIn (Lit v) (op 0)
  end.
Fixpoint substValues (s : slotMap) e :=
  match e with
  | Var i => match s i with Local j => Var j | Constant v => Lit v end
  | AddVar i => operand AddVar (s i)
  | ConsVar i => operand ConsVar (s i)
  | Or a b => Or (substValues s a) (substValues s b)
  | Then a b => Then (substValues s a) (substValues s b)
  | LetIn a b => LetIn (substValues s a) (substValues (under s) b)
  | One a => One (substValues s a)
  | All a => All (substValues s a)
  | AssertOne a => AssertOne (substValues s a)
  | Cases t a b => Cases t (substValues s a) (substValues s b)
  | TupleCases t a b => TupleCases t (substValues s a) (substValues (under s) b)
  | _ => e
  end.

Lemma subst_identity e : forall s, (forall i, s i = Local i) -> substValues s e = e.
Proof.
  induction e; intros s E; cbn [substValues]; rewrite ?E; try reflexivity;
    f_equal; auto; [apply IHe2|apply IHe2]; intros [|i]; simpl; now rewrite ?E.
Qed.

Definition readSlot (env : list value) s :=
  match s with Local i => nth_error env i | Constant v => Some v end.
Definition realizes env dest (s : slotMap) :=
  forall i, nth_error env i = readSlot dest (s i).

Lemma under_realizes env dest s v :
  realizes env dest s -> realizes (v::env) (v::dest) (under s).
Proof.
  intros R [|i]; [reflexivity|]. simpl. rewrite R. now destruct (s i).
Qed.

Lemma bind_same s f g : (forall v, f v = g v) -> bind s f = bind s g.
Proof. intro H. induction s; simpl; congruence. Qed.

Theorem substitution_run call e : forall s env dest x, realizes env dest s ->
  evalIn call dest (substValues s e) x = evalIn call env e x.
Proof.
  induction e; intros s env dest x R; cbn [substValues evalIn]; try reflexivity;
    rewrite ?(IHe _ _ _ _ R), ?(IHe1 _ _ _ _ R), ?(IHe2 _ _ _ _ R); try reflexivity.
  - apply bind_same. intro v. now apply IHe2.
  - destruct x as [[|n]|]; auto.
  - unfold lookup. rewrite R. destruct (s index); reflexivity.
  - unfold addLocal. rewrite R. destruct (s index); [reflexivity|].
    cbn [operand evalIn]. now rewrite bind_ret.
  - apply bind_same. intro v. apply IHe2. now apply under_realizes.
  - destruct x as [|[|n ns]]; auto. apply IHe2. now apply under_realizes.
  - unfold consLocal. rewrite R. destruct (s index); [reflexivity|].
    cbn [operand evalIn]. now rewrite bind_ret.
Qed.

Theorem let_value_run call env v e x :
  evalIn call env (LetIn (Lit v) e) x =
  evalIn call env (substValues (replace v) e) x.
Proof.
  cbn [evalIn]. rewrite bind_ret. symmetry. apply substitution_run. intros [|i]; reflexivity.
Qed.

Definition slotType (G : list shape) s :=
  match s with Local j => nth_error G j | Constant v => Some (shapeOf v) end.
Definition typedSlots G H (s : slotMap) :=
  forall i t, nth_error G i = Some t ->
  exists u, slotType H (s i) = Some u /\ narrower u t.

Lemma under_typed G H s y z :
  typedSlots G H s -> narrower z y -> typedSlots (y::G) (z::H) (under s).
Proof.
  intros S0 Z [|i] t T; simpl in *.
  - inversion T; subst. now exists z.
  - destruct (S0 i t T) as [u [U A]]. exists u. split; auto. now destruct (s i).
Qed.
Lemma identity_typed G : typedSlots G G Local.
Proof. intros i t E. exists t. split; auto using narrower_refl. Qed.
Lemma replace_typed G t v : has t v -> typedSlots (t::G) G (replace v).
Proof.
  intros T [|i] y E; simpl in *.
  - inversion E; subst. exists (shapeOf v). split; auto.
    destruct y,v; try contradiction; reflexivity.
  - exists y. split; auto using narrower_refl.
Qed.
Lemma shift_typed G t : typedSlots G (t::G) shift.
Proof. intros i y E. exists y. split; auto using narrower_refl. Qed.

Print Assumptions substitution_run.
Print Assumptions let_value_run.
