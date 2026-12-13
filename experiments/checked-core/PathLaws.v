(* The equations hold for all worlds, including worlds that arithmetic
   would rule out. No functional extensionality or proof search on
   expression shapes is required to transport them to the verdict. *)
Require Import Core CallPaths SharedWorlds.
From Coq Require Import List.
Import ListNotations.

Lemma concat_unit a : concatPath a End = a.
Proof. induction a; simpl; congruence. Qed.
Lemma concat_assoc a b c :
  concatPath (concatPath a b) c = concatPath a (concatPath b c).
Proof. induction a; simpl; congruence. Qed.
Lemma bind_unit a : bindPath a singleton = a.
Proof. induction a; simpl; congruence. Qed.
Lemma bind_concat a b k :
  bindPath (concatPath a b) k = concatPath (bindPath a k) (bindPath b k).
Proof. induction a; simpl; auto. now rewrite IHa, concat_assoc. Qed.
Lemma bind_assoc a k h :
  bindPath (bindPath a k) h = bindPath a (fun v => bindPath (k v) h).
Proof. induction a; simpl; auto. now rewrite bind_concat, IHa. Qed.
Lemma bind_pointwise a k h : (forall v, k v = h v) -> bindPath a k = bindPath a h.
Proof. intro E. induction a; simpl; auto. now rewrite E, IHa. Qed.

(* A context may use its argument zero, one or many times. *)
Inductive context : (expr -> expr) -> Prop :=
  | here : context (fun x => x)
  | fixed e : context (fun _ => e)
  | underOr a b : context a -> context b -> context (fun x => Or (a x) (b x))
  | underThen a b : context a -> context b -> context (fun x => Then (a x) (b x))
  | underLet a b : context a -> context b -> context (fun x => LetIn (a x) (b x))
  | underCases q a b : context a -> context b -> context (fun x => Cases q (a x) (b x))
  | underTuple q a b : context a -> context b -> context (fun x => TupleCases q (a x) (b x))
  | underOne a : context a -> context (fun x => One (a x))
  | underAll a : context a -> context (fun x => All (a x))
  | underAssert a : context a -> context (fun x => AssertOne (a x)).

Lemma split_same w k z z' p p' :
  view w z = view w z' -> (forall j, view w (p j) = view w (p' j)) ->
  view w (splitKey k z p) = view w (splitKey k z' p').
Proof.
  intros Z P. destruct k as [|[|m]|k|k|i j|k]; cbn [splitKey view]; auto;
    destruct (w _); auto.
Qed.
Section Laws.
Variable read : key -> plan.
Theorem in_context_with e f c : sameUsing read e f -> context c -> sameUsing read (c e) (c f).
Proof.
  intros E C. unfold sameUsing, samePlan in *. induction C; intros env x w;
    cbn [compileWith]; try reflexivity; try apply E;
    try solve [rewrite !view_lift, IHC; reflexivity].
  - now rewrite !view_alt, IHC1, IHC2.
  - rewrite !view_pipe, IHC1. apply bind_pointwise. intro v. apply IHC2.
  - rewrite !view_pipe, IHC1. apply bind_pointwise. intros. apply IHC2.
  - destruct x; [apply split_same; auto|reflexivity].
Qed.

Theorem path_units_with a t :
  sameUsing read (Then Input a) a /\ sameUsing read (Then a Input) a /\
  sameUsing read (Or a (Fail t)) a /\ sameUsing read (Or (Fail t) a) a /\
  sameUsing read (LetIn a (Var 0)) a /\ sameUsing read (Then (Fail t) a) (Fail t).
Proof.
  repeat split; intros env x w; cbn [compileWith];
    rewrite ?view_pipe, ?view_alt; try reflexivity; try apply bind_unit;
    apply concat_unit.
Qed.
Theorem path_associativity_with a b c :
  sameUsing read (Or (Or a b) c) (Or a (Or b c)) /\
  sameUsing read (Then (Then a b) c) (Then a (Then b c)).
Proof.
  split; intros env x w; cbn [compileWith].
  - rewrite !view_alt. apply concat_assoc.
  - rewrite !view_pipe, bind_assoc. apply bind_pointwise. intro v. symmetry. apply view_pipe.
Qed.
Theorem path_distribution_with a b c :
  sameUsing read (Then (Or a b) c) (Or (Then a c) (Then b c)).
Proof.
  intros env x w. cbn [compileWith]. rewrite view_pipe, !view_alt, !view_pipe.
  apply bind_concat.
Qed.
Theorem path_once_with a :
  sameUsing read (One (One a)) (One a) /\ sameUsing read (One (Or a a)) (One a).
Proof.
  split; intros env x w; cbn [compileWith]; rewrite !view_lift, ?view_alt;
    destruct (view w (compileWith read a env x)); reflexivity.
Qed.

Theorem path_assert_with a :
  sameUsing read (AssertOne (AssertOne a)) (AssertOne a) /\
  sameUsing read (One (AssertOne a)) (AssertOne a).
Proof.
  split; intros env x w; cbn [compileWith]; rewrite !view_lift;
    destruct (view w (compileWith read a env x)) as [| | | |v [| | | |u r]]; reflexivity.
Qed.
End Laws.

Definition in_context := in_context_with lookupCall.
Definition path_units := path_units_with lookupCall.
Definition path_associativity := path_associativity_with lookupCall.
Definition path_distribution := path_distribution_with lookupCall.
Definition path_once := path_once_with lookupCall.
Definition path_assert := path_assert_with lookupCall.

Theorem verdict_in_context trials e f c : same e f -> context c ->
  decideWith trials (c e) = decideWith trials (c f).
Proof. intros E C. apply decision_same. now apply in_context. Qed.

Print Assumptions in_context.
Print Assumptions verdict_in_context.
Print Assumptions path_units.
Print Assumptions path_associativity.
Print Assumptions path_distribution.
Print Assumptions path_once.

Print Assumptions path_assert.
