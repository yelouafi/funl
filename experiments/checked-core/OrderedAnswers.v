(* Ordered first answers for the full expression grammar. Keep the
   four-class checker as a baseline. Only One needs a new observation. *)
Require Export CheckedCore FirstAnswer.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Section Analysis.
Variable q : spec.
Fixpoint ordered e (G : list atom) : rows :=
  match e with
  | Or a b => fun x => Both (ordered a G x) (ordered b G x)
  | Then a b => seqRows (ordered a G) (ordered b G)
  | LetIn a b => bindRows (ordered a G) (fun y => ordered b (y::G))
  | One a => fun x => firstCircuit (ordered a G x)
  | All a => collectRows gather (ordered a G)
  | AssertOne a => collectRows ensure (ordered a G)
  | Cases _ z s => fun x => match x with
    | Zero => ordered z G Zero
    | Pos => Branch (ordered s G Zero) (ordered s G Pos)
    | _ => Reject end
  | TupleCases _ z s => fun x => match x with
    | Empty => ordered z G Empty
    | Cons => Branch (tupleBranch (ordered s (Zero::G))) (tupleBranch (ordered s (Pos::G)))
    | _ => Reject end
  | _ => compile q e G
  end.
Definition result G x e := evalCircuit (ordered e G x) emit.
Definition OrderedTyped G x e claim :=
  forall D a, assigns G D -> matches x a -> precise (result D a e) (claimOf claim).
Definition orderedSummary G x e :=
  overLocals G (fun D => over (Group x) (interpret (ordered e D) emit)).
Definition orderedCheck G x e claim := certifies (orderedSummary G x e) claim.
Definition orderedAnnotation G x e claim :=
  valid q && valid claim && orderedCheck G x e claim.

Theorem ordered_decides G x e r : orderedCheck G x e r = true <-> OrderedTyped G x e r.
Proof.
  unfold orderedCheck, orderedSummary. rewrite certified_iff, locals_iff. split.
  - intros H D a V W. specialize (H D V). rewrite over_iff in H.
    specialize (H a W). now rewrite read_row in H.
  - intros H D V. apply over_iff. intros a W. rewrite read_row. now apply H.
Qed.
Theorem ordered_annotation G x e r :
  orderedAnnotation G x e r = true <->
  valid q = true /\ valid r = true /\ OrderedTyped G x e r.
Proof. unfold orderedAnnotation. rewrite !andb_true_iff, ordered_decides. tauto. Qed.
End Analysis.

Lemma wire_ext c f g : (forall x, f x = g x) -> wire c f = wire c g.
Proof. intro E. induction c; cbn [wire]; congruence. Qed.

(* Exact equality of circuits under literal substitution and renaming.
   In particular a binder introduced by operand preserves the lookup. *)
Lemma ordered_slots q e : forall G H s, sameSlots G H s -> forall x,
    ordered q (substValues s e) H x = ordered q e G x.
Proof.
  induction e; intros G H s E x; cbn [substValues ordered compile]; try reflexivity;
    try solve [unfold collectRows; rewrite !read_row, (IHe G H _ E); reflexivity];
    try solve [rewrite (IHe G H _ E); reflexivity].
  - now rewrite (IHe1 G H _ E), (IHe2 G H _ E).
  - unfold seqRows. rewrite (IHe1 G H _ E). apply wire_ext, IHe2, E.
  - destruct x; now rewrite ?(IHe1 G H _ E), ?(IHe2 G H _ E).
  - rewrite <- E. destruct (s index); reflexivity.
  - rewrite <- E. destruct (s index); reflexivity.
  - unfold bindRows. rewrite (IHe1 G H _ E). apply wire_ext.
    intro y. apply IHe2, same_under, E.
  - destruct x; unfold tupleBranch; now rewrite ?(IHe1 G H _ E),
      ?(IHe2 _ _ _ (same_under _ _ _ Zero E)), ?(IHe2 _ _ _ (same_under _ _ _ Pos E)).
  - rewrite <- E. destruct (s index); reflexivity.
Qed.

Lemma ordered_width q e : forall G H, agree (width e) G H ->
    forall x, ordered q e G x = ordered q e H x.
Proof.
  induction e; intros G H A x; cbn [ordered]; try solve [apply compile_width; exact A];
    cbn [width] in A.
  all: try solve [rewrite (IHe G H A); reflexivity |
    unfold collectRows; rewrite !read_row, (IHe G H A); reflexivity].
  all: assert (L : forall y, ordered q e1 G y = ordered q e1 H y)
    by (apply IHe1; intros i B; apply A; lia).
  all: try (assert (R : forall y, ordered q e2 G y = ordered q e2 H y)
    by (apply IHe2; intros i B; apply A; lia)).
  all: try (assert (T : forall a y, ordered q e2 (a::G) y = ordered q e2 (a::H) y)
    by (intro a; apply IHe2, agree_cons; intros i B; apply A; lia)).
  - now rewrite L, R.
  - unfold seqRows. rewrite L. apply wire_ext, R.
  - destruct x; now rewrite ?L, ?R.
  - unfold bindRows. rewrite L. apply wire_ext. auto.
  - destruct x; unfold tupleBranch. all: now rewrite ?L, ?T.
Qed.
Definition orderedInterface q e := materialize (width e) (ordered q e).
Lemma ordered_row q e G x :
  selectRows (orderedInterface q e) G x = ordered q e G x.
Proof. unfold orderedInterface. rewrite materialized. apply ordered_width, prefix_agree. Qed.

Print Assumptions ordered_decides.
Print Assumptions ordered_annotation.
Print Assumptions ordered_slots.
Print Assumptions ordered_row.
