(* Circuit equality already quantifies over arbitrary relabellings.
   This is precisely equality at ALL exact-set consumers too. No
   enumeration of the enlarged space of demands is required. *)
Require Import PathLaws.
Require Export SetLaws.
From Coq Require Import List Lia.
Import ListNotations.

Definition liftFront h :=
  match h with Unsafe => Risk | Miss => Absent | Hit c t => Found (widenClasses c) t end.
Lemma lift_total p : totalAs Exact (liftEffect p) = p.
Proof. destruct p as [| |[[| | |]|[| |]] b]; reflexivity. Qed.
Lemma lift_first h : firstAs Exact (liftFront h) = h.
Proof. destruct h as [| |[[| | |]|[| |]] t]; reflexivity. Qed.
Theorem exact_consumers a b : alike a b <-> forall k, see a k = see b k.
Proof.
  split; [apply alike_sees|]. intro H. split; intro k.
  - set (h := fun x => (liftEffect (k x),Absent)).
    assert (E : asTable Exact h = k).
    { apply table_ext. intro x. unfold asTable. rewrite entry. apply lift_total. }
    rewrite <- E, <- !see_whole,H. reflexivity.
  - set (h := fun x => (Quiet,liftFront (k x))).
    assert (E : forall x, k x = asDemand Exact h x) by (intro; symmetry; apply lift_first).
    now rewrite (scan_ext a _ _ E),(scan_ext b _ _ E),<- !see_first,H.
Qed.

Lemma set_width q e : forall G H, agree (width e) G H ->
    forall x, setCircuit q e G x = setCircuit q e H x.
Proof.
  induction e; intros G H A x; cbn [setCircuit]; try solve [apply compile_width; exact A];
    cbn [width] in A.
  all: try solve [rewrite (IHe G H A); reflexivity |
    unfold collectRows; rewrite !read_row, (IHe G H A); reflexivity].
  all: assert (L : forall y, setCircuit q e1 G y = setCircuit q e1 H y)
    by (apply IHe1; intros i B; apply A; lia).
  all: try (assert (R : forall y, setCircuit q e2 G y = setCircuit q e2 H y)
    by (apply IHe2; intros i B; apply A; lia)).
  all: try (assert (T : forall a y, setCircuit q e2 (a::G) y = setCircuit q e2 (a::H) y)
    by (intro a; apply IHe2, agree_cons; intros i B; apply A; lia)).
  - now rewrite L, R.
  - unfold seqRows. rewrite L. apply wire_ext, R.
  - destruct x; now rewrite ?L, ?R.
  - unfold bindRows. rewrite L. apply wire_ext. auto.
  - destruct x; unfold tupleBranch. all: now rewrite ?L, ?T.
Qed.
Definition setInterface q e := materialize (width e) (setCircuit q e).
Lemma set_row q e G x :
  selectRows (setInterface q e) G x = setCircuit q e G x.
Proof. unfold setInterface. rewrite materialized. apply set_width, prefix_agree. Qed.

Definition setEqual q a b := orderedSame (setInterface q a) (setInterface q b).
Theorem setEqual_iff q a b : setEqual q a b = true <-> sameSet q a b.
Proof.
  unfold setEqual. rewrite orderedSame_iff. split; intros H G x; specialize (H G x);
    now rewrite !set_row in *.
Qed.

Definition mapResult op m :=
  materialize (height m) (fun G x => op (selectRows m G x)).
Definition representsSet q m e :=
  forall G x, alike (selectRows m G x) (setCircuit q e G x).
Theorem represents_set q e : representsSet q (setInterface q e) e.
Proof. intros G x. rewrite set_row. apply alike_refl. Qed.
Theorem set_report q m e G x r : representsSet q m e ->
    (certifies (report m G x) r = true <-> SetTyped q G x e r).
Proof.
  intro H. rewrite set_rules,certified_iff. unfold report. rewrite locals_iff.
  split.
  - intros T D a V W. specialize (T D V). rewrite over_iff in T.
    specialize (T a W). unfold applyTo in T. now rewrite read_row, (proj1 (H D a)) in T.
  - intros T D V. apply over_iff. intros a W. unfold applyTo.
    rewrite read_row, (proj1 (H D a)). auto.
Qed.
Theorem set_context_compiles q C : context C ->
    exists F : interface -> interface,
      forall m e, representsSet q m e -> representsSet q (F m) (C e).
Proof.
  intro X. induction X as [|a|a b _ [A L] _ [B R]|a b _ [A L] _ [B R]|
    a b _ [A L] _ [B R]|t a b _ [A L] _ [B R]|t a b _ [A L] _ [B R]|
    a _ [A L]|a _ [A L]|a _ [A L]].
  - exists (fun m => m). auto.
  - exists (fun _ => setInterface q a). intros. apply represents_set.
  - exists (fun m => choice (A m) (B m)). intros m e E G x.
    unfold choice, parallel. rewrite materialized, !select_prefix by lia.
    apply alike_both; [apply L|apply R]; auto.
  - exists (fun m => sequence (A m) (B m)). intros m e E G x.
    unfold sequence. rewrite materialized, !select_prefix by lia.
    apply alike_wire; [apply L|intro y; apply R]; auto.
  - exists (fun m => bindLocal (A m) (B m)). intros m e E G x.
    unfold bindLocal. rewrite materialized, select_prefix by lia.
    apply alike_wire; [apply L; auto|]. intro y. rewrite inside_prefix by lia. apply R; auto.
  - exists (fun m => numeric (A m) (B m)). intros m e E G x.
    unfold numeric, parallel. rewrite materialized, !select_prefix by lia.
    specialize (L m e E). specialize (R m e E). unfold representsSet in L,R.
    destruct x; cbn [setCircuit]; auto using alike_refl, alike_branch.
  - exists (fun m => tuples (A m) (B m)). intros m e E G x.
    unfold tuples. rewrite materialized, select_prefix, !inside_prefix by lia.
    specialize (L m e E). specialize (R m e E). unfold representsSet in L,R.
    destruct x; cbn [setCircuit]; unfold tupleBranch; auto using alike_refl, alike_branch.
  - exists (fun m => mapResult takeSet (A m)). intros m e E G x.
    unfold mapResult. rewrite materialized, select_prefix by lia.
    cbn [setCircuit]. rewrite (alike_take _ _ (L m e E G x)). apply alike_refl.
  - exists (fun m => collector gather (A m)). intros m e E G x.
    unfold collector. rewrite materialized, select_prefix by lia.
    cbn [setCircuit]. unfold collectRows. rewrite !read_row,(proj1 (L m e E G x)). apply alike_refl.
  - exists (fun m => mapResult assertSet (A m)). intros m e E G x.
    unfold mapResult. rewrite materialized, select_prefix by lia.
    cbn [setCircuit]. rewrite (alike_assert _ _ (L m e E G x)). apply alike_refl.
Qed.
Print Assumptions exact_consumers.
Print Assumptions setEqual_iff.
Print Assumptions set_report.
Print Assumptions set_context_compiles.
