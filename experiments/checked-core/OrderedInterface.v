(* Reuse the existing interface representation and combinators. One
   has a new operation. Equality must test the additional observation. *)
Require Import PathLaws FiniteObservation.
Require Export InterfaceComposition OrderedAnswers OrderedLaws.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Definition takeFirst m :=
  materialize (height m) (fun G x => firstCircuit (selectRows m G x)).
Definition representsBoth q m e :=
  forall G x, alike (selectRows m G x) (ordered q e G x).
Theorem represents_ordered q e : representsBoth q (orderedInterface q e) e.
Proof. intros G x. rewrite ordered_row. apply alike_refl. Qed.
Theorem ordered_report q m e G x r : representsBoth q m e ->
    (certifies (report m G x) r = true <-> OrderedTyped q G x e r).
Proof.
  intro H. rewrite <- ordered_decides. unfold orderedCheck. enough (report m G x = orderedSummary q G x e)
    by now rewrite H0.
  apply overLocals_ext. intro D. f_equal. apply table_ext. intro a.
  unfold applyTo. rewrite !read_row. apply H.
Qed.
Lemma ordered_collect q op m e G x : representsBoth q m e ->
    alike (selectRows (collector op m) G x) (collectRows op (ordered q e G) x).
Proof.
  intro H. unfold collector, collectRows. rewrite materialized, select_prefix by lia.
  rewrite !read_row, (proj1 (H G x)). apply alike_refl.
Qed.
Theorem ordered_context_compiles q C : context C ->
    exists F : interface -> interface,
      forall m e, representsBoth q m e -> representsBoth q (F m) (C e).
Proof.
  intro X. induction X as [|a|a b _ [A L] _ [B R]|a b _ [A L] _ [B R]|
    a b _ [A L] _ [B R]|t a b _ [A L] _ [B R]|t a b _ [A L] _ [B R]|
    a _ [A L]|a _ [A L]|a _ [A L]].
  - exists (fun m => m). auto.
  - exists (fun _ => orderedInterface q a). intros. apply represents_ordered.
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
    specialize (L m e E). specialize (R m e E). unfold representsBoth in L,R.
    destruct x; cbn [ordered]; auto using alike_refl, alike_branch.
  - exists (fun m => tuples (A m) (B m)). intros m e E G x.
    unfold tuples. rewrite materialized, select_prefix, !inside_prefix by lia.
    specialize (L m e E). specialize (R m e E). unfold representsBoth in L,R.
    destruct x; cbn [ordered]; unfold tupleBranch; auto using alike_refl, alike_branch.
  - exists (fun m => takeFirst (A m)). intros m e E G x.
    unfold takeFirst. rewrite materialized, select_prefix by lia.
    cbn [ordered]. unfold firstCircuit. rewrite (proj2 (L m e E G x)). apply alike_refl.
  - exists (fun m => collector gather (A m)). intros m e E G x. apply ordered_collect; auto.
  - exists (fun m => collector ensure (A m)). intros m e E G x. apply ordered_collect; auto.
Qed.

(* A demand has four entries, each with 16 possibilities. Short-circuit
   mismatches and skip rows read by neither side. *)
Definition fronts := [Miss;Unsafe] ++ flat_map (fun c => [Hit c true;Hit c false])
  [Exact Zero;Exact Pos;Exact Empty;Exact Cons;Group Number;Group Tuple;Group Any].
Lemma fronts_full : forall h, In h fronts.
Proof. intros [| |[[| | |]|[| |]] []]; vm_compute; intuition. Qed.
Definition front_eq (a b : front) : {a=b}+{a<>b}.
Proof. decide equality; auto using category_eq, bool_dec. Defined.
Definition optionsFor a b x := if reads a x || reads b x then fronts else [Miss].
Definition restricted a b (k : demand) x := if reads a x || reads b x then k x else Miss.
Lemma options_full a b k x : In (restricted a b k x) (optionsFor a b x).
Proof. unfold restricted, optionsFor. destruct (_ || _); [apply fronts_full|now left]. Qed.
Lemma scan_support c (k h : demand) : (forall x, reads c x = true -> k x = h x) ->
    scan c k = scan c h.
Proof.
  induction c; intro A; cbn [scan]; try reflexivity.
  - apply A. cbn [reads]. destruct (atom_eq x x); congruence.
  - f_equal; [apply IHc1|apply IHc2]; intros y Y; apply A; cbn [reads]; rewrite Y; now destruct (reads c1 y).
  - f_equal; [apply IHc1|apply IHc2]; intros y Y; apply A; cbn [reads]; rewrite Y; now destruct (reads c1 y).
  - apply f_equal, IHc, A.
Qed.
Definition testDemand a b k := if front_eq (scan a k) (scan b k) then true else false.
Lemma testDemand_iff a b k : testDemand a b k = true <-> scan a k = scan b k.
Proof. unfold testDemand. destruct (front_eq _ _); intuition discriminate. Qed.
Definition sameFront a b :=
  everyItem (fun z => everyItem (fun p => everyItem (fun e => everyItem (fun c =>
    testDemand a b (atRow (Four z p e c)))
    (optionsFor a b Cons)) (optionsFor a b Empty)) (optionsFor a b Pos)) (optionsFor a b Zero).
Lemma sameFront_iff a b : sameFront a b = true <-> forall k, scan a k = scan b k.
Proof.
  unfold sameFront. split.
  - intros E k.
    rewrite everyItem_iff in E. specialize (E _ (options_full a b k Zero)).
    rewrite everyItem_iff in E. specialize (E _ (options_full a b k Pos)).
    rewrite everyItem_iff in E. specialize (E _ (options_full a b k Empty)).
    rewrite everyItem_iff in E. specialize (E _ (options_full a b k Cons)).
    apply testDemand_iff in E.
    change (scan a (atRow (pack (restricted a b k))) = scan b (atRow (pack (restricted a b k)))) in E.
    transitivity (scan a (atRow (pack (restricted a b k)))).
    + apply scan_support. intros x X. rewrite pack_row. unfold restricted. now rewrite X.
    + rewrite E. apply scan_support. intros x X. rewrite pack_row. unfold restricted.
      rewrite X. now destruct (reads a x).
  - intro E. repeat (rewrite everyItem_iff; intros ? _). apply testDemand_iff, E.
Qed.
Definition orderedCircuitSame a b :=
  if circuit_eq a b then true else if sameFront a b then circuitSame a b else false.
Lemma orderedCircuitSame_iff a b : orderedCircuitSame a b = true <-> alike a b.
Proof.
  unfold orderedCircuitSame. destruct (circuit_eq a b) as [->|N].
  - split; auto using alike_refl.
  - unfold alike. rewrite <- circuitSame_iff, <- sameFront_iff.
    destruct (sameFront a b); intuition discriminate.
Qed.

Fixpoint compareOrdered n a b :=
  if every (fun x => orderedCircuitSame (atRow (root a) x) (atRow (root b) x))
  then match n with
    | 0 => true
    | S m => every (fun x => compareOrdered m (descend a x) (descend b x))
    end
  else false.
Definition orderedSame a b := compareOrdered (max (height a) (height b)) a b.
Definition orderedEqual q a b := orderedSame (orderedInterface q a) (orderedInterface q b).
Lemma short_and (x y : bool) : (if x then y else false) = x && y.
Proof. destruct x; reflexivity. Qed.
Lemma compareOrdered_iff n a b : height a <= n -> height b <= n ->
  (compareOrdered n a b = true <->
   forall G x, alike (selectRows a G x) (selectRows b G x)).
Proof.
  induction n in a,b |- *; intros A B; cbn [compareOrdered];
    rewrite short_and, andb_true_iff, every_iff.
  - split.
    + intros [H _] G x. rewrite <- (select_prefix 0 a G A), <- (select_prefix 0 b G B).
      apply orderedCircuitSame_iff. apply H.
    + intro H. split; auto. intro x. apply orderedCircuitSame_iff. apply (H []).
  - rewrite every_iff. split.
    + intros [H T] [|y G] x.
      * apply orderedCircuitSame_iff, H.
      * exact (proj1 (IHn _ _ (height_step _ _ A y) (height_step _ _ B y)) (T y) G x).
    + intro E. split.
      * intro x. apply orderedCircuitSame_iff. apply (E []).
      * intro y. apply IHn; try (apply height_step; auto). intros G x. apply (E (y::G)).
Qed.
Theorem orderedSame_iff a b : orderedSame a b = true <->
    forall G x, alike (selectRows a G x) (selectRows b G x).
Proof. unfold orderedSame. apply compareOrdered_iff; lia. Qed.
Theorem orderedEqual_iff q a b : orderedEqual q a b = true <-> sameOrdered q a b.
Proof.
  unfold orderedEqual. rewrite orderedSame_iff. split; intros H G x; specialize (H G x);
    now rewrite !ordered_row in *.
Qed.
Print Assumptions ordered_report.
Print Assumptions ordered_context_compiles.
Print Assumptions orderedSame_iff.
Print Assumptions orderedEqual_iff.
