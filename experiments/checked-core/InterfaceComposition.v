(* Every language context acts on the interface, even a context that
   reuses its argument or binds locals around it. *)
Require Export ClassInterface.
Require Import PathLaws.
From Coq Require Import List Arith Lia.
Import ListNotations.

Definition represents q m e := forall G k, applyTo m G k = infer q e G k.
Lemma represents_source q e : represents q (interfaceOf q e) e.
Proof. intros G k. apply interface_correct. Qed.
Definition report m G x :=
  overLocals G (fun D => over (Group x) (applyTo m D emit)).
Theorem report_correct q m e G x : represents q m e -> report m G x = summaryOf q G x e.
Proof. intro A. apply overLocals_ext. intro D. now rewrite A. Qed.
Theorem report_typing q m e G x r : represents q m e ->
  (certifies (report m G x) r = true <-> Typed q G x e r).
Proof. intro A. now rewrite (report_correct _ _ _ G x A), certified_iff, public_principal. Qed.

Definition parallel (op : rows -> rows -> rows) a b :=
  materialize (max (height a) (height b))
    (fun G => op (selectRows a G) (selectRows b G)).
Lemma parallel_row op a b G k x :
    applyTo (parallel op a b) G k x = evalCircuit (op (selectRows a G) (selectRows b G) x) k.
Proof.
  unfold applyTo, parallel. rewrite read_row, materialized, !select_prefix by lia. reflexivity.
Qed.
Definition choice := parallel (fun a b x => Both (a x) (b x)).
Definition numeric := parallel (fun a b x =>
  match x with Zero => a Zero | Pos => Branch (b Zero) (b Pos) | _ => Reject end).
Definition tuples a b :=
  materialize (max (height a) (pred (height b))) (fun G x =>
    match x with
    | Empty => selectRows a G Empty
    | Cons => Branch (tupleBranch (selectRows b (Zero::G))) (tupleBranch (selectRows b (Pos::G)))
    | _ => Reject end).
Definition collector op a :=
  materialize (height a) (fun G => collectRows op (selectRows a G)).
Lemma collector_row op a G k x :
    applyTo (collector op a) G k x = feed (op (applyTo a G emit x)) k.
Proof.
  unfold applyTo, collector. rewrite read_row, materialized, select_prefix by lia.
  unfold collectRows. apply feed_correct.
Qed.
Lemma inside_prefix n m G y : height m <= S n ->
    selectRows m (y::firstn n G) = selectRows m (y::G).
Proof. intro H. exact (select_prefix (S n) m (y::G) H). Qed.
Lemma tuples_row a b G k x :
  applyTo (tuples a b) G k x =
  match x with
  | Empty => applyTo a G k Empty
  | Cons => either (tupCase (applyTo b (Zero::G) k)) (tupCase (applyTo b (Pos::G) k))
  | _ => Unproved end.
Proof.
  unfold applyTo, tuples. rewrite read_row, materialized.
  destruct x; cbn [tupleBranch evalCircuit]; rewrite ?select_prefix, ?inside_prefix by lia;
    unfold tupCase; rewrite ?read_row; reflexivity.
Qed.

Theorem compile_context q C : context C ->
  exists F : interface -> interface,
    forall m e, represents q m e -> represents q (F m) (C e).
Proof.
  intro X. induction X as [|a|a b _ [A L] _ [B R]|a b _ [A L] _ [B R]|
    a b _ [A L] _ [B R]|t a b _ [A L] _ [B R]|t a b _ [A L] _ [B R]|
    a _ [A L]|a _ [A L]|a _ [A L]].
  - exists (fun m => m). auto.
  - exists (fun _ => interfaceOf q a). intros. apply represents_source.
  - exists (fun m => choice (A m) (B m)). intros m e E G k. apply table_ext. intro x.
    unfold choice. rewrite parallel_row. cbn [evalCircuit infer]. rewrite entry.
    now rewrite <- !read_row, <- (L m e E), <- (R m e E).
  - exists (fun m => sequence (A m) (B m)). intros m e E G k.
    rewrite sequence_correct, (L m e E), (R m e E). reflexivity.
  - exists (fun m => bindLocal (A m) (B m)). intros m e E G k.
    rewrite bind_correct, infer_let. apply table_ext. intro x.
    rewrite !entry, (L m e E). f_equal. f_equal. apply table_ext. intro y.
    now rewrite !entry, (R m e E).
  - exists (fun m => numeric (A m) (B m)). intros m e E G k. apply table_ext. intro x.
    unfold numeric. rewrite parallel_row. cbn [infer]. rewrite <- (L m e E), <- (R m e E).
    destruct x; reflexivity.
  - exists (fun m => tuples (A m) (B m)). intros m e E G k. apply table_ext. intro x.
    rewrite tuples_row, (L m e E), !(R m e E). destruct x; reflexivity.
  - exists (fun m => collector once (A m)). intros m e E G k. apply table_ext. intro x.
    cbn [infer]. now rewrite collector_row, entry, (L m e E).
  - exists (fun m => collector gather (A m)). intros m e E G k. apply table_ext. intro x.
    cbn [infer]. now rewrite collector_row, entry, (L m e E).
  - exists (fun m => collector ensure (A m)). intros m e E G k. apply table_ext. intro x.
    cbn [infer]. now rewrite collector_row, entry, (L m e E).
Qed.
Print Assumptions report_typing.
Print Assumptions compile_context.
