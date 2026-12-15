(* A source-free interface. A leaf handles any longer environment.
   Nodes distinguish missing locals from each of the four possible rows. *)
Require Export CheckedCore ClassCircuit CircuitDecision.
Require Import ContractLaws PathLaws.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Fixpoint height m :=
  match m with
  | Leaf _ => 0
  | Node _ (Four a b c d) => S (max (max (height a) (height b)) (max (height c) (height d)))
  end.
Lemma height_step m n : height m <= S n -> forall a, height (descend m a) <= n.
Proof. destruct m as [|r [u v w z]]; intros H []; cbn in *; lia. Qed.
Lemma height_zero m : height m <= 0 -> forall a, descend m a = m.
Proof. destruct m as [|r [u v w z]]; cbn; [auto|lia]. Qed.
Lemma select_prefix n m G : height m <= n ->
    selectRows m (firstn n G) = selectRows m G.
Proof.
  induction n in m,G |- *; intro H.
  - induction G; [reflexivity|]. cbn [firstn selectRows]. rewrite (height_zero _ H). exact IHG.
  - destruct G; [reflexivity|]. cbn [firstn selectRows]. apply IHn, height_step. exact H.
Qed.

(* The two operations where an intermediate public claim loses information.
   Compose already built interfaces, including those for open terms. *)
Definition sequence (a b : interface) :=
  materialize (max (height a) (height b))
    (fun G => seqRows (selectRows a G) (selectRows b G)).
Definition bindLocal (a b : interface) :=
  materialize (max (height a) (pred (height b)))
    (fun G => bindRows (selectRows a G) (fun y => selectRows b (y::G))).
Definition applyTo m G := interpret (selectRows m G).

Lemma sequence_correct a b G k :
    applyTo (sequence a b) G k = applyTo a G (applyTo b G k).
Proof.
  unfold applyTo, sequence. apply table_ext. intro x.
  rewrite !read_row, materialized, !select_prefix by lia.
  unfold seqRows. apply wire_correct.
Qed.
Lemma bind_correct a b G k :
    applyTo (bindLocal a b) G k =
    tabulate (fun x => applyTo a G (tabulate (fun y => applyTo b (y::G) k x)) x).
Proof.
  unfold applyTo, bindLocal. apply table_ext. intro x.
  rewrite entry, !read_row, materialized, select_prefix by lia.
  unfold bindRows. rewrite wire_correct. f_equal.
  apply table_ext. intro y. rewrite entry, !read_row.
  rewrite <- (select_prefix (S (max (height a) (pred (height b)))) b (y::G)) by lia.
  reflexivity.
Qed.

Definition equivalent a b := forall G k, applyTo a G k = applyTo b G k.
Theorem sequence_compile q a b :
  equivalent (sequence (interfaceOf q a) (interfaceOf q b)) (interfaceOf q (Then a b)).
Proof. intros G k. rewrite sequence_correct. unfold applyTo. rewrite !interface_correct. reflexivity. Qed.
Theorem bind_compile q a b :
  equivalent (bindLocal (interfaceOf q a) (interfaceOf q b)) (interfaceOf q (LetIn a b)).
Proof.
  intros G k. rewrite bind_correct. unfold applyTo. rewrite interface_correct, infer_let.
  apply table_ext. intro x. rewrite !entry, interface_correct. f_equal. f_equal.
  apply table_ext. intro y. now rewrite !entry, interface_correct.
Qed.

Definition every (f : atom -> bool) :=
  if f Zero then if f Pos then if f Empty then f Cons else false else false else false.
Lemma every_iff f : every f = true <-> forall x, f x = true.
Proof.
  unfold every. split.
  - destruct (f Zero) eqn:A, (f Pos) eqn:B, (f Empty) eqn:C; try discriminate.
    intros D []; auto.
  - intro E. now rewrite !E.
Qed.
Definition rootSame a b :=
  every (fun x => circuitSame (atRow (root a) x) (atRow (root b) x)).
Lemma rootSame_iff a b : rootSame a b = true <-> forall k, applyTo a [] k = applyTo b [] k.
Proof.
  unfold rootSame, applyTo. rewrite every_iff. split.
  - intros E k. apply table_ext. intro x. rewrite !read_row. apply circuitSame_iff. apply E.
  - intros E x. apply circuitSame_iff. intro k.
    specialize (E k). apply (f_equal (fun m : table => m x)) in E.
    now rewrite !read_row in E.
Qed.
Fixpoint checkTree n a b :=
  rootSame a b && match n with
  | 0 => true
  | S n' => every (fun x => checkTree n' (descend a x) (descend b x))
  end.
Lemma checkTree_iff n a b : height a <= n -> height b <= n ->
    (checkTree n a b = true <-> equivalent a b).
Proof.
  induction n in a,b |- *; intros A B; cbn [checkTree]; rewrite andb_true_iff, rootSame_iff.
  - split; [intros [H _] G k|auto]. unfold applyTo.
    rewrite <- (select_prefix 0 a G A), <- (select_prefix 0 b G B). apply H.
  - rewrite every_iff. split.
    + intros [H E] [|x G] k; [apply H|].
      exact (proj1 (IHn _ _ (height_step _ _ A x) (height_step _ _ B x)) (E x) G k).
    + intro E. split; [apply E|intro x]. apply IHn; try (apply height_step; auto).
      intros G k. apply (E (x::G)).
Qed.
Definition interfaceSame a b := checkTree (max (height a) (height b)) a b.
Theorem interfaceSame_iff a b : interfaceSame a b = true <-> equivalent a b.
Proof. unfold interfaceSame. apply checkTree_iff; lia. Qed.

Definition checkSame q a b := interfaceSame (interfaceOf q a) (interfaceOf q b).
Theorem checkSame_iff q a b : checkSame q a b = true <-> sameTables q a b.
Proof.
  unfold checkSame. rewrite interfaceSame_iff. unfold equivalent, applyTo, sameTables.
  split; intros H G k; specialize (H G k); now rewrite !interface_correct in *.
Qed.
Theorem interchangeable q a b : checkSame q a b = true ->
  forall C, context C ->
    (forall D x k p, Derive q D x (C a) k p <-> Derive q D x (C b) k p) /\
    (forall G x r, Typed q G x (C a) r <-> Typed q G x (C b) r) /\
    (forall G x r, checkAnnotation q G x (C a) r = checkAnnotation q G x (C b) r).
Proof.
  rewrite checkSame_iff. intros E C X. pose proof (tables_context q _ _ C X E) as T.
  split; [intros; rewrite !principal, T; reflexivity|].
  split; intros; [rewrite !public_principal|unfold checkAnnotation, checkClaim];
    now rewrite (summary_equal _ _ _ T).
Qed.
Print Assumptions sequence_compile.
Print Assumptions bind_compile.
Print Assumptions checkSame_iff.
Print Assumptions interchangeable.
