(* A signed constant and a sorted multiset of atoms. Repetitions are
   natural coefficients. Atoms are the input and results of calls on
   recursively normalized arguments. *)
Require Import Core Relational CallPaths.
From Coq Require Import List Arith Bool Lia ZArith Sorting.Permutation.
Import ListNotations.

(* Prefix codes permit a structural order even for nested payloads.
   The tags are internal to sorting and have no numeric semantics. *)
Fixpoint code k (tail : list nat) :=
  match k with
  | Initial => 0 :: tail
  | Literal n => 1 :: n :: tail
  | Next i => 2 :: code i tail
  | Previous i => 3 :: code i tail
  | Sum i j => 4 :: code i (code j tail)
  | PayloadAt j i => 5 :: j :: code i tail
  end.
Lemma code_unique k : forall j xs ys,
  code k xs = code j ys -> k = j /\ xs = ys.
Proof.
  induction k; intros j xs ys E; destruct j; simpl in E; try discriminate;
    injection E; intros; try solve [split; congruence].
  - edestruct IHk as [A B]; eauto. subst. auto.
  - edestruct IHk as [A B]; eauto. subst. auto.
  - edestruct IHk1 as [A B]; eauto. apply IHk2 in B as [C D]. subst. auto.
  - edestruct IHk as [A B]; eauto. subst. auto.
Qed.

Fixpoint lex (xs ys : list nat) :=
  match xs, ys with
  | [], _ => true
  | _, [] => false
  | x::xt, y::yt => if x =? y then lex xt yt else x <? y
  end.
Lemma lex_flip xs ys : lex xs ys = false -> lex ys xs = true.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys]; simpl; try congruence.
  rewrite (Nat.eqb_sym y x). destruct (x =? y) eqn:E; auto.
  apply Nat.eqb_neq in E. rewrite Nat.ltb_ge, Nat.ltb_lt. lia.
Qed.
Lemma lex_anti xs ys : lex xs ys = true -> lex ys xs = true -> xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys]; simpl; try congruence.
  rewrite (Nat.eqb_sym y x). destruct (x =? y) eqn:E.
  - apply Nat.eqb_eq in E. subst. intros. f_equal. auto.
  - rewrite !Nat.ltb_lt. lia.
Qed.
Lemma lex_trans xs ys zs :
  lex xs ys = true -> lex ys zs = true -> lex xs zs = true.
Proof.
  revert ys zs. induction xs as [|x xs IH]; intros [|y ys] [|z zs];
    simpl; try congruence.
  destruct (x =? y) eqn:E, (y =? z) eqn:F, (x =? z) eqn:G;
    (apply Nat.eqb_eq in E || apply Nat.eqb_neq in E);
    (apply Nat.eqb_eq in F || apply Nat.eqb_neq in F);
    (apply Nat.eqb_eq in G || apply Nat.eqb_neq in G);
    rewrite ?Nat.ltb_lt; try lia; eauto.
Qed.

Definition before a b := lex (code a []) (code b []).
Fixpoint insert k xs :=
  match xs with
  | [] => [k]
  | j::rest => if before k j then k::xs else j :: insert k rest
  end.
Definition ordered := fold_right insert [].
Lemma insert_perm k xs : Permutation (k::xs) (insert k xs).
Proof.
  induction xs; simpl; auto. destruct (before k a); auto.
  eapply perm_trans; [apply perm_swap|now apply perm_skip].
Qed.
Lemma ordered_perm xs : Permutation xs (ordered xs).
Proof.
  induction xs; simpl; auto. eapply perm_trans; [apply perm_skip; exact IHxs|apply insert_perm].
Qed.
Lemma insert_comm a b xs : insert a (insert b xs) = insert b (insert a xs).
Proof.
  assert (F : forall x y, before x y = false -> before y x = true)
    by (intros; apply lex_flip; auto).
  assert (A : before a b = true -> before b a = true -> a = b).
  { intros X Y. exact (proj1 (code_unique _ _ _ _ (lex_anti _ _ X Y))). }
  assert (T : forall x y z, before x y = true -> before y z = true -> before x z = true)
    by (intros x y z; apply lex_trans).
  induction xs as [|c xs IH].
  - simpl. destruct (before a b) eqn:X, (before b a) eqn:Y; auto.
    + now rewrite (A eq_refl eq_refl).
    + now rewrite (F _ _ X) in Y.
  - simpl. destruct (before a c) eqn:X, (before b c) eqn:Y; simpl; rewrite ?X, ?Y.
    + destruct (before a b) eqn:U, (before b a) eqn:V; auto.
      * now rewrite (A eq_refl eq_refl).
      * now rewrite (F _ _ U) in V.
    + destruct (before b a) eqn:U; auto. now rewrite (T _ _ _ U X) in Y.
    + destruct (before a b) eqn:U; auto. now rewrite (T _ _ _ U Y) in X.
    + now rewrite IH.
Qed.
Lemma ordered_unique xs ys : Permutation xs ys -> ordered xs = ordered ys.
Proof.
  intro H. induction H; simpl; auto using insert_comm; congruence.
Qed.

Record linear := Lin { offset : Z; atoms : list key }.
Definition constant n := Lin (Z.of_nat n) [].
Definition plusForm a b :=
  Lin (offset a + offset b) (ordered (atoms a ++ atoms b)).
Lemma plus_commutes a b : plusForm a b = plusForm b a.
Proof.
  unfold plusForm. rewrite Z.add_comm. f_equal. apply ordered_unique, Permutation_app_comm.
Qed.
Lemma plus_groups a b c :
  plusForm (plusForm a b) c = plusForm a (plusForm b c).
Proof.
  unfold plusForm. simpl. rewrite Z.add_assoc. f_equal. apply ordered_unique.
  eapply perm_trans.
  - apply Permutation_app_tail, Permutation_sym, ordered_perm.
  - rewrite <- app_assoc. apply Permutation_app_head, ordered_perm.
Qed.

(* A key with a negative offset is rendered using truncated predecessors.
   We prove that a concrete normalization never incurs an overdraft. *)
Definition render f :=
  let base := fold_right Sum (Literal (Z.to_nat (offset f))) (atoms f) in
  Nat.iter (Z.to_nat (- offset f)) Previous base.

(* Arithmetic can itself ask questions. Keep them in the same world as
   all the other tests, so that a case split and a lookup share facts. *)
Inductive query (A : Type) :=
  | Answer (x : A)
  | Request (q : question) (next : bool -> query A).
Arguments Answer {A}.
Arguments Request {A}.
Fixpoint askThen {A B} (a : query A) (f : A -> query B) : query B :=
  match a with
  | Answer x => f x
  | Request q next => Request q (fun b => askThen (next b) f)
  end.
Fixpoint readIn {A} (w : world) (a : query A) : A :=
  match a with
  | Answer x => x
  | Request q next => readIn w (next (w q))
  end.
Lemma read_then {A B} w (a : query A) (f : A -> query B) :
  readIn w (askThen a f) = readIn w (f (readIn w a)).
Proof. induction a; simpl; auto. Qed.

(* Retained atoms are strictly positive. For a nonnegative offset
   this decides zero exactly. With a negative offset we can still
   exploit the lower bound of one per occurrence. *)
Definition atom k :=
  Request (Zero,k) (fun b => Answer (if b then constant 0 else Lin 0 [k])).
Definition testZero f :=
  if Z.ltb 0 (offset f + Z.of_nat (length (atoms f))) then Answer false
  else match atoms f with
       | [] => Answer true
       | _ => Request (Zero,render f) Answer
       end.
Definition predecessorForm f :=
  askThen (testZero f) (fun b =>
    Answer (if b then constant 0 else Lin (Z.pred (offset f)) (atoms f))).

Fixpoint normalize k : query linear :=
  match k with
  | Initial => atom Initial
  | Literal n => Answer (constant n)
  | Next j => askThen (normalize j) (fun a => Answer (plusForm a (constant 1)))
  | Previous j => askThen (normalize j) predecessorForm
  | Sum i j => askThen (normalize i) (fun a =>
               askThen (normalize j) (fun b => Answer (plusForm a b)))
  | PayloadAt i j => askThen (normalize j) (fun a => atom (PayloadAt i (render a)))
  end.

Definition translate (q : question) :=
  let '(t,k) := q in
  askThen (normalize k) (fun f =>
    match t with Zero => testZero f | _ => Request (t,render f) Answer end).
Definition restrict (w : world) : world := fun q => readIn w (translate q).

(* These identities hold even for abstract worlds. Equal normal forms
   also give equal questions about calls and equal payload identities. *)
Theorem linear_laws w a b c :
  readIn w (normalize (Sum a b)) = readIn w (normalize (Sum b a)) /\
  readIn w (normalize (Sum (Sum a b) c)) = readIn w (normalize (Sum a (Sum b c))) /\
  readIn w (normalize (Next a)) = readIn w (normalize (Sum a (Literal 1))).
Proof.
  cbn [normalize]. repeat rewrite read_then. cbn [readIn].
  split; [apply plus_commutes|split; [apply plus_groups|reflexivity]].
Qed.
Theorem equal_arguments w i j :
  readIn w (normalize i) = readIn w (normalize j) ->
  (forall t, restrict w (t,i) = restrict w (t,j)) /\
  (forall slot, readIn w (normalize (PayloadAt slot i)) = readIn w (normalize (PayloadAt slot j))).
Proof.
  intro H. split; [intro t; unfold restrict, translate|intro slot; cbn [normalize]];
    now rewrite !read_then, H.
Qed.

Section Values.
Variable n : nat.
Variable call : Core.value -> Core.trace.
Local Notation val := (denote n call).
Local Notation w := (concrete n call).
Fixpoint total xs :=
  match xs with [] => 0 | k::rest => val k + total rest end.
Definition representsNat f m :=
  (offset f + Z.of_nat (total (atoms f)) = Z.of_nat m)%Z /\
  length (atoms f) <= total (atoms f).

Lemma total_perm xs ys : Permutation xs ys -> total xs = total ys.
Proof. intro P. induction P; simpl; lia. Qed.
Lemma total_app xs ys : total (xs ++ ys) = total xs + total ys.
Proof. induction xs; simpl; lia. Qed.
Lemma constant_ok m : representsNat (constant m) m.
Proof. unfold representsNat, constant. simpl. lia. Qed.
Lemma plus_ok a b i j : representsNat a i -> representsNat b j ->
  representsNat (plusForm a b) (i+j).
Proof.
  unfold representsNat, plusForm. simpl.
  rewrite <- (total_perm _ _ (ordered_perm _)),
    <- (Permutation_length (ordered_perm _)), total_app, app_length. lia.
Qed.
Lemma render_ok f m : representsNat f m -> val (render f) = m.
Proof.
  assert (I : forall d k, val (Nat.iter d Previous k) = val k - d).
  { induction d; intros k; simpl; [lia|rewrite IHd; lia]. }
  assert (S : forall xs c, val (fold_right Sum (Literal c) xs) = total xs + c).
  { induction xs; intro c; simpl; [lia|rewrite IHxs; lia]. }
  unfold representsNat, render. rewrite I, S. lia.
Qed.
Lemma atom_ok k : representsNat (readIn w (atom k)) (val k).
Proof.
  cbn [atom readIn concrete]. destruct (val k) as [|m] eqn:E; [apply constant_ok|].
  unfold representsNat. cbn [readIn Nat.eqb offset atoms length total]. lia.
Qed.
Lemma zero_ok f m : representsNat f m ->
  readIn w (testZero f) = (m =? 0).
Proof.
  intro R. pose proof (render_ok _ _ R) as E.
  unfold representsNat in R. unfold testZero.
  destruct (Z.ltb _ _) eqn:D.
  - apply Z.ltb_lt in D. simpl. symmetry. apply Nat.eqb_neq. lia.
  - apply Z.ltb_ge in D. destruct (atoms f).
    + simpl in *. symmetry. apply Nat.eqb_eq. lia.
    + cbn [readIn concrete]. now rewrite E.
Qed.
Lemma predecessor_ok f m : representsNat f m ->
  representsNat (readIn w (predecessorForm f)) (Nat.pred m).
Proof.
  intro R. unfold predecessorForm. rewrite read_then, (zero_ok _ _ R).
  destruct m; [apply constant_ok|]. unfold representsNat in *. cbn [readIn Nat.eqb offset atoms Nat.pred]. lia.
Qed.

Theorem normalize_correct k : representsNat (readIn w (normalize k)) (val k).
Proof.
  induction k; cbn [normalize]; rewrite ?read_then.
  - apply atom_ok.
  - apply constant_ok.
  - cbn [readIn denote]. rewrite <- (Nat.add_1_r (val k)). apply plus_ok; auto using constant_ok.
  - apply predecessor_ok. exact IHk.
  - cbn [readIn denote]. apply plus_ok; assumption.
  - replace (val (PayloadAt position k)) with (val (PayloadAt position (render (readIn w (normalize k))))).
    + apply atom_ok.
    + cbn [denote]. now rewrite (render_ok _ _ IHk).
Qed.
Theorem concrete_fixed q : restrict w q = w q.
Proof.
  destruct q as [t k]. unfold restrict, translate. rewrite read_then.
  pose proof (normalize_correct k) as H.
  destruct t; [apply zero_ok; exact H| | |]; cbn [readIn concrete];
    now rewrite (render_ok _ _ H).
Qed.
End Values.

(* Precompose every question with the same translation. We retain the
   ordered leaves, so the laws already proved for symbolic results
   transport without inspecting the syntax of any expression. *)
Fixpoint branch {A} (a : query A) (k : A -> plan) : plan :=
  match a with
  | Answer v => k v
  | Request q next => Ask q (fun b => branch (next b) k)
  end.
Fixpoint refinePlan a :=
  match a with
  | Leaf p => Leaf p
  | Ask q next => branch (translate q) (fun b => refinePlan (next b))
  end.
Lemma view_branch {A} w (a : query A) k :
  view w (branch a k) = view w (k (readIn w a)).
Proof. induction a; simpl; auto. Qed.
Theorem view_refine w a : view w (refinePlan a) = view (restrict w) a.
Proof.
  induction a as [|q f IH]; [reflexivity|].
  cbn [refinePlan]. rewrite view_branch, IH. reflexivity.
Qed.
Theorem concrete_refine n call a :
  view (concrete n call) (refinePlan a) = view (concrete n call) a.
Proof.
  rewrite view_refine. induction a as [|q f IH]; [reflexivity|].
  cbn [view]. now rewrite concrete_fixed, IH.
Qed.

Definition program e := refinePlan (rawProgram e).
Theorem concrete_result e n call b : legal call ->
  observePath (view (concrete n call) (program e)) = Some b ->
  (b = true <-> meets signature (evalIn call [] e (Num n))).
Proof. unfold program. rewrite concrete_refine. apply raw_concrete_result. Qed.

Print Assumptions linear_laws.
Print Assumptions equal_arguments.
Print Assumptions normalize_correct.
Print Assumptions concrete_fixed.
Print Assumptions view_refine.
Print Assumptions concrete_refine.
Print Assumptions concrete_result.
