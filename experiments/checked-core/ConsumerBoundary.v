(* A finite description for each program is possible. A fixed finite
   collection of test consumers for all programs is insufficient. *)
Require Import Sizes ContractLaws PathLaws CheckedCore.
From Coq Require Import List Arith Lia.
Import ListNotations.

Definition z := Lit (Num 0).
Definition p := Lit (Num 1).
Fixpoint zeros n := match n with 0 => z | S m => Or z (zeros m) end.
(* One always picks zero, but the unordered static result is Number. *)
Definition select a b := Then (One (Or z p)) (Cases (Number,single) a b).
Definition leftSearch n := select (zeros n) p.
Definition rightSearch n := select (leftSearch n) (Or z p).
Lemma same_runs n : runsSame (leftSearch n) (rightSearch n).
Proof.
  intros call env v. change (evalIn call env (leftSearch n) v =
    append (evalIn call env (leftSearch n) v) Done). now rewrite append_done.
Qed.

Lemma merge_id c : merge c c = c.
Proof. destruct c as [[| | |]|[| |]]; reflexivity. Qed.
Lemma either_id a : either a a = a.
Proof.
  destruct a as [| |c [l [h|]]]; try reflexivity;
    cbn [either]; rewrite merge_id; unfold hull; cbn [lo hi lift2];
    now rewrite Nat.min_id, ?Nat.max_id.
Qed.
Lemma select_row q a b G k x r : (forall y, infer q b G k y = r) ->
    infer q (select a b) G k x = either (infer q a G k Zero) r.
Proof.
  intro E. unfold select. cbn [infer]. rewrite !entry.
  unfold z,p. cbn [infer]. rewrite !all_entry.
  change (scale single
    (either (infer q a G k Zero) (either (infer q b G k Zero) (infer q b G k Pos))) =
    either (infer q a G k Zero) r).
  now rewrite scale_single, !E, either_id.
Qed.

Definition repeatEffect n a :=
  match a with
  | Stream c b => Stream c (B (S n * lo b) (option_map (Nat.mul (S n)) (hi b)))
  | _ => a
  end.
Lemma zeros_row q n G k x : infer q (zeros n) G k x = repeatEffect n (k Zero).
Proof.
  induction n.
  - cbn [zeros infer z]. rewrite all_entry. change (k Zero = repeatEffect 0 (k Zero)).
    destruct (k Zero) as [| |c [l [h|]]]; simpl; now rewrite ?Nat.add_0_r.
  - cbn [zeros infer z]. rewrite entry, IHn, all_entry.
    change (together (k Zero) (repeatEffect n (k Zero)) = repeatEffect (S n) (k Zero)).
    destruct (k Zero) as [| |c [l [h|]]]; try reflexivity;
      cbn [together repeatEffect]; now rewrite merge_id.
Qed.
Lemma left_row q n G k x :
  infer q (leftSearch n) G k x = either (repeatEffect n (k Zero)) (k Pos).
Proof.
  unfold leftSearch. rewrite (select_row _ _ _ _ _ _ (k Pos)), zeros_row; auto.
  intro y. apply all_entry.
Qed.
Lemma right_row q n G k x :
  infer q (rightSearch n) G k x =
    either (either (repeatEffect n (k Zero)) (k Pos)) (together (k Zero) (k Pos)).
Proof.
  unfold rightSearch. rewrite (select_row _ _ _ _ _ _ (together (k Zero) (k Pos))), left_row; auto.
  intro y. cbn [infer]. rewrite entry. unfold z,p. cbn [infer]. now rewrite !all_entry.
Qed.

Definition magnitude a :=
  match a with Stream _ (B _ (Some h)) => h | _ => 0 end.
(* For a finite maximum u at Zero and v at Pos the left maximum is
   max ((n+1)*u) v. The extra alternative u+v fits when v <= n.
   Infinite maxima and non-stream rows are covered separately. *)
Lemma hidden n a b : magnitude b <= n ->
  either (either (repeatEffect n a) b) (together a b) = either (repeatEffect n a) b.
Proof.
  assert (A : forall u v, v <= n ->
      max (max (S n * u) v) (u+v) = max (S n * u) v).
  { intros [|u] v H; nia. }
  destruct a as [| |c [l h]], b as [| |d [m k]]; try reflexivity;
    cbn [together either repeatEffect]; rewrite ?merge_id; unfold hull, plus, zero;
    cbn [lo hi]; intro H.
  - destruct k; cbn [lift2]; f_equal; f_equal; try nia; f_equal; nia.
  - destruct h; cbn [lift2 option_map]; f_equal; f_equal; try nia; f_equal; nia.
  - destruct h,k; cbn [lift2 option_map]; rewrite ?A by exact H; f_equal; f_equal; lia.
Qed.

Definition limitOf (ks : list table) :=
  fold_right (fun k m => max (magnitude (get k Pos)) m) 0 ks.
Lemma under_limit ks (k : table) : In k ks -> magnitude (k Pos) <= limitOf ks.
Proof.
  induction ks as [|a ks IH]; [easy|].
  intros [<-|H]; cbn [limitOf fold_right]; [apply Nat.le_max_l|].
  apply Nat.le_trans with (limitOf ks); auto using Nat.le_max_r.
Qed.
Lemma distinct q n : ~ sameTables q (leftSearch n) (rightSearch n).
Proof.
  intro E.
  set (k := Table (Stream (Exact Zero) single)
    (Stream (Exact Zero) (B 0 (Some (S n)))) Silent Silent).
  pose proof (f_equal (fun t : table => magnitude (t Zero)) (E [] k)) as H.
  cbv beta in H. rewrite left_row, right_row in H. unfold k, single, hull, plus in H.
  cbn in H. lia.
Qed.

Theorem no_fixed_probes q (ks : list table) : exists a b,
  runsSame a b /\
  (forall G k, In k ks -> infer q a G k = infer q b G k) /\
  ~ sameTables q a b.
Proof.
  exists (leftSearch (limitOf ks)), (rightSearch (limitOf ks)).
  split; [apply same_runs|]. split; [|apply distinct].
  intros G k K. apply table_ext. intro x. rewrite left_row, right_row.
  symmetry. apply hidden, under_limit, K.
Qed.
Print Assumptions no_fixed_probes.
