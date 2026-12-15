(* Review 18. No fixed finite list of full consumers suffices, even
   given every first-answer demand. The distinguishing client is source code. *)
Require Import ContractLaws PathLaws ConsumerBoundary OrderedCore.
From Coq Require Import List Arith Lia.
Import ListNotations.

(* Running this always picks a on 0. In the abstract, Cases on 1 can
   pass either 0 or a positive predecessor to the inner Cases. *)
Definition choose a b :=
  Then p (Cases (Number,single) (Fail Number) (Cases (Number,single) a b)).
Definition leftN n := choose (zeros n) p.
Definition rightN n := choose (leftN n) (Or z p).

Lemma same_execution n : runsSame (leftN n) (rightN n).
Proof.
  intros call env x. change (evalIn call env (leftN n) x =
    append (evalIn call env (leftN n) x) Done). now rewrite append_done.
Qed.
Lemma zeros_full q n G x k :
    evalCircuit (ordered q (zeros n) G x) k = repeatEffect n (k Zero).
Proof.
  rewrite <- (zeros_row q n G k x).
  induction n; cbn [zeros z ordered compile evalCircuit infer]; rewrite ?entry, ?all_entry;
    now rewrite ?IHn.
Qed.
Lemma zeros_scan q n G x k :
    scan (ordered q (zeros n) G x) k = k Zero.
Proof.
  induction n; cbn [zeros z ordered compile scan]; now rewrite ?IHn, ?priority_same.
Qed.

Lemma full_left q n G x k :
    evalCircuit (ordered q (leftN n) G x) k =
    either (repeatEffect n (k Zero)) (k Pos).
Proof.
  change (either (evalCircuit (ordered q (zeros n) G Zero) k) (either (k Pos) (k Pos)) =
    either (repeatEffect n (k Zero)) (k Pos)).
  now rewrite zeros_full, either_id.
Qed.
Lemma full_right q n G x k :
    evalCircuit (ordered q (rightN n) G x) k =
    either (either (repeatEffect n (k Zero)) (k Pos)) (together (k Zero) (k Pos)).
Proof.
  change (either (evalCircuit (ordered q (leftN n) G Zero) k)
     (either (together (k Zero) (k Pos)) (together (k Zero) (k Pos))) =
    either (either (repeatEffect n (k Zero)) (k Pos)) (together (k Zero) (k Pos))).
  now rewrite full_left, either_id.
Qed.
Lemma scan_same q n G x k :
    scan (ordered q (leftN n) G x) k = scan (ordered q (rightN n) G x) k.
Proof.
  unfold rightN, leftN, choose, p, z.
  cbn [ordered compile seqRows wire scan classify]. rewrite !zeros_scan.
  destruct (k Zero) as [| |[[| | |]|[| |]] []], (k Pos) as [| |[[| | |]|[| |]] []]; reflexivity.
Qed.
Lemma separate q n : ~ sameOrdered q (leftN n) (rightN n).
Proof.
  intro E.
  set (k := Table (Stream (Exact Zero) single)
    (Stream (Exact Zero) (B 0 (Some (S n)))) Silent Silent).
  pose proof (f_equal magnitude (proj1 (E [] Zero) k)) as H.
  rewrite full_left, full_right in H. unfold k, single in H. cbn in H. lia.
Qed.

Theorem ordered_no_fixed_probes q (ks : list table) : exists a b,
    runsSame a b /\
    (forall G x k, scan (ordered q a G x) k = scan (ordered q b G x) k) /\
    (forall G x k, In k ks -> evalCircuit (ordered q a G x) k =
                           evalCircuit (ordered q b G x) k) /\
    ~ sameOrdered q a b.
Proof.
  exists (leftN (limitOf ks)), (rightN (limitOf ks)).
  split; [apply same_execution|]. split; [apply scan_same|]. split; [|apply separate].
  intros G x k K. rewrite full_left, full_right. symmetry. apply hidden, under_limit, K.
Qed.
Print Assumptions ordered_no_fixed_probes.

(* The missing probe has an ordinary source client. On zero it emits
   one zero. On positive input it emits n+1 zeros. *)
Definition counter n := Cases (Number,single) z (zeros n).
Definition exactN n := Stream (Exact Zero) (B n (Some n)).
Definition asked n := (Number, B 0 (Some (S n))).
Lemma counter_at q n G :
  interpret (ordered q (counter n) G) emit Zero = exactN 1 /\
  interpret (ordered q (counter n) G) emit Pos = exactN (S n).
Proof.
  split; [reflexivity|]. rewrite read_row.
  cbn [counter ordered evalCircuit]. rewrite !zeros_full, either_id.
  unfold emit. rewrite entry. unfold repeatEffect, exactN, single.
  cbn [lo hi option_map]. now rewrite Nat.mul_1_r.
Qed.
Lemma projected q n G x :
    result q G x (Then (leftN n) (counter n)) = exactN (S n) /\
    result q G x (Then (rightN n) (counter n)) =
      Stream (Exact Zero) (B (S n) (Some (S (S n)))).
Proof.
  destruct (counter_at q n G) as [A B]. unfold result. cbn [ordered].
  unfold seqRows. rewrite !wire_correct, full_left, full_right, A, B.
  unfold exactN, repeatEffect. cbn [lo hi option_map].
  rewrite Nat.mul_1_r, either_id. split; [reflexivity|].
  cbn. f_equal. unfold Sizes.hull, plus. cbn [hi lo lift2]. f_equal; [lia|f_equal;lia].
Qed.
Theorem source_separates q n :
  OrderedTyped q [] Number (Then (leftN n) (counter n)) (asked n) /\
  ~ OrderedTyped q [] Number (Then (rightN n) (counter n)) (asked n).
Proof.
  split.
  - intros G x _ _. rewrite (proj1 (projected q n G x)).
    split; [apply below_group; reflexivity|].
    unfold subcount, asked. cbn. now rewrite Nat.leb_refl.
  - intro T. specialize (T [] Zero (Forall2_nil _) eq_refl).
    rewrite (proj2 (projected q n [] Zero)) in T. destruct T as [_ H].
    change (S (S n) <=? S n = true) in H. apply Nat.leb_le in H. lia.
Qed.
Print Assumptions source_separates.
