(* The same witnesses survive the move to exact sets. Any finite
   battery misses a difference, even with every first demand added.
   A closed source consumer distinguishes the public claims. *)
Require Import ContractLaws ConsumerBoundary OrderedProbes SetInterface SetRefinement.
From Coq Require Import List.
Import ListNotations.

Lemma same_zeros q n G x : setCircuit q (zeros n) G x = ordered q (zeros n) G x.
Proof. induction n; cbn [zeros setCircuit ordered]; now rewrite ?IHn. Qed.
Lemma same_left q n G x : setCircuit q (leftN n) G x = ordered q (leftN n) G x.
Proof. unfold leftN,choose,p. cbn [setCircuit ordered seqRows compile wire]. now rewrite same_zeros. Qed.
Lemma same_right q n G x : setCircuit q (rightN n) G x = ordered q (rightN n) G x.
Proof. unfold rightN,choose,p. cbn [setCircuit ordered seqRows compile wire]. now rewrite same_left. Qed.
Lemma same_counter q n G x :
    setCircuit q (counter n) G x = ordered q (counter n) G x.
Proof. destruct x; cbn [counter setCircuit ordered]; now rewrite ?same_zeros. Qed.
Theorem set_separates q n :
    SetTyped q [] Number (Then (leftN n) (counter n)) (asked n) /\
    ~ SetTyped q [] Number (Then (rightN n) (counter n)) (asked n).
Proof.
  destruct (source_separates q n) as [L R].
  split; [apply SetRefinement.set_retains,L|]. rewrite set_rules. intros T. apply R.
  intros D a V W. specialize (T D a V W).
  unfold result. cbn [setCircuit ordered] in *. unfold seqRows in *. rewrite same_right in T.
  rewrite (wire_ext _ _ _ (same_counter q n D)) in T. exact T.
Qed.

Theorem no_fixed_sets q (ks : list (atom -> views)) : exists a b,
    runsSame a b /\
    (forall G x k, snd (see (setCircuit q a G x) k) = snd (see (setCircuit q b G x) k)) /\
    (forall G x k, In k ks -> see (setCircuit q a G x) k = see (setCircuit q b G x) k) /\
    (exists f r, SetTyped q [] Number (Then a f) r /\ ~ SetTyped q [] Number (Then b f) r).
Proof.
  set (n := limitOf (map (asTable Exact) ks)).
  exists (leftN n),(rightN n). split; [apply same_execution|].
  assert (F : forall G x k, snd (see (setCircuit q (leftN n) G x) k) =
                            snd (see (setCircuit q (rightN n) G x) k)).
  { intros. apply first_ext. intro g. rewrite !see_first,same_left,same_right. apply scan_same. }
  split; [exact F|]. split; [|exists (counter n),(asked n); apply set_separates].
  intros G x k K. apply injective_projections; [|apply F].
  apply total_ext. intro g. rewrite !see_whole,same_left,same_right,full_left,full_right.
  symmetry. apply hidden.
  replace (magnitude (asTable g k Pos)) with (magnitude (asTable Exact k Pos)).
  - apply under_limit,in_map,K.
  - unfold asTable. rewrite !entry. destruct (fst (k Pos)); reflexivity.
Qed.
Print Assumptions set_separates.
Print Assumptions no_fixed_sets.
