(* A reference for backward append. Pairs and decoding belong to the
   specification. The program itself uses only flat tuples. *)
Require Import Core Termination Tuples.
From Coq Require Import List Arith Lia.
Import ListNotations.

(* A pair can be represented in a flat tuple. Shift only the prefix
   and separate it from the untouched suffix by the first zero. *)
Definition parts := (list nat * list nat)%type.
Definition encode (p : parts) := map S (fst p) ++ 0 :: snd p.
Fixpoint decode (xs : list nat) : option parts :=
  match xs with
  | [] => None
  | 0 :: ys => Some ([],ys)
  | S h :: ys =>
      match decode ys with
      | None => None
      | Some (a,b) => Some (h::a,b)
      end
  end.
Lemma roundtrip p : decode (encode p) = Some p.
Proof.
  destruct p as [a b]. unfold encode. simpl. induction a; simpl; [reflexivity|].
  now rewrite IHa.
Qed.

Definition extend h (p : parts) : parts := (h :: fst p, snd p).
Fixpoint splits (xs : list nat) : list parts :=
  match xs with
  | [] => [([],[])]
  | h :: t => ([],xs) :: map (extend h) (splits t)
  end.
Fixpoint observe (ps : list parts) : trace :=
  match ps with
  | [] => Done
  | p :: rest => Give (Tup (encode p)) (observe rest)
  end.

(* Emit ([],input) before descending, then grow the prefix of each answer. *)
Definition atLeastOne := (Tuple,B 1 None).
Definition splitBody :=
  Or (LetIn (Lit (Num 0)) (ConsVar 0))
     (TupleCases (Tuple,many) (Fail Tuple)
       (LetIn (Then (Var 0) Inc) (Then Self (ConsVar 0)))).
Example splits_total : total Tuple atLeastOne splitBody = true.
Proof. reflexivity. Qed.
Example zeros_and_duplicates : run 3 splitBody (Tup [0;0]) =
  Give (Tup [0;0;0]) (Give (Tup [1;0;0]) (ret (Tup [1;1;0]))).
Proof. reflexivity. Qed.

Lemma extend_trace h ps :
  bind (observe ps) (consLocal [Num (S h); Num h] 0) =
  observe (map (extend h) ps).
Proof. induction ps; simpl; [reflexivity|now rewrite IHps]. Qed.

Theorem split_exact xs : forall n, length xs < n ->
  run n splitBody (Tup xs) = observe (splits xs).
Proof.
  unfold run. induction xs as [|h xs IH]; intros [|n] N; simpl in N; try lia.
  - reflexivity.
  - simpl. rewrite (IH n ltac:(lia)), extend_trace.
    assert (E : forall s, append s Done = s) by (induction s; simpl; congruence).
    now rewrite E.
Qed.

(* A malformed answer, fault or truncation fails the observation. *)
Fixpoint readSplits (s : trace) : option (list parts) :=
  match s with
  | Done => Some []
  | Give (Tup xs) rest =>
      match decode xs, readSplits rest with
      | Some p, Some ps => Some (p :: ps)
      | _, _ => None
      end
  | _ => None
  end.

Theorem decoded_splits xs n : length xs < n ->
  readSplits (run n splitBody (Tup xs)) = Some (splits xs).
Proof.
  intro N. rewrite split_exact by assumption.
  generalize (splits xs). intro ps. induction ps; [reflexivity|].
  simpl. now rewrite roundtrip, IHps.
Qed.

Theorem split_relation xs a b : In (a,b) (splits xs) <-> a ++ b = xs.
Proof.
  revert a b. induction xs as [|h xs IH]; intros a b.
  - destruct a; simpl; intuition congruence.
  - simpl. rewrite in_map_iff. split.
    + intros [E|[[c d] [E I]]].
      * inversion E; reflexivity.
      * unfold extend in E. simpl in E. inversion E; subst.
        simpl. now rewrite (proj1 (IH c b) I).
    + destruct a as [|k a]; simpl; intro E.
      * left. now rewrite E.
      * inversion E; subst. right. exists (a,b). split; [reflexivity|].
        apply IH. reflexivity.
Qed.

(* In order, every prefix length from 0 through length xs occurs once. *)
Theorem split_order xs : map (fun p => length (fst p)) (splits xs) = seq 0 (S (length xs)).
Proof.
  induction xs as [|h xs IH]; [reflexivity|].
  change (0 :: map (fun p : parts => length (fst p)) (map (extend h) (splits xs))
    = 0 :: seq 1 (S (length xs))).
  f_equal. rewrite map_map. rewrite <- (seq_shift (S (length xs)) 0).
  rewrite <- IH, map_map. reflexivity.
Qed.
Theorem split_reappend xs a b n : length a < n ->
  (In (a,b) (splits xs) <-> runIn [Tup b] n forwardAppend (Tup a) = ret (Tup xs)).
Proof.
  intro N. rewrite split_relation, forwardAppend_exact by assumption.
  unfold ret. split; congruence.
Qed.

(* Infer the exact cardinality before inspecting any input. Neither the
   decoded values nor the correctness proof above enter this analysis. *)
Definition splitIndex := indexCounts (compileSizes [] splitBody).
Example split_inferred : inferCounts Tuple atLeastOne [] splitBody = Some splitIndex.
Proof. reflexivity. Qed.

Theorem split_formula r : splitIndex r = exactly (S r).
Proof.
  apply (index_unique [] splitBody eq_refl (fun n => exactly (S n))).
  intros [|n]; [reflexivity|]. simpl.
  rewrite Nat.sub_0_r. unfold times, upperProduct, plus, exactly, single, lift2.
  simpl. now rewrite !Nat.mul_1_r, !Nat.add_0_r.
Qed.

Theorem split_count xs n : length xs < n ->
  size (run n splitBody (Tup xs)) = S (length xs).
Proof.
  intro N. exact (indexed_exact _ _ _ [] _ _ (Tup xs) n _ (Forall2_nil _)
    split_inferred I N (split_formula (length xs))).
Qed.

Print Assumptions split_exact.
Print Assumptions decoded_splits.
Print Assumptions split_order.
Print Assumptions split_count.
Print Assumptions split_reappend.
