Require Export FirstOrderExamples.
Import ListNotations.

Lemma unroll lib g fuel xs :
  unfoldAt lib g (S fuel) xs =
    bind (run (unfoldAt lib g fuel) lib g (enter xs))
                         (fun s => complete s (length xs)).
Proof. reflexivity. Qed.
Lemma eq_yes {X:Type} (x:value) (u v:X) :
  (if valueEq x x then u else v) = u.
Proof. destruct (valueEq x x); congruence. Qed.
(* Reduce a single layer of the interpreter, keeping recursive calls
   and value equality opaque until the induction hypothesis applies. *)
Ltac reduce_row :=
  cbv beta iota zeta delta [run perform expose build invoke equate setVar
    enter fresh write load save select separated distinct nth_error params complete bind ret
    orb flat_map existsb filter map nth app Nat.eqb Bool.eqb length seq
    andb negb t n appendBody eqAt nilAt numAt ap reverseBody code modes reverseAcc
    filterZeros tupleLength sum rotate rotateSuffix twiceTail];
  repeat rewrite eq_yes.
Theorem append_join lib xs ys fuel : length xs < fuel ->
  unfoldAt lib appendBody fuel [t xs;t ys;None] = ret [t xs;t ys;t (xs++ys)].
Proof.
  revert fuel. induction xs as [|a xs IH]; intros [|fuel] B; simpl in B; try lia.
  - rewrite unroll. reduce_row. reflexivity.
  - rewrite unroll. reduce_row.
    specialize (IH fuel ltac:(lia)). unfold appendBody,t,nilAt,eqAt in IH. rewrite IH.
    destruct (valueEq (Tup (a::xs)) (Tup [])); [discriminate|].
    reduce_row. reflexivity.
Qed.

Lemma join_run lib xs ys :
  execute lib appendBody [t xs;t ys;None] = ret [t xs;t ys;t (xs++ys)].
Proof. apply append_join. cbn [largest t]. lia. Qed.

Ltac process_tail a xs IH :=
  rewrite unroll; reduce_row;
  destruct (valueEq (Tup (a::xs)) (Tup [])); [discriminate|];
  cbv beta iota zeta delta [code sum tupleLength filterZeros reverseAcc
     twiceTail appendBody reverseBody nilAt numAt eqAt ap n t] in IH;
  rewrite IH; reduce_row.

Theorem length_result lib xs fuel : length xs < fuel ->
  unfoldAt lib (code tupleLength) fuel [t xs;None] = ret [t xs;n (length xs)].
Proof.
  revert fuel. induction xs as [|a xs IH]; intros [|fuel] B; simpl in B; try lia.
  - reflexivity.
  - specialize (IH fuel ltac:(lia)). process_tail a xs IH. rewrite Nat.add_1_r. reflexivity.
Qed.

Theorem sum_result lib xs fuel : length xs < fuel ->
  unfoldAt lib (code sum) fuel [t xs;None] = ret [t xs;n (fold_right Nat.add 0 xs)].
Proof.
  revert fuel. induction xs as [|a xs IH]; intros [|fuel] B; simpl in B; try lia.
  - reflexivity.
  - specialize (IH fuel ltac:(lia)). process_tail a xs IH. reflexivity.
Qed.

(* Two self calls on one path. This computes 2^length with exactly
   one numeric answer, despite the number of invocations. *)
Theorem twice_result lib xs fuel : length xs < fuel ->
  unfoldAt lib (code twiceTail) fuel [t xs;None] =
    ret [t xs;n (2 ^ length xs)].
Proof.
  revert fuel. induction xs as [|a xs IH]; intros [|fuel] B; simpl in B; try lia.
  - reflexivity.
  - specialize (IH fuel ltac:(lia)). process_tail a xs IH.
    rewrite IH. reduce_row.
    cbn [Nat.pow Nat.mul]. rewrite Nat.add_0_r. reflexivity.
Qed.

Theorem filter_result lib xs fuel : length xs < fuel ->
  unfoldAt lib (code filterZeros) fuel [t xs;None] =
    ret [t xs;t (filter (fun v => negb (v =? 0)) xs)].
Proof.
  revert fuel. induction xs as [|a xs IH]; intros [|fuel] B; simpl in B; try lia.
  - reflexivity.
  - specialize (IH fuel ltac:(lia)). destruct a as [|a]; rewrite unroll; reduce_row;
      match goal with |- context [valueEq ?v (Tup [])] => destruct (valueEq v (Tup [])); [discriminate|] end;
      cbv beta iota zeta delta [code filterZeros nilAt t] in IH;
      rewrite IH; reduce_row; reflexivity.
Qed.

Theorem accumulator_result lib xs ys fuel : length xs < fuel ->
  unfoldAt lib (code reverseAcc) fuel [t xs;t ys;None] =
    ret [t xs;t ys;t (rev xs ++ ys)].
Proof.
  revert fuel ys. induction xs as [|a xs IH]; intros [|fuel] ys B; simpl in B; try lia.
  - reflexivity.
  - specialize (IH fuel (a::ys) ltac:(lia)). cbn [rev]. rewrite <- app_assoc.
    process_tail a xs IH. reflexivity.
Qed.

Theorem reverse_result lib xs fuel : length xs < fuel ->
  unfoldAt (execute lib appendBody::lib) reverseBody fuel [t xs;None] =
    ret [t xs;t (rev xs)].
Proof.
  revert fuel. induction xs as [|a xs IH]; intros [|fuel] B; simpl in B; try lia.
  - reflexivity.
  - specialize (IH fuel ltac:(lia)). process_tail a xs IH.
    pose proof (join_run lib (rev xs) [a]) as J. unfold t,appendBody,nilAt,eqAt in J.
    rewrite J. reduce_row. reflexivity.
Qed.

Definition pair := (list nat * list nat)%type.
Definition extend a (c:pair) := (a::fst c,snd c).
Fixpoint cuts (xs:list nat) : list pair :=
  ([],xs) :: match xs with [] => [] | a::rest => map (extend a) (cuts rest) end.
Definition splitRow xs (c:pair) := Answer [t (fst c);t (snd c);t xs].
Ltac prep :=
  cbn [run perform expose build invoke equate setVar
    enter fresh write load save select separated distinct nth_error params complete bind ret
    flat_map existsb filter map nth app Nat.eqb Bool.eqb length seq negb andb orb
    t n appendBody eqAt nilAt numAt ap reverseBody code modes reverseAcc
    filterZeros tupleLength sum rotate rotateSuffix twiceTail fst snd splitRow extend rowFor].

Theorem append_split lib xs fuel : length xs < fuel ->
  unfoldAt lib appendBody fuel [None;None;t xs] = map (splitRow xs) (cuts xs).
Proof.
  revert fuel. induction xs as [|a xs IH]; intros [|fuel] B; simpl in B; try lia.
  - reflexivity.
  - rewrite unroll. prep.
    specialize (IH fuel ltac:(lia)). unfold t in IH. rewrite IH,!app_nil_r.
    cbn [cuts map]. f_equal. generalize (cuts xs). intro cs.
    induction cs as [|[x y] cs H]; [reflexivity|].
    prep. rewrite eq_yes. prep. f_equal; exact H.
Qed.

Lemma split_run lib xs :
  execute lib appendBody [None;None;t xs] = map (splitRow xs) (cuts xs).
Proof. apply append_split. cbn [largest t]. lia. Qed.
Definition turn (c:pair) := snd c ++ fst c.
Definition rotations xs := map turn (cuts xs).
Theorem rotate_result lib xs :
  execute (execute lib appendBody::lib) (code rotate) [t xs;None] =
    tuples xs (rotations xs).
Proof.
  unfold execute at 1. rewrite unroll. prep.
  rewrite split_run. unfold rotations,tuples.
  generalize (cuts xs). intro cs.
  induction cs as [|[x y] cs H]; [reflexivity|].
  prep. pose proof (join_run lib y x) as J. unfold t in J. rewrite J. prep. f_equal; exact H.
Qed.

Definition front (c:pair) := map (fun r => fst c ++ r) (rotations (snd c)).
Definition suffixTurns xs := flat_map front (cuts xs).
Theorem suffix_result xs : oneResult suffixLib xs = tuples xs (suffixTurns xs).
Proof.
  change (execute [execute [execute [] appendBody] (code rotate); execute [] appendBody]
     (code rotateSuffix) [t xs;None] = tuples xs (suffixTurns xs)).
  unfold execute at 1. rewrite unroll. prep. rewrite split_run.
  unfold suffixTurns,tuples. generalize (cuts xs). intro cs.
  induction cs as [|[x y] cs H]; [reflexivity|].
  cbn [flat_map front fst snd]. rewrite map_app. prep.
  pose proof (rotate_result [] y) as T. unfold t in T. cbn [code rotate] in T. rewrite T. unfold tuples,front. cbn [fst snd].
  generalize (rotations y). intro rs. induction rs as [|r rs IH]; [exact H|].
  prep. pose proof (join_run [] x r) as J. unfold t in J. rewrite J. prep. f_equal. exact IH.
Qed.

Lemma cuts_length xs : length (cuts xs) = S (length xs).
Proof. induction xs; simpl; auto. now rewrite map_length,IHxs. Qed.
Lemma front_length c : length (front c) = S (length (snd c)).
Proof. unfold front,rotations. now rewrite !map_length,cuts_length. Qed.
Lemma extend_length a cs :
  length (flat_map front (map (extend a) cs)) = length (flat_map front cs).
Proof.
  induction cs as [|c cs IH]; simpl; auto.
  rewrite !app_length,!front_length,IH. reflexivity.
Qed.
(* Count distinct cuts, keeping equal results. The triangular number is
   stated without division so that the arithmetic is over naturals. *)
Theorem suffix_count xs :
  2 * length (oneResult suffixLib xs) = (length xs + 1) * (length xs + 2).
Proof.
  rewrite suffix_result. unfold tuples,suffixTurns. rewrite map_length.
  induction xs as [|a xs IH]; [reflexivity|].
  cbn [cuts flat_map]. rewrite app_length,front_length,extend_length.
  cbn [length snd]. nia.
Qed.
Theorem rotate_count xs :
  length (oneResult [rotate;append] xs) = S (length xs).
Proof.
  change (length (execute [execute [] appendBody] (code rotate) [t xs;None]) = S (length xs)).
  rewrite rotate_result. unfold tuples,rotations. now rewrite !map_length,cuts_length.
Qed.
Print Assumptions append_join.
Print Assumptions append_split.
Print Assumptions reverse_result.
Print Assumptions length_result.
Print Assumptions sum_result.
Print Assumptions twice_result.
Print Assumptions filter_result.
Print Assumptions accumulator_result.
Print Assumptions rotate_result.
Print Assumptions rotate_count.
Print Assumptions suffix_result.
Print Assumptions suffix_count.
