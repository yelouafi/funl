(* Compare the one three-place relation with the two separate programs
   of the ground model. Fuel belongs only to the latter. *)
Require Core Tuples Splits.
Require Import TupleRecursiveChecks TupleRecursiveAgreement.
Import ListNotations.

Definition asParts (p:Splits.parts) := Parts (ground (fst p)) (ground (snd p)).
Lemma same_order zs :
  runRecursive appendLib appendRel (Split zs) = map asParts (Splits.splits zs).
Proof.
  cbn [runRecursive]. induction zs as [|a zs IH]; [reflexivity|].
  cbn [traverse]. rewrite IH.
  change (Parts [] (ground (a::zs)) ::
    (map (prepend [Some a]) (map asParts (Splits.splits zs)) ++ []) =
    Parts [] (ground (a::zs)) :: map asParts (map (Splits.extend a) (Splits.splits zs))).
  rewrite app_nil_r,!map_map. reflexivity.
Qed.
Theorem ground_backward zs n : length zs < n ->
  option_map (map asParts) (Splits.readSplits (Core.run n Splits.splitBody (Core.Tup zs))) =
    Some (runRecursive appendLib appendRel (Split zs)).
Proof. intro H. rewrite Splits.decoded_splits by auto. now rewrite same_order. Qed.
Theorem ground_forward xs ys zs n : length xs < n ->
  (runRecursive appendLib appendRel (Join xs ys) = [Built (ground zs)] <->
   Core.runIn [Core.Tup ys] n Tuples.forwardAppend (Core.Tup xs) = Core.ret (Core.Tup zs)).
Proof.
  intro H. rewrite append_forward,Tuples.forwardAppend_exact by auto.
  split; intros E; injection E as D; [apply ground_inj in D|]; now rewrite D.
Qed.
Theorem split_lengths zs x y :
  In (Parts x y) (runRecursive appendLib appendRel (Split zs)) ->
  length x + length y = length zs.
Proof.
  intro H. destruct (reappend _ _ _ H) as [xs [ys [-> [-> E]]]].
  rewrite append_forward in E. injection E as D. apply ground_inj in D.
  unfold ground. rewrite !map_length, <- app_length, D. reflexivity.
Qed.
Print Assumptions ground_backward.
Print Assumptions ground_forward.
Print Assumptions split_lengths.
