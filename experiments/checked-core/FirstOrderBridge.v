(* Compare full ordered traces, including duplicates. The two
   interpreters share neither syntax nor the direction of execution. *)
Require Import TupleRotate TupleRecursiveChecks FirstOrderChecks.
Import ListNotations.

Lemma cuts_by_index xs :
  cuts xs = map (fun i => (firstn i xs, skipn i xs)) (seq 0 (S (length xs))).
Proof.
  induction xs as [|a xs IH]; [reflexivity|].
  change (([],a::xs)::map (extend a) (cuts xs) =
    ([],a::xs)::map (fun i => (firstn i (a::xs),skipn i (a::xs)))
                      (seq 1 (S (length xs)))).
  rewrite IH,map_map, <- (seq_shift _ 0), map_map. reflexivity.
Qed.

Definition wholeRow args z :=
  match z with
  | Built r => match readTuple r with
               | Some ys => Answer (args ++ [t ys]) | None => Fault end
  | _ => Fault
  end.
Definition partsRow xs z :=
  match z with
  | Parts p q => match readTuple p,readTuple q with
                 | Some u,Some v => Answer [t u;t v;t xs]
                 | _,_ => Fault end
  | _ => Fault
  end.
Theorem join_bridge xs ys :
  evaluate [append] 0 [t xs;t ys;None] =
    map (wholeRow [t xs;t ys]) (runRecursive appendLib appendRel (Join xs ys)).
Proof.
  change (execute [] appendBody [t xs;t ys;None] =
    map (wholeRow [t xs;t ys]) (runRecursive appendLib appendRel (Join xs ys))).
  rewrite join_run,append_forward. cbn [map wholeRow]. now rewrite read_ground.
Qed.
Theorem split_bridge xs :
  evaluate [append] 0 [None;None;t xs] =
    map (partsRow xs) (runRecursive appendLib appendRel (Split xs)).
Proof.
  change (execute [] appendBody [None;None;t xs] =
    map (partsRow xs) (runRecursive appendLib appendRel (Split xs))).
  rewrite split_run,cuts_by_index,append_backward,!map_map.
  apply map_ext. intro i. cbn [cutAt partsRow]. now rewrite !read_ground.
Qed.
Theorem rotate_bridge xs :
  oneResult [rotate;append] xs =
    map (wholeRow [t xs]) (runQuery rotationLibrary TupleRotate.rotate xs).
Proof.
  change (execute [execute [] appendBody] (code rotate) [t xs;None] =
    map (wholeRow [t xs]) (runQuery rotationLibrary TupleRotate.rotate xs)).
  rewrite rotate_result,rotate_order. unfold tuples,rotations.
  rewrite cuts_by_index,!map_map. apply map_ext. intro i.
  cbn [wholeRow]. now rewrite read_ground.
Qed.
Print Assumptions join_bridge.
Print Assumptions split_bridge.
Print Assumptions rotate_bridge.
