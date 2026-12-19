Require Export FirstOrderSound.
Import ListNotations.

Definition nilAt x := Do (Literal x (Tup [])).
Definition numAt x n := Do (Literal x (Num n)).
Definition eqAt x y := Do (Equal x y).
Definition ti := InArg Tuple.
Definition toList := OutArg Tuple.
Definition joinMode := Mode [ti;ti;toList] (Some 0).
Definition splitMode := Mode [toList;toList;ti] (Some 2).
Definition unary := Mode [ti;toList] (Some 0).
Definition reduction := Mode [ti;OutArg Number] (Some 0).
Definition produces := Mode [ti;toList] None.

(* Arguments x, y, z. The same two equations handle both directions.
   Local 3 is the shared head, 4 and 5 the tails of x and z. *)
Definition appendBody :=
  Either (Then (nilAt 0) (eqAt 1 2))
    (Cons 0 3 4 (Cons 2 3 5 (Call Self [4;1;5]))).
Definition append := Def [joinMode; splitMode] appendBody.
Definition ap := Call (Earlier 0).

(* Call on the tail, then join the returned tuple with [head]. *)
Definition reverseBody :=
  Either (Then (nilAt 0) (nilAt 1))
    (Cons 0 2 3 (Then (Call Self [3;4])
      (Then (Cons 5 2 6 (nilAt 6)) (ap [4;5;1])))).
Definition reverse := Def [unary] reverseBody.

(* Dropping a zero still returns an answer. The answer can be empty. *)
Definition filterZeros := Def [unary]
  (Either (Then (nilAt 0) (nilAt 1))
    (Cons 0 2 3 (Either
      (Then (Do (IsZero 2 true)) (Call Self [3;1]))
      (Then (Do (IsZero 2 false)) (Cons 1 2 4 (Call Self [3;4])))))).

Definition tupleLength := Def [reduction]
  (Either (Then (nilAt 0) (numAt 1 0))
    (Cons 0 2 3 (Then (Call Self [3;4])
      (Then (numAt 5 1) (Do (Plus 4 5 1)))))).
Definition sum := Def [reduction]
  (Either (Then (nilAt 0) (numAt 1 0))
    (Cons 0 2 3 (Then (Call Self [3;4]) (Do (Plus 2 4 1))))).

(* Arguments remaining, accumulator, result. The accumulator grows.
   There is no requirement that their combined length decreases. *)
Definition reverseAcc := Def [joinMode]
  (Either (Then (nilAt 0) (eqAt 1 2))
    (Cons 0 3 4 (Then (Cons 5 3 1 Done) (Call Self [4;5;2])))).

Definition rotate := Def [produces] (Then (ap [2;3;0]) (ap [3;2;1])).
(* In [rotateSuffix;rotate;append], 0 is rotate and 1 is append.
   Local 2 keeps the prefix while the suffix passes through rotate. *)
Definition rotateSuffix := Def [produces]
  (Then (Call (Earlier 1) [2;3;0])
   (Then (Call (Earlier 0) [3;4]) (Call (Earlier 1) [2;4;1]))).
Definition suffixLib := [rotateSuffix; rotate; append].

(* Self may occur more than once in the same sequential path. *)
Definition twiceTail := Def [reduction]
  (Either (Then (nilAt 0) (numAt 1 1))
    (Cons 0 2 3 (Then (Call Self [3;4])
      (Then (Call Self [3;5]) (Do (Plus 4 5 1)))))).

Definition examples :=
  [twiceTail; reverseAcc; sum; tupleLength; filterZeros; reverse; append].
Theorem examples_checked : check examples = true /\ check suffixLib = true.
Proof. vm_compute. split; reflexivity. Qed.
Definition t xs := Some (Tup xs).
Definition n k := Some (Num k).
Definition oneResult ds xs := evaluate ds 0 [t xs; None].
Definition rowFor xs ys := Answer [t xs; t ys].
Definition tuples xs ys := map (rowFor xs) ys.
Example concrete :
  evaluate [append] 0 [t [1;2]; t [3]; None] =
    ret [t [1;2]; t [3]; t [1;2;3]] /\
  evaluate [append] 0 [None;None;t [1;2]] =
    [Answer [t [];t [1;2];t [1;2]]; Answer [t [1];t [2];t [1;2]];
     Answer [t [1;2];t [];t [1;2]]] /\
  oneResult [reverse;append] [1;2;3] = ret [t [1;2;3];t [3;2;1]] /\
  oneResult [filterZeros] [0;1;0;2] = ret [t [0;1;0;2];t [1;2]] /\
  oneResult [filterZeros] [0;0] = ret [t [0;0];t []] /\
  oneResult [tupleLength] [0;1;2;3] = ret [t [0;1;2;3];n 4] /\
  oneResult [sum] [0;1;2;3] = ret [t [0;1;2;3];n 6] /\
  evaluate [reverseAcc] 0 [t [1;2];t [7];None] = ret [t [1;2];t [7];t [2;1;7]] /\
  oneResult [twiceTail] [7;7;7] = ret [t [7;7;7];n 8] /\
  oneResult [rotate;append] [1;2;3] =
    tuples [1;2;3] [[1;2;3];[2;3;1];[3;1;2];[1;2;3]].
Proof. vm_compute. repeat split. Qed.

Example suffix_order :
  oneResult suffixLib [1;2;3] =
  tuples [1;2;3] [[1;2;3];[2;3;1];[3;1;2];[1;2;3];
                  [1;2;3];[1;3;2];[1;2;3];[1;2;3];[1;2;3];[1;2;3]] /\
  oneResult suffixLib [] = ret [t [];t []].
Proof. vm_compute. repeat split. Qed.
Print Assumptions examples_checked.
