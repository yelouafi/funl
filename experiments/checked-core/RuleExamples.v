(* Programs the checker approves, and programs it must refuse. *)
Require Export RuleSound.
Import ListNotations.

Definition t xs := Some (Tup xs).
Definition n k := Some (Num k).
Definition ti := In_ Tuple.
Definition list' := Out (anything Tuple).
Definition num := Out (anything Number).
(* z has at least one element fewer than the measure *)
Definition shorter := Out (Info Tuple Any (Some 1)).
Definition nil x := Tell (Is x (Tup [])).
Definition cell z h t := Tell (Cell z h t).
Definition same x y := Tell (Same x y).

(* append(x, y, z), written in the usual order. 3 is a, 4 is t, 5 is r. *)
Definition appendRule :=
  Or (And (nil 0) (same 1 2))
     (And (cell 0 3 4) (And (cell 2 3 5) (Use Self [4;1;5]))).
Definition join2 := Promise [ti;ti;list'] (Some 0) Succeeds.
Definition cuts := Promise [list';list';ti] (Some 2) Iterates.
Definition append := Rel [join2;cuts] appendRule.
Definition into := Promise [ti;list'] (Some 0) Succeeds.
Definition reverseRule last :=
  Or last (And (cell 0 2 3) (And (Use Self [3;4])
     (And (nil 5) (And (cell 6 2 5) (Use (Earlier 0) [4;6;1]))))).
Definition reverse := Rel [into] (reverseRule (And (nil 0) (nil 1))).
Definition endless := Rel [into] (reverseRule No).
Definition filterZeros := Rel [into]
  (Or (And (nil 0) (nil 1))
      (And (cell 0 2 3) (Or (And (Tell (Zero 2 true)) (Use Self [3;1]))
                            (And (Tell (Zero 2 false)) (And (cell 1 2 4) (Use Self [3;4])))))).
Definition selectRule := And (cell 1 3 4)
   (Or (And (same 0 3) (same 2 4)) (And (cell 2 3 5) (Use Self [0;4;5]))).
Definition select1 := Rel [Promise [num;ti;shorter] (Some 1) Iterates] selectRule.
Definition permute := Rel [Promise [ti;list'] (Some 0) Iterates]
  (Or (And (nil 0) (nil 1))
      (And (Use (Earlier 0) [2;0;3]) (And (cell 1 2 4) (Use Self [3;4])))).
Definition palindrome := Rel [Promise [ti] None Decides] (Use (Earlier 0) [0;0]).
Definition lib := [palindrome;reverse;append].

Example approvals :
  approved [append] = true /\ approved lib = true /\ approved [filterZeros] = true /\
  approved [permute;select1] = true.
Proof. vm_compute. repeat split. Qed.
Example some_runs :
  runs [append] 0 [None;None;t [1;2]] =
    [Answer [t [];t [1;2];t [1;2]]; Answer [t [1];t [2];t [1;2]];
     Answer [t [1;2];t [];t [1;2]]] /\
  runs [permute;select1] 0 [t [1;2;3];None] = map (fun p => Answer [t [1;2;3];t p])
    [[1;2;3];[1;3;2];[2;1;3];[2;3;1];[3;1;2];[3;2;1]] /\
  runs lib 0 [t [1;2;1]] = ret [t [1;2;1]] /\
  runs lib 0 [t [1;2;2]] = [].
Proof. vm_compute. repeat split. Qed.

(* Counts. The endless reverse lost its base case and never answers. *)
Definition with_ e ps := Rel [Promise ps (Some 0) e].
Definition dropped := Or (And (nil 0) (nil 1))
  (And (cell 0 2 3) (And (Tell (Zero 2 true)) (Use Self [3;1]))).
Definition doubled := Or (And (nil 0) (nil 1)) (And (nil 0) (nil 1)).
Example counts_checked :
  approved [endless;append] = false /\
  approved [with_ Decides [ti;list'] (reverseRule No); append] = true /\
  approved [with_ Succeeds [ti;list'] dropped] = false /\
  approved [with_ Decides [ti;list'] dropped] = true /\
  approved [with_ Decides [ti;list'] doubled] = false /\
  approved [with_ Iterates [ti;list'] doubled] = true.
Proof. vm_compute. repeat split. Qed.

(* REVIEW-29, finding 1: four spellings of "y is the tail of x, p(y, y)" *)
Definition both' := Rel [Promise [ti;ti] (Some 0) Decides].
Definition step g := both' (Or (nil 0) g).
Example four_spellings :
  map (fun d => approved [d])
    [step (And (cell 0 2 3) (And (same 3 1) (Use Self [3;3])));
     step (And (cell 0 2 3) (And (same 3 1) (Use Self [1;1])));
     step (And (cell 0 2 3) (And (same 1 3) (Use Self [1;3])));
     step (And (cell 0 2 1) (Use Self [1;1]))] = [true;true;true;true].
Proof. vm_compute. reflexivity. Qed.

(* Sizes. A helper has to earn the claim that its result is shorter. *)
Definition noClaim := Rel [Promise [num;ti;list'] (Some 1) Iterates] selectRule.
Definition copy := Rel [Promise [ti;shorter] (Some 0) Succeeds] (same 0 1).
Example sizes_checked :
  approved [permute;noClaim] = false /\ approved [copy] = false.
Proof. vm_compute. split; reflexivity. Qed.

(* Equations wait, calls do not. *)
Definition rotateRule := And (Use (Earlier 0) [2;3;0]) (Use (Earlier 0) [3;2;1]).
Definition forwards := Rel [Promise [ti;list'] None Iterates] rotateRule.
Definition backwards := Rel [Promise [list';ti] None Iterates] rotateRule.
Definition interleave := Rel [join2]
  (Or (And (nil 0) (same 1 2)) (And (cell 0 3 4) (And (cell 2 3 5) (Use Self [1;4;5])))).
Definition stuck := Rel [into] (And (same 0 1) (cell 2 3 4)).
Definition loop := Rel [into] (Or (Use Self [0;1]) (same 0 1)).
Example refusals :
  approved [forwards;append] = true /\ approved [backwards;append] = false /\
  approved [interleave] = false /\
  approved [stuck] = false /\ runs [stuck] 0 [t [1];None] = [Fault] /\
  approved [loop] = false /\
  approved [Rel [] Yes] = false /\
  approved [Rel [into] (Use (Earlier 0) [0;1])] = false.
Proof. vm_compute. repeat split. Qed.

(* What approval means, for one program and every tuple *)
Corollary permutations_end xs : exists ys, runs [permute;select1] 0 [t xs;None] = map Answer ys.
Proof.
  destruct (promises_kept [permute;select1] 0 (Promise [ti;list'] (Some 0) Iterates) [t xs;None]
    ltac:(vm_compute; auto) eq_refl) as [H _].
  induction (runs _ _ _) as [|e es IH]; [exists []; reflexivity|].
  destruct (H e (or_introl eq_refl)) as [y [-> _]].
  destruct IH as [ys ->]; [intros; apply H; now right|]. now exists (y::ys).
Qed.
Print Assumptions permutations_end.
