Require Export FirstOrderDepth FirstOrderBindings FirstOrderResults.
Import ListNotations.

(* Even an external request must match a declared direction. The raw
   evaluator is still useful for testing rejected programs. *)
Definition verifyRequest ds i xs :=
  if check ds then
    match nth_error ds i with
    | None => None
    | Some d => find (fun m => if kindsEq (view typeOf xs) (inputs m)
                                then true else false) (modes d)
    end
  else None.
Theorem request_sound ds i xs m :
  verifyRequest ds i xs = Some m -> returns m (evaluate ds i xs).
Proof.
  unfold verifyRequest. destruct (check ds) eqn:C; [|discriminate].
  destruct (nth_error ds i) as [d|] eqn:D; [|discriminate].
  intro H. apply find_some in H as [I H].
  destruct (kindsEq _ _) as [A|]; [|discriminate]. eapply program_sound; eauto.
Qed.

Definition stalled := Def [unary] (Call Self [0;1]).
Definition rebuilt := Def [unary]
  (Cons 0 2 3 (Then (Cons 4 2 3 Done) (Call Self [4;1]))).
Definition badAccumulator := Def [joinMode]
  (Cons 0 3 4 (Then (Cons 5 3 1 Done) (Call Self [5;4;2]))).
Definition shorterAlias := Def [unary]
  (Either (Then (nilAt 0) (nilAt 1))
    (Cons 0 2 3 (Then (eqAt 3 4) (Call Self [4;1])))).
Definition joinOnly := Def [joinMode] appendBody.
Definition faulty := Do (Plus 0 0 1).
Example refused :
  check [stalled] = false /\
  oneResult [stalled] [1;2] = [Limit] /\
  check [rebuilt] = false /\
  check [badAccumulator] = false /\
  check [shorterAlias] = true /\
  check [Def [] Done] = false /\
  check [Def [Mode [ti;toList] (Some 1)] Fail] = false /\
  check [Def [unary;reduction] (nilAt 1)] = false /\
  check [Def [unary] Done] = false /\
  check [Def [unary] (eqAt 2 1)] = false /\
  check [Def [unary] (Either (nilAt 1) Done)] = false /\
  check [Def [unary] (Cons 1 2 3 Done)] = false /\
  check [Def [unary] (ap [1;1;0]);append] = false /\
  check [rotate;joinOnly] = false /\
  check [Def [unary] (Then Fail (ap [0;1]))] = false /\
  check [Def [unary] (Then Fail (ap [0;1]));append] = false /\
  check [Def [unary] (Then Fail (ap [2;3;0]));joinOnly] = true /\
  check [Def [unary] (Then Fail faulty)] = true /\
  check [Def [unary] (Then faulty Fail)] = false /\
  oneResult [Def [unary] (Then faulty Fail)] [] = [Fault].
Proof. vm_compute. repeat split. Qed.

Example interface_boundary :
  verifyRequest [append] 0 [None;None;t [1]] = Some splitMode /\
  verifyRequest [joinOnly] 0 [None;None;t [1]] = None /\
  verifyRequest [append] 0 [n 1;t [];None] = None /\
  verifyRequest [append] 0 [t [1];t [];t [1]] = None /\
  verifyRequest [sum] 0 [t [];None] = Some reduction /\
  verifyRequest [stalled] 0 [t [];None] = None /\
  evaluate [joinOnly] 0 [None;None;t [1]] = evaluate [append] 0 [None;None;t [1]].
Proof. vm_compute. repeat split. Qed.

(* Four arguments and two outputs. A single choice is shared across
   both outputs. Dropping a branch forgets only its bindings. *)
Definition share := Def [Mode [ti;ti;toList;toList] None]
  (Then (Either (eqAt 4 0) (eqAt 4 1)) (Then (eqAt 2 4) (eqAt 3 4))).
Definition dropped := Def [produces] (Either (Then (nilAt 1) Fail) (eqAt 0 1)).
Example isolation :
  check [share; dropped] = true /\
  evaluate [share] 0 [t [1];t [2];None;None] =
    [Answer [t [1];t [2];t [1];t [1]]; Answer [t [1];t [2];t [2];t [2]]] /\
  oneResult [dropped] [7] = ret [t [7];t [7]].
Proof. vm_compute. repeat split. Qed.
Print Assumptions request_sound.
Print Assumptions refused.
Print Assumptions interface_boundary.
Print Assumptions isolation.
