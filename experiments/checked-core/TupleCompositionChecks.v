(* Exercise the same sequence checker beyond the motivating example. *)
Require Import TupleRotate TupleRecursiveChecks TuplePatternChecks ModeChecks.
Require Import Review25Checks Review26Checks Review27Checks.
Import ListNotations.

Definition cutThenJoin := [Invoke 0 Backward; Invoke 0 Forward].
Definition reverseIntoNext := [Invoke 0 Backward; Exchange; Invoke 1 Forward].

(* Failure of one branch drops just that branch. In the first cut the
   suffix starts with 7, which the bit relation cannot consume. *)
Definition bitEntries := [appendEntry; Implement bitLib mapBits noHints].
Example independent_cuts :
  inferQuery bitEntries reverseIntoNext 3 = Flow Forward (Some 3) (Bounds 0 (Some 4)) /\
  runQuery bitEntries reverseIntoNext [7;0;1] =
    map (fun xs => Built (ground xs)) [[1;0;7]; [0;7;0]; [7;0;1]] /\
  runQuery rotationLibrary cutThenJoin [1;2] = repeat (Built (ground [1;2])) 3.
Proof. vm_compute. repeat split. Qed.

(* Two successes of a consumer remain adjacent for each cut. *)
Definition twiceEntries := [appendEntry; Implement appendLib twiceAppend noHints].
Example grouping :
  inferQuery twiceEntries reverseIntoNext 2 = Flow Forward (Some 2) (exact 6) /\
  runQuery twiceEntries reverseIntoNext [1;2] =
    map (fun xs => Built (ground xs)) [[1;2];[1;2];[2;1];[2;1];[1;2];[1;2]].
Proof. vm_compute. repeat split. Qed.

(* A length-changing base is legal. It inserts a 1 or 2 at the cut.
   The consumer count is known, but another split must forget its
   size-dependent upper bound. *)
Definition insertTag := Recur tag (copyAt 1) (Some (exactlyLine (Line 2 0))) None.
Definition tagEntries := [appendEntry; Implement [pick Declared;unchanged] insertTag noHints].
Definition insertAtCut := [Invoke 0 Backward;Invoke 1 Forward].
Example growing :
  inferQuery tagEntries insertAtCut 1 = Flow Forward None (exact 4) /\
  runQuery tagEntries insertAtCut [7] =
    map (fun xs => Built (ground xs)) [[1;7];[2;7];[7;1];[7;2]] /\
  inferQuery tagEntries (insertAtCut ++ [Invoke 0 Backward]) 1 =
    Flow Backward None (Bounds 4 None) /\
  length (runQuery tagEntries (insertAtCut ++ [Invoke 0 Backward]) [7]) = 12.
Proof. vm_compute. repeat split. Qed.

(* A dead clause with unequal widths must not obscure the size law. *)
Definition neverTag := Def Transparent [Spec [false] 0 (Some 0);Spec [true] 0 (Some 0)] Fail.
Definition deadTag := TuplesOf [fwd 1 1;back 1 1] [Pattern 0 0 Rest 0;Pattern 0 1 Rest 1].
Definition paddedAppend := Implement [unchanged;neverTag]
  (Recur deadTag (copyAt 0) (forwardMode appendRel) (backwardMode appendRel)) noHints.
Definition swapEntry := Implement swapLib swappedSuffix noHints.
Theorem same_clients p n :
  inferQuery [paddedAppend] p n = inferQuery rotationLibrary p n /\
  inferQuery [swapEntry] p n = inferQuery rotationLibrary p n.
Proof. split; apply interface_only; vm_compute; reflexivity. Qed.
Example same_contract_different_answers :
  runQuery [swapEntry] [Invoke 0 Backward] [1;2] <>
  runQuery rotationLibrary [Invoke 0 Backward] [1;2].
Proof. vm_compute. discriminate. Qed.

(* The private induction invariant proves zero. The interface promises
   only zero to one, and the client must not recover the private fact. *)
Definition silentEntries := [appendEntry;Implement appendLib silentTwice zeroJoin].
Example private_stays_private :
  inferQuery silentEntries reverseIntoNext 3 = Flow Forward (Some 3) (Bounds 0 (Some 4)) /\
  runQuery silentEntries reverseIntoNext [1;2;3] = [] /\
  multiplicity (inferQuery [appendEntry;Implement appendLib silentTwice noHints]
                 reverseIntoNext 3) = Problem Inconclusive.
Proof. vm_compute. repeat split. Qed.

(* No implicit switch of mode, even for the same executable body. *)
Definition splitOnly := Implement appendLib
  (Recur (copyAt 0) (copyAt 0) None (backwardMode appendRel)) noHints.
Definition noCuts := Implement appendLib
  (Recur (TuplesOf [back 0 0] []) (copyAt 0) None (Some noneEver)) noHints.
Definition optionalCuts := Implement alphabet (stop 1) noHints.
Example reachability :
  multiplicity (inferQuery [splitOnly] rotate 2) = Problem MissingMode /\
  multiplicity (inferQuery [optionalCuts] rotate 2) = Problem UncertainPath /\
  multiplicity (inferQuery [noCuts] rotate 2) = exact 0 /\
  runQuery [noCuts] rotate [1;2] = [] /\
  multiplicity (inferQuery [] [Invoke 0 Backward] 0) = Problem Outside /\
  multiplicity (inferQuery rotationLibrary [Exchange] 2) = Problem WrongShape /\
  runQuery rotationLibrary [Exchange;Invoke 0 Backward] [1;2] = [Broken WrongShape] /\
  send (map runEntry rotationLibrary) (Invoke 0 Forward) (Parts [None] []) = [Broken BadRead].
Proof. vm_compute. repeat split. Qed.
Theorem modes_erased p xs : runQuery [splitOnly] p xs = runQuery rotationLibrary p xs.
Proof. apply query_erasure. repeat constructor. Qed.
Print Assumptions same_clients.
Print Assumptions modes_erased.
