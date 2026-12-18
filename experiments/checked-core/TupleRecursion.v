(* A structurally recursive family of three-place relations.

      R([], y, z)          if B(y,z)
      R(a::x, y, b::z)     if H([a],[b]), R(x,y,z)

   B and H are earlier tuple definitions. H preserves length. In reverse
   the first clause offers one group of answers at every depth. *)
Require Export TuplePatternAgreement.
Import ListNotations.

Record line := Line { intercept:nat; slope:nat }.
Definition atSize l n := intercept l + slope l * n.
Record range := Between { minimum:line; maximum:line }.
Definition boundsFor r n := Bounds (atSize (minimum r) n) (Some (atSize (maximum r) n)).
Record recursive := Recur {
  baseCase:tupleDefinition;
  headCase:tupleDefinition;
  forwardMode:option range;
  backwardMode:option range
}.
Definition claimFor d w :=
  match w with Forward => forwardMode d | Backward => backwardMode d end.

(* Forward takes the prefix and middle as inputs, and returns the whole.
   Backward takes the whole and returns two independent tuples. *)
Inductive request := Join (prefix middle:list nat) | Split (whole:list nat).
Inductive solution := Built (whole:frame) | Parts (prefix middle:frame) | Broken (e:issue).
Definition baseResult w a :=
  match a with
  | Fault e => Broken e
  | Give r => match w with Forward => Built r | Backward => Parts [] r end
  end.
Definition prepend h a :=
  match a with
  | Built z => Built (h++z)
  | Parts x y => Parts (h++x) y
  | Broken e => Broken e
  end.
Definition extendEach (tail:list solution) a :=
  match a with
  | Fault e => [Broken e]
  | Give h => map (prepend h) tail
  end.
Definition offerBase ds d w xs :=
  map (baseResult w) (runTuples ds (baseCase d) w xs).
Definition oneStep ds d w a tail :=
  flat_map (extendEach tail) (runTuples ds (headCase d) w [a]).
Fixpoint traverse ds d w (xs middle:list nat) : list solution :=
  match xs with
  | [] => offerBase ds d w (match w with Forward => middle | Backward => [] end)
  | a::rest =>
      let next := oneStep ds d w a (traverse ds d w rest middle) in
      match w with
      | Forward => next
      | Backward => offerBase ds d Backward xs ++ next
      end
  end.
Definition runRecursive ds d q :=
  match q with
  | Join xs ys => traverse ds d Forward xs ys
  | Split zs => traverse ds d Backward zs []
  end.

Theorem recursive_erasure ds ds' d d' q :
  map body ds = map body ds' ->
  rules (baseCase d) = rules (baseCase d') ->
  rules (headCase d) = rules (headCase d') ->
  runRecursive ds d q = runRecursive ds' d' q.
Proof.
  intros E B H. destruct q as [xs ys|xs]; cbn [runRecursive]; induction xs;
    cbn [traverse]; unfold offerBase,oneStep;
    try rewrite (tuple_erasure ds ds' (baseCase d) (baseCase d') _ _ E B);
    try rewrite (tuple_erasure ds ds' (headCase d) (headCase d') _ _ E H);
    congruence.
Qed.

(* All n are checked by comparing affine intercepts and slopes.
   At size zero the base must fit. At size n+1 the step contributes
   the head count times the contract at n, plus a base in reverse. *)
Definition extra w b := match w with Forward => 0 | Backward => b end.
Definition stepLine w b h l :=
  Line (extra w b + h * intercept l) (h * slope l).
Definition nextLine l := Line (intercept l + slope l) (slope l).
Definition lineLe a b := (intercept a <=? intercept b) && (slope a <=? slope b).
Definition inductiveBounds w bl bu hl hu r :=
  (intercept (minimum r) <=? bl) && (bu <=? intercept (maximum r)) &&
  lineLe (nextLine (minimum r)) (stepLine w bl hl (minimum r)) &&
  lineLe (stepLine w bu hu (maximum r)) (nextLine (maximum r)).
Definition checkRecurrence w b h r :=
  match b,h with
  | Problem e,_ | _,Problem e => Problem e
  | Bounds bl (Some bu), Bounds hl (Some hu) =>
      if inductiveBounds w bl bu hl hu r then exact 0 else Problem Inconclusive
  | _,_ => Problem Inconclusive
  end.
Definition sameWidth p := leftWidth p =? rightWidth p.
Definition checkRecursiveMode ds d w :=
  match claimFor d w with
  | None => exact 0
  | Some r => checkRecurrence w (inferTuples ds (baseCase d) w)
      (inferTuples ds (headCase d) w) r
  end.
Definition certifyRecursive ds d :=
  match forwardMode d,backwardMode d with
  | None,None => Problem MissingMode
  | _,_ => if forallb sameWidth (rules (headCase d)) then
      require (checkRecursiveMode ds d Forward) (checkRecursiveMode ds d Backward)
    else Problem Outside
  end.
Definition recursiveBounds ds d w n :=
  match certifyRecursive ds d with
  | Problem e => Problem e
  | _ => match claimFor d w with
         | None => Problem MissingMode
         | Some r => boundsFor r n end
  end.
Definition inferRecursive ds d q :=
  match q with
  | Join xs _ => recursiveBounds ds d Forward (length xs)
  | Split zs => recursiveBounds ds d Backward (length zs)
  end.

Lemma at_step w b h l n :
  atSize (stepLine w b h l) n = extra w b + h * atSize l n.
Proof. unfold atSize,stepLine; simpl. nia. Qed.
Lemma at_next l n : atSize (nextLine l) n = atSize l (S n).
Proof. unfold atSize,nextLine; simpl. nia. Qed.
Lemma at_le l u n : lineLe l u = true -> atSize l n <= atSize u n.
Proof.
  unfold lineLe,atSize. rewrite andb_true_iff,!Nat.leb_le. intros [A B]. nia.
Qed.
Lemma recurrence_step w bl bu hl hu r n :
  inductiveBounds w bl bu hl hu r = true ->
  atSize (minimum r) (S n) <= extra w bl + hl * atSize (minimum r) n /\
  extra w bu + hu * atSize (maximum r) n <= atSize (maximum r) (S n).
Proof.
  unfold inductiveBounds. rewrite !andb_true_iff. intros [[_ L] U].
  apply (at_le _ _ n) in L,U. rewrite at_step,at_next in L,U. auto.
Qed.

Definition validSolution w a :=
  match w,a with
  | Forward,Built z => full z = true
  | Backward,Parts x y => full x = true /\ full y = true
  | _,_ => False
  end.
Definition guarantees w b (t:list solution) :=
  match b with
  | Bounds l u => Forall (validSolution w) t /\ l <= length t /\ within u (length t)
  | Problem _ => True
  end.
Lemma offer_sound ds d w xs l u :
  inferTuples ds (baseCase d) w = Bounds l u ->
  guarantees w (Bounds l u) (offerBase ds d w xs).
Proof.
  intro H. pose proof (tuple_sound ds (baseCase d) w xs) as A. rewrite H in A.
  destruct A as [T B]. unfold offerBase. split; [|rewrite map_length;auto].
  rewrite Forall_map. eapply Forall_impl; [|exact T].
  intros [s|e] V; [destruct w; simpl; auto|contradiction].
Qed.
Lemma lift_solutions w h t : full h = true -> Forall (validSolution w) t ->
  Forall (validSolution w) (map (prepend h) t).
Proof.
  intros H T. rewrite Forall_map. eapply Forall_impl; [|exact T].
  intros [z|x y|e] A; destruct w; try contradiction;
    simpl in *; unfold full in *; rewrite forallb_app,H; simpl; tauto.
Qed.
Lemma product_trace w heads tail :
  Forall (clean closedTuple) heads -> Forall (validSolution w) tail ->
  Forall (validSolution w) (flat_map (extendEach tail) heads) /\
  length (flat_map (extendEach tail) heads) = length heads * length tail.
Proof.
  intros T V. induction T as [|[h|e] t H T [I L]]; [split;constructor| |contradiction].
  cbn [flat_map extendEach length Nat.mul]. rewrite Forall_app,app_length,map_length,L. split; [split;[apply lift_solutions;auto|auto]|reflexivity].
Qed.
Lemma step_sound ds d w a t hl hu l u :
  inferTuples ds (headCase d) w = Bounds hl (Some hu) ->
  guarantees w (Bounds l (Some u)) t ->
  guarantees w (Bounds (hl*l) (Some (hu*u))) (oneStep ds d w a t).
Proof.
  intros H [T [L U]]. pose proof (tuple_sound ds (headCase d) w [a]) as C.
  rewrite H in C. destruct C as [A [B D]].
  destruct (product_trace w _ _ A T) as [F E].
  split; [exact F|]. unfold oneStep. rewrite E. split; apply Nat.mul_le_mono; auto.
Qed.

Theorem traverse_sound ds d w r xs ys :
  claimFor d w = Some r -> ok (checkRecursiveMode ds d w) = true ->
  guarantees w (boundsFor r (length xs)) (traverse ds d w xs ys).
Proof.
  intros M C. unfold checkRecursiveMode in C. rewrite M in C.
  destruct (inferTuples ds (baseCase d) w) as [bl [bu|]|] eqn:B,
           (inferTuples ds (headCase d) w) as [hl [hu|]|] eqn:H; try discriminate.
  cbn [checkRecurrence] in C. destruct (inductiveBounds _ _ _ _ _ _) eqn:E; [|discriminate].
  induction xs as [|a xs IH].
  - pose proof (offer_sound ds d w (match w with Forward => ys | Backward => [] end)
        _ _ B) as [T [L U]].
    unfold inductiveBounds in E. rewrite !andb_true_iff,!Nat.leb_le in E.
    split; [exact T|]. cbn [boundsFor atSize length within] in *. unfold atSize. cbn [traverse]. lia.
  - pose proof (step_sound ds d w a _ _ _ _ _ H IH) as [T [L U]].
    destruct (recurrence_step _ _ _ _ _ _ (length xs) E) as [P Q].
    destruct w; cbn [extra] in *.
    + split; [exact T|]. cbn [traverse length within] in *. lia.
    + destruct (offer_sound ds d Backward (a::xs) _ _ B) as [A [D G]].
      cbn [traverse length]. split; [apply Forall_app;auto|].
      rewrite app_length. cbn [within] in *. lia.
Qed.
Lemma recursive_entry ds d w : ok (certifyRecursive ds d) = true ->
  forallb sameWidth (rules (headCase d)) = true /\ ok (checkRecursiveMode ds d w) = true.
Proof.
  unfold certifyRecursive. destruct (forwardMode d),(backwardMode d); try discriminate;
    destruct (forallb _ _) eqn:E; try discriminate; intros C;
    apply ok_require in C; destruct w;tauto.
Qed.
Theorem recursive_sound ds d q :
  guarantees (match q with Join _ _ => Forward | Split _ => Backward end)
    (inferRecursive ds d q) (runRecursive ds d q).
Proof.
  destruct q as [xs ys|xs]; cbn [inferRecursive runRecursive]; unfold recursiveBounds;
    destruct (certifyRecursive ds d) eqn:C; try exact I;
    [destruct (claimFor d Forward) as [r|] eqn:M|destruct (claimFor d Backward) as [r|] eqn:M];
    try exact I; apply traverse_sound; auto;
    eapply (proj2 (recursive_entry _ _ _ ltac:(rewrite C;auto))).
Qed.
Print Assumptions recursive_erasure.
Print Assumptions recursive_sound.
