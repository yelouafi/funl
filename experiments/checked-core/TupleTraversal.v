(* A structurally recursive family of three-place relations.

      R([], y, z)          if B(y,z)
      R(a::x, y, b::z)     if H([a],[b]), R(x,y,z)

   B and H are earlier tuple definitions. H preserves length. In reverse
   the first clause offers one group of answers at every depth. *)
Require Export TuplePatternAgreement.
Import ListNotations.

Record line := Line { intercept:nat; slope:nat }.
Definition atSize l n := intercept l + slope l * n.
(* A missing mode forbids the call. A missing upper bound makes no
   promise about the maximum number of answers. All runs are finite. *)
Record range := Range { minimum:line; maximum:option line }.
Definition Between l u := Range l (Some u).
Definition AtLeast l := Range l None.
Definition safetyOnly := AtLeast (Line 0 0).
Definition upperAt r n := option_map (fun u => atSize u n) (maximum r).
Definition boundsFor r n := Bounds (atSize (minimum r) n) (upperAt r n).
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
  cbn [flat_map extendEach length Nat.mul]. rewrite Forall_app,app_length,map_length,L.
  split; [split;[apply lift_solutions;auto|auto]|reflexivity].
Qed.

(* No recursive count premise needed, even if the two component upper bounds are None. *)
Theorem safe_from_components ds d w xs y :
  ok (inferTuples ds (baseCase d) w) = true ->
  ok (inferTuples ds (headCase d) w) = true ->
  Forall (validSolution w) (traverse ds d w xs y).
Proof.
  intros B H.
  destruct (inferTuples ds (baseCase d) w) as [l u|] eqn:E; [|discriminate].
  assert (Base : forall z, Forall (validSolution w) (offerBase ds d w z)).
  { intro z. exact (proj1 (offer_sound ds d w z _ _ E)). }
  induction xs as [|a xs IH]; [apply Base|].
  pose proof (tuple_sound ds (headCase d) w [a]) as S.
  destruct (inferTuples ds (headCase d) w) as [l' u'|]; [|discriminate].
  destruct S as [F _]. destruct (product_trace w _ _ F IH) as [T _].
  destruct w; [exact T|]. cbn [traverse]. apply Forall_app. auto.
Qed.

Definition components ds d w :=
  ok (inferTuples ds (baseCase d) w) = true /\
  ok (inferTuples ds (headCase d) w) = true.
Definition baseInput w (ys:list nat) :=
  match w with Forward => ys | Backward => [] end.
Definition sizeOfCall q :=
  match q with Join xs _ | Split xs => length xs end.
Definition wayOf q := match q with Join _ _ => Forward | Split _ => Backward end.
Definition answers ds d w xs := length (runTuples ds d w xs).
Definition stops ds d w zs :=
  match w with Forward => 0 | Backward => answers ds (baseCase d) w zs end.
Definition heads ds d w a := answers ds (headCase d) w [a].
Definition total ds d w xs y := length (traverse ds d w xs y).

Lemma empty_total ds d w y :
  total ds d w [] y = answers ds (baseCase d) w (baseInput w y).
Proof. unfold total,answers. cbn [traverse]. unfold offerBase. apply map_length. Qed.

(* A faulting head would contribute one fault, regardless of the tail.
   Prove the product law using the safety theorem first. *)
Lemma step_total ds d w a xs y : components ds d w ->
  total ds d w (a::xs) y =
  stops ds d w (a::xs) + heads ds d w a * total ds d w xs y.
Proof.
  intros [B H]. pose proof (safe_from_components ds d w xs y B H) as T.
  pose proof (tuple_sound ds (headCase d) w [a]) as S.
  destruct (inferTuples ds (headCase d) w); [|discriminate].
  destruct S as [F _]. destruct (product_trace w _ _ F T) as [_ E].
  destruct w; [exact E|]. unfold total. cbn [traverse].
  rewrite app_length. unfold offerBase. rewrite map_length. unfold oneStep. now rewrite E.
Qed.
Print Assumptions recursive_erasure.
Print Assumptions safe_from_components.
Print Assumptions step_total.
