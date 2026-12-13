(* Interpret Self from the very contract being checked. No change to
   Core.evalIn. A finite upper bound gives a finite complete set of
   observations at each key. Without a cap we expose a prefix and mark
   any further answers as a hole, never as exhaustion or a cutoff. *)
Require Import Core Relational CallPaths SharedWorlds Safety.
From Coq Require Import List Arith Bool Lia.
Import ListNotations.

Definition finishAt low i paused :=
  if negb (low <=? i) || paused then Pause else End.
Definition emitSlot u k i tail :=
  let number := Scalar (PayloadAt i k) in
  match u with
  | Number => liftPath (Emit number) tail
  | Tuple => liftPath (Emit OpaqueTuple) tail
  | Any => Ask (TupleAt i,k) (fun b =>
      liftPath (Emit (if b then OpaqueTuple else number)) tail)
  end.

Fixpoint slots (q : spec) k paused i remaining :=
  let stopHere := Leaf (finishAt (lo (snd q)) i paused) in
  match remaining with
  | 0 =>
      match hi (snd q) with
      | Some _ => stopHere
      | None => Ask (AnswersAt i,k) (fun more => if more then Leaf Hole else stopHere)
      end
  | S d => Ask (AnswersAt i,k) (fun more =>
      if more then emitSlot (fst q) k i (slots q k paused (S i) d)
      else stopHere)
  end.
Definition window b := match hi b with Some h => h | None => S (lo b) end.
Definition readFor q k :=
  Ask (Pauses,k) (fun paused => slots q k paused 0 (window (snd q))).
Definition lookupFor q k :=
  splitKey k (readFor q (Literal 0)) (fun j => readFor q (increment j)).
Definition planFor q e :=
  refinePlan (compileWith (lookupFor q) e [] (Scalar Initial)).

(* The old six replies are exactly the optional instance. *)
Lemma optional_reader k : lookupFor signature k = lookupCall k.
Proof. reflexivity. Qed.
Lemma optional_plan e : planFor signature e = program e.
Proof. reflexivity. Qed.

Lemma suffix_step i s v r : suffix i s = Give v r -> suffix (S i) s = r.
Proof.
  revert s. induction i; intros s H; [simpl in H; now subst|].
  destruct s; try discriminate. apply IHi. exact H.
Qed.

Section Reader.
Variable n : nat.
Variable call : value -> trace.
Local Notation w := (concrete n call).
Local Notation val := (denote n call).
Local Notation D := (describes n call).
Lemma emitSlot_ok u k i t v r :
  suffix i (call (Num (val k))) = Give v r -> has u v ->
  D (view w t) r -> D (view w (emitSlot u k i t)) (Give v r).
Proof.
  intros E H R. destruct u, v; try contradiction; cbn [emitSlot view concrete];
    rewrite ?E, view_lift; apply dEmit; auto;
    cbn [represents denote]; now rewrite E.
Qed.

Lemma slots_ok q k d : forall i s,
  suffix i (call (Num (val k))) = s ->
  safe (fst q) s ->
  (complete s -> lo (snd q) <= i + size s) ->
  (match hi (snd q) with Some _ => size s <= d | None => True end) ->
  D (view w (slots q k (endsCut s) i d)) s.
Proof.
  induction d as [|d IH]; intros i s E A L H.
  - cbn [slots]. destruct (hi (snd q)); destruct s; try contradiction;
      try (simpl in H; lia); cbn [view concrete]; rewrite ?E; try constructor.
    all: try solve [unfold finishAt; destruct (lo (snd q) <=? i); constructor].
    all: specialize (L I); unfold finishAt; simpl in *;
      rewrite (proj2 (Nat.leb_le _ _) (ltac:(lia) : lo (snd q) <= i)); constructor.
  - cbn [slots view concrete]. rewrite E.
    destruct s as [| | |v r]; try contradiction.
    + specialize (L I). unfold finishAt. simpl in *.
      rewrite (proj2 (Nat.leb_le _ _) (ltac:(lia) : lo (snd q) <= i)). constructor.
    + unfold finishAt. destruct (lo (snd q) <=? i); constructor.
    + destruct A as [V R]. apply (emitSlot_ok _ _ _ _ _ _ E V).
      apply (IH (S i) r); auto.
      * eapply suffix_step; exact E.
      * intro C. specialize (L C). simpl in L. lia.
      * destruct (hi (snd q)); simpl in *; auto; lia.
Qed.
Lemma readFor_ok q k : meets q (call (Num (val k))) ->
  D (view w (readFor q k)) (call (Num (val k))).
Proof.
  intros [A [L H]]. cbn [readFor view concrete]. apply slots_ok; auto.
  unfold window, capped in *. destruct (hi (snd q)); auto.
Qed.
Lemma lookupFor_ok q (L : legalFor q call) k :
  D (view w (lookupFor q k)) (call (Num (val k))).
Proof.
  replace (call (Num (val k))) with
    (match val k with 0 => call (Num 0) | S m => call (Num (S m)) end)
    by now destruct (val k).
  unfold lookupFor. apply (split_ok _ _ k _ _ _ (fun m => call (Num (S m)))).
  - intros _. apply (readFor_ok q (Literal 0)). apply L. exact I.
  - intro j. rewrite <- increment_ok. apply readFor_ok. apply L. exact I.
Qed.
Theorem planFor_sound q e : legalFor q call ->
  D (view w (planFor q e)) (evalIn call [] e (Num n)).
Proof.
  intro L. unfold planFor. rewrite concrete_refine.
  apply compileWith_sound; [apply lookupFor_ok; auto|constructor|reflexivity].
Qed.
End Reader.

(* Check the entire observed prefix. A type error or an exceeded cap
   is final even before a hole. Only End enforces the lower bound. *)
Definition fitsItem u v :=
  subtype (match v with Scalar _ => Number | OpaqueTuple => Tuple end) u.
Definition underCap b i := match hi b with None => true | Some h => i <=? h end.
Fixpoint inspect (q : spec) i p : option bool :=
  if underCap (snd q) i then
    match p with
    | End => Some (lo (snd q) <=? i)
    | Pause => Some true
    | Fault => Some false
    | Hole => None
    | Emit v t => if fitsItem (fst q) v then inspect q (S i) t else Some false
    end
  else Some false.
Definition atCount (q : spec) i s :=
  safe (fst q) s /\
  (complete s -> lo (snd q) <= i + size s) /\
  capped (hi (snd q)) (i + size s).
Lemma cap_iff b i : underCap b i = true <-> capped (hi b) i.
Proof. unfold underCap, capped. destruct (hi b); [apply Nat.leb_le|tauto]. Qed.
Lemma fitsItem_iff n call v x u : represents n call v x ->
  (fitsItem u v = true <-> has u x).
Proof. destruct v,x,u; simpl; intuition discriminate. Qed.

Lemma inspect_ok n call p s q : describes n call p s ->
  forall i b, inspect q i p = Some b -> (b = true <-> atCount q i s).
Proof.
  intro M. induction M; intros i b Obs; cbn [inspect] in Obs;
    destruct (underCap (snd q) i) eqn:C.
  all: try solve [
    rewrite <- Bool.not_true_iff_false, cap_iff in C;
    inversion Obs; subst; unfold atCount, capped in *;
    destruct (hi (snd q)); simpl in *; intuition (try discriminate; lia)].
  all: apply cap_iff in C; try discriminate.
  - inversion Obs; subst. unfold atCount. simpl. rewrite Nat.add_0_r, Nat.leb_le. tauto.
  - inversion Obs; subst. unfold atCount. simpl. rewrite Nat.add_0_r. tauto.
  - inversion Obs; subst. unfold atCount. simpl. intuition discriminate.
  - pose proof (fitsItem_iff n call x v (fst q) H) as T.
    destruct (fitsItem (fst q) x) eqn:F.
    + rewrite (IHM _ _ Obs). unfold atCount. simpl. rewrite Nat.add_succ_r. tauto.
    + inversion Obs; subst. unfold atCount. simpl. intuition discriminate.
Qed.

Definition outcome q e w := inspect q 0 (view w (planFor q e)).
Lemma outcome_ok q e n call b : legalFor q call ->
  outcome q e (concrete n call) = Some b ->
  (b = true <-> meets q (evalIn call [] e (Num n))).
Proof.
  intros L H. exact (inspect_ok _ _ _ _ q (planFor_sound n call q e L) 0 b H).
Qed.
Lemma optional_observation p : inspect signature 0 p = observePath p.
Proof. destruct p as [| | | |[k|] [| | | |u t]]; try reflexivity; destruct u,t; reflexivity. Qed.

(* A concrete trace has no holes. This projection supports replay even
   when a symbolic tuple inspection was opaque. *)
Fixpoint quoteTrace s :=
  match s with
  | Done => End | Cut => Pause | Wrong => Fault
  | Give v t => Emit (match v with Num n => Scalar (Literal n) | _ => OpaqueTuple end)
                      (quoteTrace t)
  end.
Lemma quote_ok s : describes 0 (fun _ => Cut) (quoteTrace s) s.
Proof. induction s; simpl; constructor; auto. destruct v; constructor. Qed.
Lemma quote_total q s : forall i, exists b, inspect q i (quoteTrace s) = Some b.
Proof.
  induction s; intro i; cbn [quoteTrace inspect]; destruct (underCap _ _); eauto.
  destruct (fitsItem _ _); eauto.
Qed.
Definition meetsb q s := match inspect q 0 (quoteTrace s) with Some true => true | _ => false end.
Theorem meetsb_spec q s : meetsb q s = true <-> meets q s.
Proof.
  destruct (quote_total q s 0) as [b B]. unfold meetsb. rewrite B.
  destruct b.
  all: exact (inspect_ok _ _ _ _ q (quote_ok s) 0 _ B).
Qed.
Definition passes q p :=
  match inspect q 0 p with Some true => true | _ => false end.
Definition provedByPlan q e := allPaths (passes q) blank (planFor q e).
Lemma plan_approval q e : provedByPlan q e = true <->
  forall w, outcome q e w = Some true.
Proof.
  unfold provedByPlan. rewrite allPaths_spec. unfold passes, outcome. split.
  - intros H w. specialize (H w (fun q b E => ltac:(discriminate))).
    destruct (inspect _ _ _) as [[|]|]; congruence.
  - intros H w A. now rewrite H.
Qed.
Theorem plan_obligation q e : provedByPlan q e = true -> obligation q e.
Proof.
  rewrite plan_approval. intros P call L [n|xs] X; [|contradiction].
  exact (proj1 (outcome_ok q e n call true L (P _)) eq_refl).
Qed.

Print Assumptions optional_plan.
Print Assumptions planFor_sound.
Print Assumptions outcome_ok.
Print Assumptions optional_observation.
Print Assumptions meetsb_spec.
Print Assumptions plan_obligation.
