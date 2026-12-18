(* Regression cases from REVIEW-24. The historical appendix exercises
   the monitor. These examples distinguish public execution from the
   monitor and check the revised evidence policy. *)
Require Import ModeChecks ModeEvidence.
Import ListNotations.

(* Finding 1. A mode that holds for the caller's value and not for every value. *)
Definition some := Or (Then (bindTo x 1) (bindTo y 1)) (bindTo x 1).
Definition inOut := Spec [true;false] 0 None.
Definition inIn := Spec [true;true] 0 None.
Example mode_for_every_input :
  run (program [Def Transparent [inOut;inIn] some]) (Call 0 [Lit 2; x]) fresh = [] /\
  certify [Def Transparent [inOut] some] = Problem OpenReturn /\
  monitored [Def Transparent [inOut] some] 0 [Some 1;None] = [row 1 1; Fault OpenReturn] /\
  program [Def Transparent [inOut] some] 0 [Some 1;None] = [row 1 1; Give [Some 1;None]] /\
  infer [Def Transparent [inIn] some] (Call 0 [Lit 2; x]) fresh = Problem MissingMode.
Proof. vm_compute. repeat split. Qed.

(* Finding 2. Hiding a body turns Accepted into Unproved. The read is reached
   only for 3, which this pick never gives. *)
Definition guarded := Then px (Then (bindTo x 3) (Read y)).
Example hiding_loses_evidence :
  infer [pick Transparent] guarded pair = exact 0 /\
  verdict (infer [pick Declared] guarded pair) = Unproved /\
  run (program [pick Declared]) guarded pair = [].
Proof. vm_compute. repeat split. Qed.

(* Finding 3. A true count that stays unproved. *)
Definition twice := Def Transparent [Spec [false] 2 (Some 2); test] (Then px px).
Example true_but_unproved :
  certify [twice; pick Transparent] = exact 0 /\
  verdict (certify [twice; pick Declared]) = Unproved /\
  program [twice; pick Declared] 0 fresh = [oneSlot 1; oneSlot 2].
Proof. vm_compute. repeat split. Qed.

(* Finding 4. The report words. *)
Definition unsupportedDef := Def Transparent [Spec [false] 0 None] (Invalid Comparison).
Example earliest_definition_wins :
  verdict (certify [dup; unsupportedDef]) = Unsupported /\
  verdict (certify [unsupportedDef; dup]) = Reject.
Proof. vm_compute. repeat split. Qed.
Example one_definition_blocks_every_query :
  infer [pick Transparent; dup] Skip [] = Problem CountViolation /\
  infer [dup; pick Transparent] (Call 1 [x]) fresh = Problem CountViolation.
Proof. vm_compute. repeat split. Qed.
Example unreached_constructs_are_accepted :
  infer [] (Then Fail (Invalid Comparison)) [] = exact 0 /\
  infer [pick Transparent] (Then (Then (bindTo x 3) px) (Invalid Comparison)) fresh = exact 0 /\
  verdict (infer [pick Transparent] (Then (Then (bindTo x 2) px) (Invalid Comparison)) fresh)
    = Unsupported.
Proof. vm_compute. repeat split. Qed.
Definition never v := Def v [Spec [false] 0 (Some 0)] Fail.
Example zero_maximum_skips_the_rest :
  infer [never Declared] (Then px (Read y)) pair = exact 0 /\
  infer [Def Declared [Spec [false] 0 (Some 1)] Fail] (Then px (Read y)) pair = Problem UncertainPath /\
  infer [pick Declared] (Then px (Read y)) pair = Problem BadRead /\
  infer [pick Declared] (Or guarded (Read x)) pair = Problem BadRead.
Proof. vm_compute. repeat split. Qed.
Example words_and_causes :
  infer [pick Transparent] (Call 0 [Slot 5]) fresh = Problem Aliased /\
  infer [] (Eq (Slot 5) (Lit 1)) fresh = Problem BadRead /\
  infer [pick Transparent] (Call 0 [x;y]) pair = Problem MissingMode /\
  infer [pick Transparent] (Call 3 [x]) fresh = Problem MissingMode /\
  infer [] (Eq (Lit 1) (Lit 1)) [] = Problem Outside.
Proof. vm_compute. repeat split. Qed.

(* Finding 5. The monitor reads the mode table. Execution ignores it. *)
Example only_the_monitor_reads_the_table :
  monitored [onlyOut Transparent] 0 [Some 1] = [Fault MissingMode] /\
  program [onlyOut Transparent] 0 [Some 1] = [oneSlot 1] /\
  program [pick Transparent] 0 [Some 1] = [oneSlot 1] /\
  run (program []) (Or (Read x) (bindTo x 1)) fresh = [Fault BadRead; oneSlot 1].
Proof. vm_compute. repeat split. Qed.

(* Finding 6. Agreement needs certification: an uncertified definition
   that faults in its general mode. *)
Definition linkDef :=
  Def Transparent [Spec [false;false] 0 None; Spec [true;true] 0 None] (Eq x y).
Example agreement_needs_certification :
  ok (certify [linkDef]) = false /\
  program [linkDef] 0 pair = [Fault FreshLink] /\
  program [linkDef] 0 [Some 1;Some 1] = [row 1 1].
Proof. vm_compute. repeat split. Qed.
(* A query may answer with unbound slots. A definition may not. *)
Example open_query :
  infer [] Skip pair = exact 1 /\ run (program []) Skip pair = [Give pair] /\
  certify [Def Transparent [Spec [false] 1 (Some 1)] Skip] = Problem OpenReturn.
Proof. vm_compute. repeat split. Qed.

(* Three successful tests for different numbers require at least three
   generated answers. A hidden call sees only the separate intervals,
   so it cannot discharge the read, even though no body can reach it. *)
Definition probe n := Call 0 [Lit n].
Definition guarded3 := Then (probe 1) (Then (probe 2) (Then (probe 3) (Read x))).
Example guarded3_report :
  infer [pick Declared] guarded3 fresh = Problem UncertainPath /\
  infer [pick Transparent] guarded3 fresh = exact 0 /\
  run (program [pick Declared]) guarded3 fresh = [].
Proof. vm_compute; repeat split. Qed.

Lemma gives_test d ds a :
  ok (certify (d::ds)) = true ->
  lookup (modes d) fresh = Some generate ->
  lookup (modes d) [Some a] = Some test ->
  program (d::ds) 0 [Some a] <> [] ->
  In (oneSlot a) (program (d::ds) 0 fresh).
Proof.
  intros C L R E.
  pose proof (mode_agreement d ds _ _ _ _ C L R
    ltac:(constructor; [left; auto|constructor])) as F.
  destruct (certified_modes d ds C _ _ R) as [A _].
  assert (I : In (oneSlot a) (program (d::ds) 0 [Some a])).
  { destruct (program (d::ds) 0 [Some a]) as [|[s|e] t]; try contradiction;
      inversion A as [|? ? H ?]; subst; [|contradiction].
    destruct H as [X _]. inversion X as [|u v l m K D]; subst.
    inversion D; subst. destruct K as [B|B]; [discriminate|subst]. left. reflexivity. }
  rewrite F in I. apply filter_In in I; tauto.
Qed.

Lemma one_test_fails d ds :
  ok (certify (d::ds)) = true ->
  lookup (modes d) fresh = Some generate ->
  lookup (modes d) [Some 0] = Some test ->
  program (d::ds) 0 [Some 1] = [] \/ program (d::ds) 0 [Some 2] = [] \/
  program (d::ds) 0 [Some 3] = [].
Proof.
  intros C L R.
  assert (G : forall a, program (d::ds) 0 [Some a] <> [] ->
          In (oneSlot a) (program (d::ds) 0 fresh)).
  { intro a. apply (gives_test d ds a C L). exact R. }
  destruct (list_eq_dec answerEq (program (d::ds) 0 [Some 1]) []) as [A|A]; auto.
  destruct (list_eq_dec answerEq (program (d::ds) 0 [Some 2]) []) as [B|B]; auto.
  destruct (list_eq_dec answerEq (program (d::ds) 0 [Some 3]) []) as [D|D]; auto.
  assert (N : NoDup [oneSlot 1;oneSlot 2;oneSlot 3]).
  { repeat constructor; simpl; intuition discriminate. }
  assert (S : incl [oneSlot 1;oneSlot 2;oneSlot 3] (program (d::ds) 0 fresh)).
  { intros r [<- | [<- | [<- | []]]]; apply G; auto. }
  pose proof (NoDup_incl_length N S) as H.
  destruct (certified_modes d ds C _ _ L) as [_ [_ T]].
  change (length (program (d::ds) 0 fresh) <= 2) in T.
  change (3 <= length (program (d::ds) 0 fresh)) in H. lia.
Qed.

Lemma stop f n g s : f 0 [Some n] = [] -> run f (Then (probe n) g) s = [].
Proof.
  intros E. change (bind (bind (f 0 [Some n]) (fun r=> unit (save s [Lit n] r))) (run f g) = []).
  rewrite E. reflexivity.
Qed.
Lemma continue d ds n g s :
  ok (certify (d::ds)) = true ->
  lookup (modes d) [Some n] = Some test ->
  run (program (d::ds)) g s = [] ->
  run (program (d::ds)) (Then (probe n) g) s = [].
Proof.
  intros C R E.
  destruct (certified_modes d ds C _ _ R) as [N _].
  set (f := program (d::ds)). fold f in N,E.
  change (bind (bind (f 0 [Some n]) (fun r=> unit (save s [Lit n] r))) (run f g) = []).
  rewrite bind_assoc. induction N as [|[r|e] t H T IH]; [reflexivity| |contradiction].
  change (bind (unit (save s [Lit n] r)) (run f g) ++ bind t (fun r => bind (unit (save s [Lit n] r)) (run f g)) = []).
  rewrite bind_unit,IH,app_nil_r. destruct r; exact E.
Qed.

Theorem impossible_read d ds :
  ok (certify (d::ds)) = true ->
  lookup (modes d) fresh = Some generate ->
  lookup (modes d) [Some 0] = Some test ->
  forall s, run (program (d::ds)) guarded3 s = [].
Proof.
  intros C L R s. unfold guarded3.
  destruct (one_test_fails d ds C L R) as [A|[A|A]].
  - apply stop,A.
  - apply continue; [exact C|exact R|apply stop,A].
  - apply continue; [exact C|exact R|]. apply continue; [exact C|exact R|apply stop,A].
Qed.
Print Assumptions impossible_read.

Theorem unproved_for_every_body d ds :
  ok (certify (d::ds)) = true ->
  visible d = Declared ->
  lookup (modes d) [Some 0] = Some test ->
  infer (d::ds) guarded3 fresh = Problem UncertainPath.
Proof.
  intros C V R. unfold infer.
  destruct (certify (d::ds)); [|discriminate].
  cbn [guarded3 probe inspect interfaces interfacesUsing exportMode].
  unfold exportMode. rewrite V.
  assert (U: forall n, lookup (modes d) [Some n] = Some test) by (intros; exact R).
  cbn [map load get]. now rewrite !U.
Qed.
Print Assumptions unproved_for_every_body.
