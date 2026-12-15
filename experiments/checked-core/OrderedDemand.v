(* Demand is a property of a producer together with its consumer.
   No restriction on the syntax or safety of the discarded suffix. *)
Require Import Safety Review7Checks FilterCoherence ContractLaws PathLaws
  Review15Checks OrderedSound OrderedLaws OrderedAnswers.
From Coq Require Import List.
Import ListNotations.

Theorem suffix_irrelevant a b k c : scan a k = Hit c true ->
    scan (Both a b) k = scan a k.
Proof. cbn [scan]. intros ->. reflexivity. Qed.

(* Even if the consumer filters a prefix of the original stream, a
   guaranteed hit after the consumer is enough. Cut is allowed. *)
Theorem ordered_suffix q a b f D x c :
    scan (ordered q (Then a f) D x) firstRow = Hit c true ->
    ordered q (One (Then (Or a b) f)) D x = ordered q (One (Then a f)) D x /\
    forall call env v, legalFor q call -> map classify env = D -> classify v = x ->
      evalIn call env (One (Then (Or a b) f)) v = evalIn call env (One (Then a f)) v.
Proof.
  intro E. split.
  - cbn [ordered seqRows wire]. unfold firstCircuit.
    rewrite (suffix_irrelevant _ _ _ c E). reflexivity.
  - intros call env v L V X. subst.
    pose proof (proj2 (ordered_sound q (Then a f) call L env v)
      firstRow ret (fun _ => eq_refl)) as K.
    rewrite E, bind_identity in K. cbn [evalIn] in K |- *. rewrite bind_choice.
    destruct (bind (evalIn call env a v) (evalIn call env f)); try reflexivity. discriminate.
Qed.

(* Two unconditional laws whose operational halves date to review 15. *)
Theorem first_input_context b C : context C ->
  runsSame (C (One (Or Input b))) (C Input) /\
  forall q, sameOrdered q (C (One (Or Input b))) (C Input).
Proof.
  intro X. split; [apply runs_context; auto using first_input_runs|].
  intro q. apply ordered_context; auto. intros G x. apply alike_single.
Qed.
Theorem first_literal_context b v C : context C ->
  runsSame (C (One (Or (Lit v) b))) (C (Lit v)) /\
  forall q, sameOrdered q (C (One (Or (Lit v) b))) (C (Lit v)).
Proof.
  intro X. split; [apply runs_context; auto using first_literal_runs|].
  intro q. apply ordered_context; auto. intros G x. apply alike_single.
Qed.
Print Assumptions ordered_suffix.
Print Assumptions first_input_context.
Print Assumptions first_literal_context.
