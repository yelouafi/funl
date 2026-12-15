(* One step of syntactic inlining, with the original recursion contract.
   A body checked without locals can be used beneath any binder. *)
Require Import DisciplineChecks Review15Checks Review15Further CheckedCore.
From Coq Require Import List.
Import ListNotations.

Lemma inline_call q body (T : Typed q [] Number body q) G x k :
  matches Number x -> Derive q G x body k (feed (reply q) k).
Proof.
  intro X. specialize (T [] x (Forall2_nil _) X).
  assert (M : mapsSlots [] G Local) by (intros [|i] a E; discriminate).
  pose proof (substitute_rows _ _ _ _ _ _ T G Local M) as Hbody.
  rewrite (subst_identity body Local (fun _ => eq_refl)) in Hbody.
  unfold reply. destruct (hi (snd q)) as [[|n]|] eqn:E.
  { (* Even a raw, inconsistent lower bound cannot create a stream here. *)
    apply after_silent. apply principal in Hbody. apply principal.
    pose proof (canonical_infer q body G emit canonical_emit x).
    destruct q as [t [m h]]. cbn in E. subst h.
    destruct (infer (t, B m (Some 0)) body G emit x) as [| |c [l [[|h]|]]]; simpl in *; intuition (try discriminate);
      unfold subcount in *; simpl in *; destruct (Nat.leb m l); discriminate. }
  all: apply (postcompose _ _ _ _ _ _ Hbody k k); intro a; unfold emit;
    rewrite entry; cbn [feed over]; rewrite scale_single; apply precise_refl.
Qed.

Theorem unfolding_rows q body (T : Typed q [] Number body q) G x e k p :
  Derive q G x e k p -> Derive q G x (unfoldSelf body e) k p.
Proof.
  intro D. induction D; cbn [unfoldSelf];
    eauto 4 using DForget, DSub, DInput, DLit, DFail, DKeep, DDrop, DInc, DEmpty,
      DEach, DOr, DThen, DOne, DAll, DAssert, DZero, DPos, inline_call, DVar,
      DAdd, DLet, DNil, DCons, DPrepend.
Qed.

Theorem unfolding_preserves q body : Typed q [] Number body q ->
  forall e G x claim, Typed q G x e claim -> Typed q G x (unfoldSelf body e) claim.
Proof. intros T e G x claim D env y E X. apply unfolding_rows; auto. Qed.

(* Removing the empty-context premise would capture a fixed variable. *)
Example fixed_capture :
  Typed oneNum [Number] Number captured oneNum /\
  ~ Typed oneNum [Number] Number (unfoldSelf captured captured) oneNum /\
  runIn [Num 9] 2 captured (Num 1) = ret (Num 9) /\
  runIn [Num 9] 2 (unfoldSelf captured captured) (Num 1) = ret (Tup []).
Proof. rewrite <- !decide_typing. repeat split; discriminate. Qed.
Print Assumptions unfolding_preserves.
Print Assumptions fixed_capture.
