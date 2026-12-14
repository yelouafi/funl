(* Only external call contracts can introduce a zero upper bound.
   Normalizing that source suffices throughout the inferred tables. *)
Require Import Core StreamInclusion Classes ClassTyping ClassPrincipal ClassComposition.
From Coq Require Import List Bool Arith Lia.
Import ListNotations.

Definition canonical p :=
  match p with Stream _ b => hi b <> Some 0 | _ => True end.
Definition canonicalTable (k : table) := forall a, canonical (k a).
Lemma canonical_emit : canonicalTable emit.
Proof. intros [| | |]; discriminate. Qed.
Lemma canonical_either p r : canonical p -> canonical r -> canonical (either p r).
Proof.
  destruct p as [| |c [l [[|h]|]]], r as [| |d [n [[|m]|]]]; simpl;
    intuition discriminate.
Qed.
Lemma canonical_together p r : canonical p -> canonical r -> canonical (together p r).
Proof.
  destruct p as [| |c [l [[|h]|]]], r as [| |d [n [[|m]|]]]; simpl;
    intuition discriminate.
Qed.
Lemma canonical_scale b p : hi b <> Some 0 -> canonical p -> canonical (scale b p).
Proof.
  destruct b as [l [[|h]|]], p as [| |c [n [[|m]|]]]; simpl; intuition discriminate.
Qed.
Lemma canonical_feed p k : canonical p -> canonicalTable k -> canonical (feed p k).
Proof.
  intros P K. destruct p; try exact I. apply canonical_scale; [exact P|].
  destruct c as [a|[| |]]; cbn [over]; auto using canonical_either.
Qed.
Lemma canonical_once p : canonical p -> canonical (once p).
Proof. destruct p as [| |c [l [[|h]|]]]; simpl; intuition discriminate. Qed.
Lemma canonical_ensure p : canonical (ensure p).
Proof. destruct p; try exact I. unfold ensure. destruct (subcount b single); [discriminate|exact I]. Qed.
Lemma canonical_gather p : canonical (gather p).
Proof.
  destruct p; [exact I|discriminate|]. unfold gather.
  destruct (subtype (coarse c) Number); [discriminate|exact I].
Qed.
Lemma canonical_reply q : canonical (reply q).
Proof. unfold reply. destruct (hi (snd q)) as [[|n]|] eqn:H; [exact I| |]; simpl; congruence. Qed.
Lemma canonical_infer q e : forall G k, canonicalTable k -> canonicalTable (infer q e G k).
Proof.
  induction e; intros G k K x; rewrite ?infer_let; cbn [infer]; rewrite ?entry, ?all_entry.
  - apply K.
  - apply K.
  - exact I.
  - destruct x; try exact I; apply K.
  - destruct x; try exact I; apply K.
  - destruct x; try exact I. apply canonical_scale; [discriminate|apply canonical_either;apply K].
  - apply canonical_together; [apply IHe1|apply IHe2]; exact K.
  - apply IHe1; auto.
  - apply canonical_feed; auto. apply canonical_once, IHe, canonical_emit.
  - apply canonical_feed; auto using canonical_gather.
  - apply canonical_feed; auto using canonical_ensure.
  - destruct x; try exact I; [apply IHe1|apply canonical_either;apply IHe2]; auto.
  - destruct x; try exact I; apply canonical_feed; auto using canonical_reply.
  - destruct (nth_error G index); [apply K|exact I].
  - destruct (nth_error G index) as [[| | |]|]; destruct x; try exact I; apply K.
  - apply IHe1. intro y. rewrite entry. apply IHe2;auto.
  - destruct x; try exact I; [apply IHe1|repeat apply canonical_either;apply IHe2]; auto.
  - destruct (nth_error G index) as [[| | |]|]; destruct x; try exact I; apply K.
Qed.

Lemma silent_row q D x e t :
  Derive q D x e emit (claimOf (t,zero)) -> Derive q D x e emit Silent.
Proof.
  rewrite !principal. pose proof (canonical_infer q e D emit canonical_emit x) as C.
  destruct (infer q e D emit x) as [| |d [l [[|h]|]]]; simpl in *; intuition discriminate.
Qed.
Lemma after_silent q D x e (k : table) :
  Derive q D x e emit Silent -> Derive q D x e k Silent.
Proof.
  intro H. apply (postcompose _ _ _ _ _ _ H k k).
  intro a. unfold emit. rewrite entry. cbn [feed over]. rewrite scale_single. apply precise_refl.
Qed.
(* Unreachable continuations need no evidence. Or still checks both arms. *)
Theorem zero_then q G x e t b u :
  Typed q G x e (t,zero) -> Typed q G x (Then e b) (u,zero).
Proof.
  intros T D a A X. eapply DSub with (p := Silent); [|reflexivity].
  eapply DThen with (h := allRows Unproved).
  - eapply after_silent, silent_row. exact (T D a A X).
  - intro y. rewrite all_entry. constructor.
Qed.
Theorem zero_let q G x e t b u :
  Typed q G x e (t,zero) -> Typed q G x (LetIn e b) (u,zero).
Proof.
  intros T D a A X. eapply DSub with (p := Silent); [|reflexivity].
  eapply DLet with (h := allRows Unproved).
  - eapply after_silent, silent_row. exact (T D a A X).
  - intro y. rewrite all_entry. constructor.
Qed.

Lemma discard_effect q D a e claim t k :
  Derive q D a e emit (claimOf claim) ->
  infer q (Then e (Fail t)) D k a = Silent.
Proof.
  intro T. assert (S : Derive q D a e (allRows Silent) Silent).
  { assert (P : forall x, precise (allRows Silent x) (feed (emit x) (allRows Silent)))
      by (intros [| | |]; exact I).
    pose proof (postcompose _ _ _ _ _ _ T _ _ P) as H. destruct claim as [[| |] b]; exact H. }
  apply principal in S. cbn [infer]. destruct (infer q e D (allRows Silent) a); try contradiction; auto.
Qed.
Print Assumptions canonical_infer.
Print Assumptions zero_then.
Print Assumptions zero_let.
Print Assumptions discard_effect.
