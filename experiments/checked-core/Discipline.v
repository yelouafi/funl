(* Declarative typing for ordered searches. The rules use the interval
   algebra of StreamBounds, but neither run a checker nor evaluate a term.
   A consumer assigns an effect to processing ONE answer of each shape. *)
Require Import Core Erasure Safety FilterCoherence Review7Checks StreamBounds.
From Coq Require Import List Bool.
Import ListNotations.

Definition precise p r : Prop :=
  match r with
  | Unproved => True
  | Silent => p = Silent
  | Stream t b => certifies p t b = true
  end.

Definition shapeOf v := match v with Num _ => Number | Tup _ => Tuple end.

Section Rules.
Variable q : spec. (* Result contract assumed for Self on numbers. *)

(* Derive G x e k p says that e followed by k has effect p.
   A table entry Unproved carries no evidence. It lets a continuation
   be partial, e.g. Inc after a producer known to emit only numbers. *)
Inductive Derive : list shape -> shape -> expr -> consumer -> summary -> Prop :=
  | DForget G x e k : Derive G x e k Unproved
  | DSub G x e k p r : Derive G x e k p -> precise p r -> Derive G x e k r
  | DInput G x k : Derive G x Input k (k x)
  | DLit G x v k : Derive G x (Lit v) k (k (shapeOf v))
  | DFail G x t k : Derive G x (Fail t) k Silent
  | DKeep G k : Derive G Number FilterNum k (k Number)
  | DDrop G k : Derive G Tuple FilterNum k Silent
  | DFilter G k : Derive G Any FilterNum k (scale optional (k Number))
  | DInc G k : Derive G Number Inc k (k Number)
  | DEach G k : Derive G Tuple Each k (scale many (k Number))
  | DOr G x a b k p r :
      Derive G x a k p -> Derive G x b k r ->
      Derive G x (Or a b) k (together p r)
  | DThen G x a b k h p :
      Derive G x a h p -> (forall y, Derive G y b k (h y)) ->
      Derive G x (Then a b) k p
  | DOne G x a k p : Derive G x a emit p ->
      Derive G x (One a) k (feed (once p) k)
  | DAll G x a k p : Derive G x a emit p ->
      Derive G x (All a) k (feed (gather p) k)
  | DAssert G x a k p : Derive G x a emit p ->
      Derive G x (AssertOne a) k (feed (ensureOne p) k)
  | DCases G tag a b k p r :
      Derive G Number a k p -> Derive G Number b k r ->
      Derive G Number (Cases tag a b) k (either p r)
  | DSelf G k : Derive G Number Self k (scale (snd q) (k (fst q)))
  | DVar G x i y k : nth_error G i = Some y -> Derive G x (Var i) k (k y)
  | DAdd G i k : nth_error G i = Some Number -> Derive G Number (AddVar i) k (k Number)
  | DLet G x a b k h p :
      Derive G x a h p -> (forall y, Derive (y::G) x b k (h y)) ->
      Derive G x (LetIn a b) k p
  | DTupleCases G tag a b k p r :
      Derive G Tuple a k p -> Derive (Number::G) Tuple b k r ->
      Derive G Tuple (TupleCases tag a b) k (either p r)
  | DCons G i k : nth_error G i = Some Number -> Derive G Tuple (ConsVar i) k (k Tuple).

(* An annotation is an independent claim about a body, possibly open.
   The assumed call contract and the claimed result may differ. *)
Definition Typed G x e (claim : spec) :=
  Derive G x e emit (Stream (fst claim) (snd claim)).

Lemma subsumption_sound p r s :
  precise p r -> describesStream p s -> describesStream r s.
Proof.
  destruct r; simpl; auto.
  - intros ->. auto.
  - intros P S. eapply certified; eauto.
Qed.

(* Direct induction on proof trees, for arbitrary call implementations,
   environments and continuations. No completeness theorem is needed. *)
Theorem derivation_sound G x e k p (D : Derive G x e k p) :
  forall call, legalFor q call -> forall env v f,
    Forall2 has G env -> has x v -> consumer_ok k f ->
    describesStream p (bind (evalIn call env e v) f).
Proof.
  induction D; intros call L env w f V W K; cbn [evalIn]; try rewrite bind_ret.
  - exact I.
  - eapply subsumption_sound; eauto.
  - now apply K.
  - apply K. destruct v; exact I.
  - now left.
  - destruct w; try contradiction. rewrite bind_ret. apply K. exact I.
  - destruct w; try contradiction. now left.
  - apply (scale_ok Number); [destruct w; unfold good, counted, optional; simpl; intuition|apply K].
  - destruct w; try contradiction. rewrite bind_ret. apply K. exact I.
  - destruct w; try contradiction. apply (scale_ok Number); [apply items_good|apply K].
  - rewrite bind_choice. apply together_ok; eauto.
  - rewrite bind_group. eapply IHD; eauto. intros t v T. eauto.
  - apply feed_ok; auto. apply once_ok. specialize (IHD call L env w ret V W emit_ok).
    now rewrite bind_identity in IHD.
  - apply feed_ok; auto. apply gather_ok. specialize (IHD call L env w ret V W emit_ok).
    now rewrite bind_identity in IHD.
  - apply feed_ok; auto. apply ensure_ok. specialize (IHD call L env w ret V W emit_ok).
    now rewrite bind_identity in IHD.
  - destruct w as [[|n]|]; try contradiction; apply either_ok;
      [left; eapply IHD1|right; eapply IHD2]; eauto.
  - apply (scale_ok (fst q)); [apply L; exact W|apply K].
  - destruct (lookup_has _ _ V _ _ H) as [v [E T]]. unfold lookup.
    rewrite E, bind_ret. now apply K.
  - destruct (lookup_has _ _ V _ _ H) as [v [E T]]. unfold addLocal. rewrite E.
    destruct w,v; try contradiction. rewrite bind_ret. apply K. exact I.
  - rewrite bind_group. eapply IHD; eauto. intros t v T. eauto.
  - destruct w as [|[|n ns]]; try contradiction; apply either_ok;
      [left; eapply IHD1|right; eapply IHD2]; eauto using Forall2_cons.
  - destruct (lookup_has _ _ V _ _ H) as [v [E T]]. unfold consLocal. rewrite E.
    destruct w,v; try contradiction. rewrite bind_ret. apply K. exact I.
Qed.

Theorem typing_sound G x e claim : Typed G x e claim ->
  forall call, legalFor q call -> forall env v,
    Forall2 has G env -> has x v -> meets claim (evalIn call env e v).
Proof.
  intros D call L env v V W.
  pose proof (derivation_sound _ _ _ _ _ D call L env v ret V W emit_ok) as S.
  now rewrite bind_identity in S.
Qed.

Theorem typed_recursion G fixed e : Forall2 has G fixed ->
  Typed G Number e q -> forall depth, legalFor q (runIn fixed depth e).
Proof.
  intros V D. induction depth; intros v W.
  - apply cut_good.
  - exact (typing_sound _ _ _ _ D _ IHdepth fixed v V W).
Qed.
End Rules.

Print Assumptions derivation_sound.
Print Assumptions typing_sound.
Print Assumptions typed_recursion.
