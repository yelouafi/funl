(* Review 20. A limit of every sound checker that respects sameSet.
   No calls, missing variables or multi-answer producers are needed. *)
Require Import Safety StreamBounds ContractLaws PathLaws DisciplineChecks
  Review12Checks Review18Checks ConsumerBoundary SetSharing SetRuleSound.
From Coq Require Import List.
Import ListNotations Repros.

Definition okS q e r := checkSets q [] Number e r.
Definition keepNum := FilterNum.
Definition keepEmpty := Then (All FilterNum) (TupleCases s t0 (Fail Tuple)).
Definition shared := Then (One d) (Or keepNum keepEmpty).
Definition copied := Or (Then (One d) keepNum) (Then (One d) keepEmpty).
Definition bound := LetIn (One d) (Or (Then (Var 0) keepNum) (Then (Var 0) keepEmpty)).
Lemma copied_runs : runsSame shared copied /\ runsSame shared bound.
Proof.
  split.
  - exact (proj1 (share_then _ keepNum keepEmpty (shareable_collector _ d first_collector))).
  - intros call env [[|[|n]]|xs]; reflexivity.
Qed.
Example two_occurrences :
  okS oneNum shared (Any,single) = true /\ okS oneNum copied (Any,single) = false /\
  okS oneNum copied (Any, B 0 (Some 2)) = true /\ okS oneNum bound (Any,single) = true.
Proof. vm_compute. repeat split. Qed.

(* On input 1, d gives zero while flipped gives (). From input 2
   onwards the answers are reversed. Both have the same interface. *)
Definition flipped := Cases s Input (Cases s t0 z0).
Definition mix e := Or (Then (One d) keepNum) (Then (One e) keepEmpty).

Lemma either_swap a b : either a b = either b a.
Proof. apply effect_ext. intro p. rewrite !either_iff. tauto. Qed.
Theorem same_flipped q : sameSet q d flipped.
Proof.
  intros G x. destruct x; try apply alike_refl.
  change (alike (Branch (Read Zero) (Branch (Read Empty) (Read Empty)))
    (Branch (Read Empty) (Branch (Read Zero) (Read Zero)))).
  split; intro k; cbn [evalCircuit scan].
  - rewrite !either_id. apply either_swap.
  - apply front_injective. rewrite !possibilities_embed,!either_id. apply either_swap.
Qed.
Theorem same_mix q : sameSet q copied (mix flipped).
Proof.
  apply (set_context q d flipped mix).
  - unfold mix. apply underOr; [apply fixed|]. apply underThen; [apply underOne,here|apply fixed].
  - apply same_flipped.
Qed.
Example actually_mixed :
   run 1 (mix flipped) (Num 1) = Give (Num 0) (ret (Tup [])) /\
   run 1 (mix flipped) (Num 2) = Done.
Proof. split; reflexivity. Qed.

(* Every sound approval predicate for exactly one answer on numbers
   respecting the current interface must reject the copied spelling. *)
Theorem forced_rejection q (accept : expr -> Prop)
  (sound : forall e, accept e -> forall n, meets (Any,single) (run 1 e (Num n)))
  (stable : forall e f, sameSet q e f -> accept e -> accept f) :
  ~ accept copied.
Proof.
  intro A. pose proof (sound _ (stable _ _ (same_mix q) A) 2) as H.
  rewrite (proj2 actually_mixed) in H. destruct H as [_ [L _]].
  specialize (L I). inversion L.
Qed.

(* Instantiate the limit at the actual reference judgment. A single
   legal implementation which cuts immediately suffices for the test. *)
Theorem copied_rejected q : ~ SetTyped q [] Number copied (Any,single).
Proof.
  apply (forced_rejection q (fun e => SetTyped q [] Number e (Any,single))).
  - intros e T n.
    assert (L : legalFor q (fun _ => Cut)) by (intros v V; apply cut_good).
    exact (set_typing_direct q _ _ _ _ T _ L [] (Num n) (Forall2_nil _) I).
  - intros e f E. apply (set_interchange _ _ _ E [] Number (Any,single)).
Qed.

(* Dropping the collector can change order. Repeated execution in
   this example yields 1,0,2,2. Shared execution yields 1,2,0,2. *)
Example multi_answer_order :
    ~ runsSame (Then (Or n1 z0) (Or Input (Lit (Num 2))))
      (Or (Then (Or n1 z0) Input) (Then (Or n1 z0) (Lit (Num 2)))).
Proof. intro E. specialize (E ret [] (Num 0)). discriminate. Qed.

Print Assumptions copied_runs.
Print Assumptions two_occurrences.
Print Assumptions same_flipped.
Print Assumptions same_mix.
Print Assumptions actually_mixed.
Print Assumptions forced_rejection.
Print Assumptions copied_rejected.
Print Assumptions multi_answer_order.
