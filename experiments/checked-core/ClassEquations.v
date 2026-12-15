(* Extend the set of guaranteed rewrites without changing equation or
   making any new promise about the older checkers. REVIEW-15 and -17. *)
Require Import Review7Checks ContractLaws PathLaws CheckedCore.
From Coq Require Import List.

Inductive extra : expr -> expr -> Prop :=
| one_input : extra (One Input) Input
| one_lit v : extra (One (Lit v)) (Lit v)
| assert_lit v : extra (AssertOne (Lit v)) (Lit v)
| then_cases t a b c :
    extra (Then (Cases t a b) c) (Cases t (Then a c) (Then b c))
| inc_filter : extra (Then Inc FilterNum) Inc
| filter_filter : extra (Then FilterNum FilterNum) FilterNum
| one_fail t : extra (One (Fail t)) (Fail t).

Lemma extra_runs a b : extra a b -> runsSame a b.
Proof.
  intros E. destruct E; intros call env x; cbn [evalIn]; try reflexivity;
    destruct x as [[|n]|xs]; reflexivity.
Qed.

Lemma feed_exact a (k : table) : feed (Stream (Exact a) single) k = k a.
Proof. unfold feed. cbn [over]. apply scale_single. Qed.
Lemma extra_tables q a b : extra a b -> sameTables q a b.
Proof.
  intro E. destruct E; intros G k; try reflexivity.
  all: apply table_ext; intro x; cbn [infer]; rewrite ?entry, ?all_entry.
  all: unfold emit; rewrite ?entry; cbn [once take1 ensure]; apply feed_exact.
Qed.

Inductive rewrite23 : expr -> expr -> Prop :=
| original a b : rewriteOf a b -> rewrite23 a b
| additional a b : extra a b -> rewrite23 a b
| reverse23 a b : rewrite23 a b -> rewrite23 b a
| chain23 a b c : rewrite23 a b -> rewrite23 b c -> rewrite23 a c
| inside23 a b C : context C -> rewrite23 a b -> rewrite23 (C a) (C b).

Theorem observation23 a b : rewrite23 a b -> runsSame a b /\ forall q, sameTables q a b.
Proof.
  intro R. induction R as [a b R|a b E|a b _ [A B]|a b c _ [A B] _ [C D]|a b c X _ [A B]].
  - split; [apply (proj1 (rewrite_observation _ _ R))|intro q; now apply tables_rewrite].
  - split; auto using extra_runs, extra_tables.
  - split; [intros call env v|intros q G k]; symmetry; [apply A|apply B].
  - split; [intros call env v; rewrite A; apply C|intros q G k; rewrite B; apply D].
  - split; [now apply runs_context|intro q; now apply tables_context].
Qed.

Theorem coherence23 a b : rewrite23 a b ->
  (forall fixed depth v, runIn fixed depth a v = runIn fixed depth b v) /\
  (forall q G x claim, Typed q G x a claim <-> Typed q G x b claim) /\
  (forall q D y k p, Derive q D y a k p <-> Derive q D y b k p) /\
  (forall q G x claim, checkAnnotation q G x a claim = checkAnnotation q G x b claim).
Proof.
  intro R. destruct (observation23 _ _ R) as [A B].
  split; [now apply run_congruence|]. split.
  - intros q G x claim. rewrite !public_principal. now rewrite (summary_equal q _ _ (B q)).
  - split.
    + intros q D y k p. rewrite !principal. now rewrite B.
    + intros q G x claim. unfold checkAnnotation, checkClaim.
      now rewrite (summary_equal q _ _ (B q)).
Qed.
Print Assumptions observation23.
Print Assumptions coherence23.
