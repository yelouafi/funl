(* Reuse the exact sixteen equations and their operational proofs. Prove
   invariance of the new tables for ALL consumers, including under binders. *)
Require Import Core FilterCoherence Review7Checks PathLaws ContractLaws
  ValueSubstitution DisciplineLaws Classes ClassTyping ClassPrincipal
  ClassSubstitution ClassComposition ClassZero.
From Coq Require Import List Arith.
Import ListNotations.

Lemma together_assoc p r s :
  together (together p r) s = together p (together r s).
Proof.
  destruct p as [| |u a], r as [| |v b], s as [| |w c]; try reflexivity.
  cbn [together]. assert (H : merge (merge u v) w = merge u (merge v w))
    by (destruct u as [[| | |]|[| |]], v as [[| | |]|[| |]], w as [[| | |]|[| |]]; reflexivity).
  rewrite H. unfold plus. cbn [lo hi]. rewrite Nat.add_assoc.
  destruct (hi a),(hi b),(hi c); cbn [lift2]; try reflexivity. now rewrite Nat.add_assoc.
Qed.
Lemma feed_emit p : feed p emit = p.
Proof.
  destruct p as [| |c b]; try reflexivity.
  assert (E : over c emit = Stream c single) by (destruct c as [[| | |]|[| |]];reflexivity).
  unfold feed. rewrite E. destruct b as [l [[|h]|]]; unfold scale, times, single; simpl; now rewrite !Nat.mul_1_r.
Qed.
Lemma once_twice p : once (once p) = once p.
Proof. destruct p as [| |c [[|l] [[|h]|]]]; reflexivity. Qed.
Lemma once_duplicate p : once (together p p) = once p.
Proof. destruct p as [| |[[| | |]|[| |]] [[|l] [[|h]|]]]; reflexivity. Qed.
Lemma ensure_twice p : ensure (ensure p) = ensure p.
Proof. destruct p; simpl; auto. destruct (subcount b single); reflexivity. Qed.
Lemma once_ensure p : once (ensure p) = ensure p.
Proof. destruct p; simpl; auto. destruct (subcount b single); reflexivity. Qed.

Definition sameTables q a b := forall G k, infer q a G k = infer q b G k.
Lemma tables_structural q e f : law e f -> sameTables q e f.
Proof.
  intros L. destruct L; intros G k; rewrite ?infer_let; cbn [infer]; try reflexivity;
    apply table_ext; intro x; rewrite !entry, ?all_entry;
    try reflexivity; try apply together_assoc;
    rewrite ?feed_emit, ?once_twice, ?once_duplicate, ?ensure_twice, ?once_ensure;
    try reflexivity.
  - destruct (infer q a G k x); reflexivity.
  - destruct (infer q a G k x); reflexivity.
  - assert (E : tabulate (fun y => allRows (k y) x) = k).
    { apply table_ext. intro y. now rewrite entry, all_entry. }
    cbn [nth_error].
    now rewrite E.
Qed.
Lemma tables_equation q e f : equation e f -> sameTables q e f.
Proof.
  intro E. destruct E; [now apply tables_structural| | |].
  - intros G k. rewrite (same_slots_infer q a (classify v::G) G (replace v) k)
      by (intros [|i];reflexivity).
    rewrite infer_let. cbn [infer]. apply table_ext. intro x. now rewrite entry, all_entry, entry.
  - intros G k. rewrite !infer_let. cbn [infer]. apply table_ext. intro x. now rewrite !entry.
  - intros G k. rewrite !infer_let. cbn [infer]. apply table_ext. intro x. now rewrite entry.
Qed.
Lemma tables_context q e f C : context C -> sameTables q e f -> sameTables q (C e) (C f).
Proof.
  intros A B. induction A; intros G k; rewrite ?infer_let; cbn [infer]; try reflexivity; try apply B;
    rewrite ?IHA, ?IHA1, ?IHA2; try reflexivity.
  apply table_ext. intro x. rewrite !entry, IHA1. f_equal. f_equal.
  apply table_ext. intro y. now rewrite !entry, IHA2.
Qed.
Theorem tables_rewrite q a b : rewriteOf a b -> sameTables q a b.
Proof.
  intro R. induction R; try solve [apply tables_equation; auto|apply tables_context; auto].
  - intros G k; reflexivity.
  - intros G k; symmetry; auto.
  - intros G k; rewrite IHR1; auto.
Qed.
Lemma overLocals_ext G : forall f g, (forall D, f D = g D) ->
  overLocals G f = overLocals G g.
Proof.
  induction G; intros f g E; cbn [overLocals]; auto.
  rewrite !alternatives_over. f_equal. apply table_ext. intro y. rewrite !entry. apply IHG. auto.
Qed.
Lemma summary_equal q a b : sameTables q a b ->
  forall G x, summaryOf q G x a = summaryOf q G x b.
Proof. intros E G x. apply overLocals_ext. intro D. now rewrite E. Qed.
Theorem coherence a b : rewriteOf a b ->
  runsSame a b /\
  (forall fixed depth v, runIn fixed depth a v = runIn fixed depth b v) /\
  (forall q G x claim, Typed q G x a claim <-> Typed q G x b claim) /\
  (forall q D y k p, Derive q D y a k p <-> Derive q D y b k p).
Proof.
  intro R. pose proof (proj1 (rewrite_observation _ _ R)) as A.
  split; [exact A|]. split; [now apply run_congruence|]. split.
  - intros q G x claim. rewrite !public_principal.
    now rewrite (summary_equal q _ _ (tables_rewrite q _ _ R)).
  - intros q D y k p. rewrite !principal. now rewrite (tables_rewrite q _ _ R).
Qed.
Corollary annotation_coherence a b q G x claim : rewriteOf a b ->
  checkAnnotation q G x a claim = checkAnnotation q G x b claim.
Proof.
  intro R. unfold checkAnnotation, checkClaim.
  now rewrite (summary_equal q _ _ (tables_rewrite q _ _ R)).
Qed.
Print Assumptions tables_rewrite.
Print Assumptions coherence.
Print Assumptions annotation_coherence.

(* Conditional discard, as in the original discipline. The operational
   side condition remains DisciplineLaws.right_zero_iff. *)
Corollary discard_static_context q e t C :
  context C -> (forall G x, exists r, Typed q G x e r) ->
  forall G x claim, Typed q G x (C (Then e (Fail t))) claim <->
                    Typed q G x (C (Fail t)) claim.
Proof.
  intros X T G x claim.
  assert (S : sameTables q (Then e (Fail t)) (Fail t)).
  { intros D k. apply table_ext. intro a.
    destruct (T (map family D) (family a)) as [r R].
    assert (A : assigns (map family D) D).
    { clear R. induction D; simpl; constructor; auto. destruct a0;reflexivity. }
    specialize (R D a A ltac:(destruct a;reflexivity)).
    rewrite (discard_effect _ _ _ _ _ t k R). symmetry. apply all_entry. }
  rewrite !public_principal. now rewrite (summary_equal _ _ _ (tables_context _ _ _ _ X S)).
Qed.

(* Two disjoint tests on the same input can now share their split.
   These are equalities of static tables, in addition to the 16 laws. *)
Lemma disjoint_cases q t a b :
  sameTables q (Or (Cases t a (Fail Number)) (Cases t (Fail Number) b)) (Cases t a b) /\
  sameTables q (Or (TupleCases t a (Fail Number)) (TupleCases t (Fail Number) b)) (TupleCases t a b).
Proof.
  assert (R : forall p, together p Silent = p) by (intros [| |]; reflexivity).
  assert (L : forall p, together Silent p = p) by (intros [| |]; reflexivity).
  split; intros G k; apply table_ext; intros [| | |]; cbn [infer]; rewrite entry;
    first [reflexivity | apply L | apply R].
Qed.

(* A limit of the domain, not an equation of runs. *)
Lemma order_erased q a b C : context C -> sameTables q (C (Or a b)) (C (Or b a)).
Proof.
  intro X. apply tables_context; auto. intros G k. apply table_ext. intro x.
  cbn [infer]. rewrite !entry.
  destruct (infer q a G k x) as [| |c i], (infer q b G k x) as [| |d j]; try reflexivity.
  cbn [together]. assert (E : merge c d = merge d c)
    by (destruct c as [[| | |]|[| |]], d as [[| | |]|[| |]]; reflexivity).
  rewrite E. unfold plus. rewrite Nat.add_comm. destruct (hi i),(hi j); simpl; auto.
  now rewrite (Nat.add_comm n n0).
Qed.
Print Assumptions discard_static_context.
Print Assumptions disjoint_cases.
Print Assumptions order_erased.
