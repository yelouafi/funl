(* Review 21. Sharing across a second binding is a different operation
   from sharing across Or. In the shared form one answer supplies
   both locals. Repetition can analyze the two locals independently.
   See BindingBoundary.v for a shareable producer where the two counts
   are incomparable. *)
Require Import ContractLaws PathLaws ValueSubstitution.
Require Export SetSharing.
From Coq Require Import List.
Import ListNotations.

(* Shift only the free locals, so the second evaluation denotes the
   original producer even underneath the fresh binding. *)
Definition reuseBinding p b := LetIn p (LetIn (Var 0) b).
Definition repeatBinding p b := LetIn p (LetIn (substValues shift p) b).

(* One must be transparent both dynamically and to every consumer. *)
Definition unchanged_by_one p :=
    runsSame p (One p) /\ forall q, sameSet q p (One p).

(* Execution requires just the trace condition. After an answer, the
   second evaluation sees the original input and the original locals. *)
Lemma second_binding_runs p b :
    (forall call env x, endsAfterAnswer (evalIn call env p x)) ->
    runsSame (reuseBinding p b) (repeatBinding p b).
Proof.
  intros R call env x. specialize (R call env x).
  unfold reuseBinding, repeatBinding. cbn [evalIn].
  destruct (evalIn call env p x) as [| | |v t] eqn:E; try reflexivity.
  change (t = Done) in R. subst t. cbn [bind].
  rewrite (substitution_run call p shift env (v::env) x) by (intro; reflexivity).
  rewrite E. reflexivity.
Qed.

Lemma unchanged_shareable p : unchanged_by_one p -> shareable p.
Proof.
  intros [A B]. split.
  - intros call env x. specialize (A call env x). cbn [evalIn] in A.
    destruct (evalIn call env p x); try exact I. now injection A.
  - intros q G x. eapply shares_equiv; [apply (B q G x)|]. apply shares_result.
Qed.

Lemma collector_suffices op a : isCollector op -> unchanged_by_one (op a).
Proof.
  intro H. split.
  - intros call env x. cbn [evalIn]. pose proof (proj1 (shareable_collector op a H) call env x) as R.
    destruct (evalIn call env (op a) x); try reflexivity. subst. reflexivity.
  - destruct (collector_view op H) as [h [_ [_ E]]]. intros q G x.
    cbn [setCircuit]. rewrite E. destruct (h (setCircuit q a G x)) as [| |cl []]; try apply alike_refl;
      destruct cl as [[]|[]|[] []]; apply alike_refl.
Qed.

Lemma stable_input : unchanged_by_one Input.
Proof.
  split; [intros call env x; reflexivity|].
  intros q G x. destruct x; apply alike_sym, alike_single.
Qed.
Lemma stable_lit v : unchanged_by_one (Lit v).
Proof.
  split; [intros call env x; reflexivity|].
  intros q G x. cbn [setCircuit compile]. destruct (classify v); apply alike_sym, alike_single.
Qed.
Lemma stable_cases t a b : unchanged_by_one a -> unchanged_by_one b ->
  unchanged_by_one (Cases t a b).
Proof.
  intros [A B] [C D]. split.
  - intros call env [[|n]|xs]; cbn [evalIn]; [apply A|apply C|reflexivity].
  - intros q G x. eapply alike_trans; [|apply alike_sym, (proj2 (collector_cases One t a b first_collector) q G x)].
    destruct x; cbn [setCircuit]; try apply alike_refl; [apply B|apply alike_branch; apply D].
Qed.
Lemma stable_tuples t a b : unchanged_by_one a -> unchanged_by_one b ->
  unchanged_by_one (TupleCases t a b).
Proof.
  intros [A B] [C D]. split.
  - intros call env [n|[|n xs]]; cbn [evalIn]; [reflexivity|apply A|apply C].
  - intros q G x. eapply alike_trans; [|apply alike_sym, (proj2 (collector_tuple_cases One t a b first_collector) q G x)].
    destruct x; cbn [setCircuit]; unfold tupleBranch; try apply alike_refl;
      [apply B|apply alike_branch; apply alike_branch; apply D].
Qed.
Lemma stable_var i : unchanged_by_one (Var i).
Proof.
  split.
  - intros call env x. cbn [evalIn]. unfold lookup. destruct (nth_error env i); reflexivity.
  - intros q G x. cbn [setCircuit compile].
    destruct (nth_error G i) as [y|]; [destruct y; apply alike_sym,alike_single|apply alike_refl].
Qed.
Lemma stable_fail t : unchanged_by_one (Fail t).
Proof. split; [intros call env x;reflexivity|intros q G x;apply alike_refl]. Qed.

Lemma stable_wire p (f : rows) :
    alike p (takeSet p) -> (forall x, alike (f x) (takeSet (f x))) ->
    alike (wire p f) (takeSet (wire p f)).
Proof.
  intros A B. pose proof (alike_wire _ _ f f A (fun y => alike_refl _)) as E.
  rewrite (alike_take _ _ E). eapply alike_trans; [|apply alike_sym,take_wire].
  apply alike_wire; assumption.
Qed.
Lemma stable_bind t f : t = first t -> (forall x, f x = first (f x)) ->
  bind t f = first (bind t f).
Proof.
  intros A B. rewrite A, first_bind_once. now apply bind_same.
Qed.
Lemma stable_let a b : unchanged_by_one a -> unchanged_by_one b -> unchanged_by_one (LetIn a b).
Proof.
  intros [A B] [C D]. split.
  - intros call env x. cbn [evalIn]. apply stable_bind; [apply A|intro; apply C].
  - intros q G x. cbn [setCircuit]. unfold bindRows.
    apply stable_wire; [apply B|intro; apply D].
Qed.
Lemma stable_then a b : unchanged_by_one a -> unchanged_by_one b -> unchanged_by_one (Then a b).
Proof.
  intros [A B] [C D]. split.
  - intros call env x. cbn [evalIn]. apply stable_bind; [apply A|intro; apply C].
  - intros q G x. cbn [setCircuit]. unfold seqRows.
    apply stable_wire; [apply B|intro; apply D].
Qed.

(* At a first-answer row, the independent forms allow every possible
   pair of classes. Reusing one value only visits the diagonal (y,y).
   If the search can finish empty the outer offer already accounts
   for that possibility. *)
Lemma diagonal_offer h (a : atom -> effect) (b : atom -> table) :
    (forall y, precise (a y) (b y y)) ->
    precise (offersFirst h (tabulate a))
            (offersFirst h (tabulate (fun y => offersFirst h (b y)))).
Proof.
  intro H. destruct h as [| |s t]; try exact I.
  apply offers_iff.
  pose proof (proj1 (offers_iff s t _ _) (precise_refl
    (offersFirst (Found s t) (tabulate (fun y => offersFirst (Found s t) (b y)))))) as [L R].
  split; [|exact R]. intros x X. specialize (L x X). rewrite entry in L |- *.
  eapply precise_trans; [apply H|]. exact (proj1 (proj1 (offers_iff _ _ _ _) L) x X).
Qed.

Lemma diagonal_wire h (f : atom -> rows) :
    (forall i j, normalized (f i j)) ->
    let c := deliver (firstOut h) in
    improves (wire c (fun y => f y y)) (wire c (fun y => wire c (f y))).
Proof.
  intros N c. split; intros k l K.
  - rewrite !wire_correct. unfold interpret. unfold c.
    change (precise (offersFirst h (tabulate (fun x => evalCircuit (f x x) k)))
      (offersFirst h (tabulate (fun x => evalCircuit (wire (deliver (firstOut h)) (f x)) l)))).
    replace (tabulate (fun x => evalCircuit (wire (deliver (firstOut h)) (f x)) l)) with
      (tabulate (fun x => offersFirst h (interpret (f x) l)))
      by (apply table_ext; intro x; rewrite !entry,wire_correct; reflexivity).
    apply (diagonal_offer h _ (fun x => interpret (f x) l)).
    intro y. rewrite read_row. exact (proj1 (improves_refl _ (N y y)) _ _ K).
  - unfold stronger,c. rewrite !scan_wire, !scan_offer. unfold embed.
    replace (tabulate (fun x => frontEffect (scan (wire (deliver (firstOut h)) (f x)) l))) with
      (tabulate (fun x => offersFirst h (embed (fun y => scan (f x y) l))))
      by (apply table_ext; intro x; rewrite !entry,scan_wire,scan_offer; reflexivity).
    apply (diagonal_offer h _ (fun x => embed (fun y => scan (f x y) l))).
    intro y. unfold embed. rewrite entry. exact (proj2 (improves_refl _ (N y y)) _ _ K).
Qed.

Lemma diagonal_under_equiv c d (f : atom -> rows) :
    alike c d ->
    improves (wire d (fun y => f y y)) (wire d (fun y => wire d (f y))) ->
    improves (wire c (fun y => f y y)) (wire c (fun y => wire c (f y))).
Proof.
  intros E [A B].
  pose proof (alike_wire c d (fun y => f y y) (fun y => f y y) E (fun y => alike_refl _)) as [T U].
  assert (L : alike (wire c (fun y => wire c (f y))) (wire d (fun y => wire d (f y)))).
  { apply alike_wire; auto. intro y. apply alike_wire; auto using alike_refl. }
  destruct L as [M N]. split; intros k l K; [rewrite T,M; auto|rewrite U,N; auto].
Qed.

(* Renaming free locals makes the second copy's circuit exactly the
   first one's circuit, including for open producers. *)
Lemma repeat_binding_row q p b G x :
    let c := setCircuit q p G x in
    setCircuit q (repeatBinding p b) G x =
      wire c (fun y => wire c (fun z => setCircuit q b (z::y::G) x)).
Proof.
  cbn [repeatBinding setCircuit]. unfold bindRows.
  apply wire_ext. intro y.
  rewrite (set_slots q p G (y::G) shift) by (intro; reflexivity). reflexivity.
Qed.

Theorem second_binding p b : unchanged_by_one p ->
    preservesSharing (reuseBinding p b) (repeatBinding p b).
Proof.
  intro H. split.
  - apply second_binding_runs. exact (proj1 (unchanged_shareable _ H)).
  - intros q G x. rewrite repeat_binding_row.
    apply (diagonal_under_equiv _ _ (fun y z => setCircuit q b (z::y::G) x)
      (proj2 H q G x)).
    apply diagonal_wire. intros. apply set_normal.
Qed.

(* sharing_in_context also gives equality of finite runs and preservation
   of public checker verdicts in any context. *)
Corollary second_binding_typing p b C q G x r :
  unchanged_by_one p -> context C ->
  SetTyped q G x (C (repeatBinding p b)) r ->
  SetTyped q G x (C (reuseBinding p b)) r.
Proof.
  intros H X.
  destruct (sharing_in_context _ _ _ (second_binding p b H) X) as [_ [_ [T _]]].
  apply T.
Qed.

Print Assumptions second_binding_runs.
Print Assumptions unchanged_shareable.
Print Assumptions collector_suffices.
Print Assumptions stable_input.
Print Assumptions stable_lit.
Print Assumptions stable_var.
Print Assumptions stable_fail.
Print Assumptions stable_cases.
Print Assumptions stable_tuples.
Print Assumptions stable_let.
Print Assumptions stable_then.
Print Assumptions second_binding.
Print Assumptions second_binding_typing.
