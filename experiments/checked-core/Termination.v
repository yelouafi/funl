(* Termination and size-indexed counts. Each expression satisfies its
   compiled summary under a hypothesis for calls at smaller ranks. *)
Require Import Core Erasure.
Require Export Sizes.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.

(* Wrong is terminal. Only the conjunction with sound rules out faults.
   Keeping this lemma independent of typing simplifies the call rule. *)
Fixpoint finished s : Prop :=
  match s with Cut => False | Give _ r => finished r | _ => True end.

Lemma safe_finished t s : safe t s -> finished s -> complete s.
Proof. induction s; simpl; intuition. Qed.
Lemma items_finished xs : finished (items xs).
Proof. induction xs; simpl; auto. Qed.
Lemma first_finished s : finished s -> finished (first s).
Proof. destruct s; simpl; auto. Qed.
Lemma check_finished s : finished s -> finished (check s).
Proof. destruct s; simpl; auto. destruct s; simpl; auto. Qed.
Lemma collect_finished s : finished s -> finished (collect s).
Proof.
  induction s; simpl; auto. intro H. specialize (IHs H).
  destruct v; simpl; auto. destruct (collect s); simpl in *; auto.
  destruct v; simpl; auto.
Qed.
Lemma append_finished s t :
  finished s -> finished t -> finished (append s t).
Proof. induction s; simpl; auto. Qed.

Lemma bind_finished P s k :
  finished s -> answers P s ->
  (forall v, P v -> finished (k v)) -> finished (bind s k).
Proof.
  induction s; simpl; auto. intros F [V R] K. apply append_finished; auto.
Qed.

(* The size pass is independent of typing. Wrong has no answers and
   cannot discharge a lower bound. Safety comes from soundIn below. *)
Lemma hull_ok a b s : counted a s \/ counted b s -> counted (hull a b) s.
Proof.
  unfold counted, hull. simpl. destruct (hi a), (hi b); simpl; intuition lia.
Qed.
Lemma through_ok f n i s : i <= n -> counted (f i) s -> counted (through f n) s.
Proof.
  induction n; intros L C.
  - replace i with 0 in C by lia. exact C.
  - simpl. apply hull_ok. destruct (Nat.eq_dec i (S n)); [right; congruence|left; apply IHn; [lia|exact C]].
Qed.
Lemma atGap_ok root g f r s :
  holds root g r -> counted (f r) s -> counted (atGap g f root) s.
Proof.
  destruct g; simpl; intros R C.
  - rewrite (proj2 (Nat.leb_le d root) ltac:(lia)). replace (root - d) with r by lia. assumption.
  - rewrite (proj2 (Nat.leb_le d root) ltac:(lia)). eapply through_ok; [|exact C]. lia.
  - unfold counted; simpl; auto with arith.
Qed.
Lemma branch_zero root g z p s :
  holds root g 0 -> counted z s -> counted (branch g root z p) s.
Proof.
  destruct g; simpl; intros R C; try (apply hull_ok; now left).
  subst. now rewrite Nat.eqb_refl.
Qed.
Lemma branch_succ root g z p r s :
  holds root g (S r) -> counted p s -> counted (branch g root z p) s.
Proof.
  destruct g; simpl; intros R C; try (apply hull_ok; now right).
  destruct (root =? d) eqn:E; [apply Nat.eqb_eq in E; lia|assumption].
Qed.

Lemma answers_map (P Q : value -> Prop) s :
  (forall v, P v -> Q v) -> answers P s -> answers Q s.
Proof. intro H. induction s; simpl; intuition. Qed.
Lemma answers_append P s t :
  answers P s -> answers P t -> answers P (append s t).
Proof. induction s; simpl; intuition. Qed.
Lemma answers_bind P Q s k :
  answers P s -> (forall v, P v -> answers Q (k v)) -> answers Q (bind s k).
Proof. induction s; simpl; intros; auto. destruct H. apply answers_append; auto. Qed.

Section Analysis.
Variable root : nat.
Variable f : curve.

Definition models a s :=
  finished s /\ answers (tracks root (output a)) s /\ counted (step a f root) s.

Lemma wrong_model a : models a Wrong.
Proof. unfold models, counted. simpl. destruct (hi (step a f root)); simpl; intuition lia. Qed.
Lemma chain_model a b s k :
  models a s -> (forall v, tracks root (output a) v -> models b (k v)) ->
  models (chain a b) (bind s k).
Proof.
  intros [F [A C]] K. unfold models, chain, combine. simpl.
  split; [eapply bind_finished; [exact F|exact A|intros v V; exact (proj1 (K _ V))]|].
  split.
  - eapply answers_bind; [exact A|]. intros v V. exact (proj1 (proj2 (K _ V))).
  - eapply bind_count; [exact A|exact C|]. intros v V. exact (proj2 (proj2 (K _ V))).
Qed.

Lemma left_answers a b s :
  answers (tracks root a) s -> answers (tracks root (merge a b)) s.
Proof. eapply answers_map. intros v V. apply merge_ok. now left. Qed.
Lemma right_answers a b s :
  answers (tracks root b) s -> answers (tracks root (merge a b)) s.
Proof. eapply answers_map. intros v V. apply merge_ok. now right. Qed.

Lemma zero_model g a b s :
  holds root g 0 -> models a s -> models (alternatives g a b) s.
Proof.
  intros R [F [A C]]. split; [exact F|]. split; simpl.
  - now apply left_answers.
  - now apply branch_zero.
Qed.
Lemma succ_model g a b r s :
  holds root g (S r) -> models b s -> models (alternatives g a b) s.
Proof.
  intros R [F [A C]]. split; [exact F|]. split; simpl.
  - now apply right_answers.
  - eapply branch_succ; eauto.
Qed.
End Analysis.

Lemma single_model root f g v : tracks root g v ->
  models root f (atom g single) (ret v).
Proof. unfold models, counted; simpl; intuition. Qed.

Lemma items_model root f g xs : holds root g (length xs) ->
  models root f (Summary true Untracked (fun _ => elements g)) (items xs).
Proof.
  intro R. split; [apply items_finished|]. split.
  - clear R. induction xs; simpl; auto.
  - assert (E : size (items xs) = length xs) by (clear R; induction xs; simpl; congruence).
    unfold counted. rewrite E. destruct g; simpl in *; intuition lia.
Qed.

Lemma collect_count s : counted single (collect s).
Proof.
  destruct s; simpl; try (unfold counted; simpl; intuition lia).
  destruct v; [destruct (collect s); try destruct v|]; unfold counted; simpl; intuition lia.
Qed.

Inductive arms := EmptyOnly | NonemptyOnly | Both.

(* The current rank plus its gap equals the entry rank for Exact.
   With only an upper bound of zero we can still rule out a successor. *)
Definition live root g :=
  match g with
  | Exact d => if root =? d then EmptyOnly else NonemptyOnly
  | AtLeast d => if root <=? d then EmptyOnly else Both
  | Untracked => Both
  end.

(* An empty arm establishes rank zero independently of any incoming
   gap, even for a fixed argument. Keep that fact while the current
   input is unchanged. A new input receives its own gap. *)
Definition localGap (empty : bool) root g :=
  match g with
  | Exact _ => g
  | _ => if empty then Exact root else g
  end.
Definition emptyFact (empty : bool) x := empty = true -> rank x = 0.
Lemma local_tracks root g e x : tracks root g x -> emptyFact e x ->
  tracks root (localGap e root g) x.
Proof.
  intros R Z. destruct g, e; try exact R; unfold tracks, holds; now rewrite (Z eq_refl).
Qed.
Lemma fresh x : emptyFact false x.
Proof. discriminate. Qed.

Definition bothLive w z p :=
  match w with EmptyOnly => z | NonemptyOnly => p | Both => z && p end.

Lemma live_zero root g : holds root g 0 -> live root g <> NonemptyOnly.
Proof.
  destruct g; simpl; intro R; try discriminate.
  - subst. now rewrite Nat.eqb_refl.
  - destruct (root <=? d); discriminate.
Qed.
Lemma live_succ root g n : holds root g (S n) -> live root g <> EmptyOnly.
Proof.
  destruct g; simpl; intro R; try discriminate.
  - destruct (root =? d) eqn:A; try discriminate. apply Nat.eqb_eq in A. lia.
  - destruct (root <=? d) eqn:A; try discriminate. apply Nat.leb_le in A. lia.
Qed.

(* A structural obligation is needed only for a possible arm. The
   size theorem itself does not need annotation validity. The checker
   additionally requires valid intervals at the visited case nodes. *)
Fixpoint onPath (annotations : bool) root gs g empty e :=
  let here := onPath annotations root gs g empty in
  match e with
  | Self => strict g
  | Or a b => here a && here b
  | Then a b => here a && onPath annotations root gs (output (analyze gs g a)) false b
  | LetIn a b =>
      here a && onPath annotations root (output (analyze gs g a) :: gs) g empty b
  | One a | All a | AssertOne a => here a
  | Cases q z p =>
      (negb annotations || valid q) &&
      bothLive (live root (localGap empty root g))
        (onPath annotations root gs g true z)
        (onPath annotations root gs (down g) false p)
  | TupleCases q z p =>
      (negb annotations || valid q) &&
      bothLive (live root (localGap empty root g))
        (onPath annotations root gs g true z)
        (onPath annotations root (Untracked::gs) (down g) false p)
  | _ => true
  end.

Lemma every_path a root e : forall gs g empty, descends (analyze gs g e) = true ->
  (a = false \/ wellFormed e = true) -> onPath a root gs g empty e = true.
Proof.
  induction e; intros gs g empty D W; simpl in *; auto.
  all: apply andb_true_iff in D as [A B]; rewrite ?andb_true_iff in W.
  all: try solve [apply andb_true_iff; split; [apply IHe1|apply IHe2]; tauto].
  all: apply andb_true_iff; split;
    [rewrite orb_true_iff, negb_true_iff; tauto|
     rewrite (IHe1 _ _ _ A ltac:(tauto)), (IHe2 _ _ _ B ltac:(tauto)); destruct (live root (localGap empty root g)); reflexivity].
Qed.

Lemma path_zero r g z p : holds r g 0 -> bothLive (live r g) z p = true -> z = true.
Proof.
  intro R. pose proof (live_zero _ _ R). destruct (live r g); simpl; intuition.
  now apply andb_true_iff in H0 as [Z _].
Qed.
Lemma path_succ r g n z p : holds r g (S n) -> bothLive (live r g) z p = true -> p = true.
Proof.
  intro R. pose proof (live_succ _ _ _ R). destruct (live r g); simpl; intuition.
  now apply andb_true_iff in H0 as [_ P].
Qed.

(* The induction hypothesis for Self is required only at strictly
   smaller ranks. The caller need not know the callee's result sizes. *)
Lemma path_analysis annotations root f call
  (calls : forall v, rank v < root -> finished (call v) /\ counted (f (rank v)) (call v)) :
  forall e ctx env g x empty, onPath annotations root ctx g empty e = true -> emptyFact empty x ->
  Forall2 (tracks root) ctx env -> tracks root g x ->
  models root f (analyze ctx g e) (evalIn call env e x).
Proof.
  induction e; intros ctx env g x empty D Z V R; pose proof (local_tracks _ _ _ _ R Z) as L; simpl in D; cbn [analyze evalIn];
    try apply andb_true_iff in D as [A B].
  - now apply single_model.
  - apply single_model. exact I.
  - unfold models, counted; simpl; intuition.
  - destruct x; unfold models, counted; simpl; intuition lia.
  - destruct x; [apply single_model; apply up_ok; exact R|apply wrong_model].
  - destruct x; [apply wrong_model|apply items_model; exact R].
  - destruct (IHe1 _ _ _ _ _ A Z V R) as [F [P C]].
    destruct (IHe2 _ _ _ _ _ B Z V R) as [G [Q E]].
    split; [now apply append_finished|]. split; simpl.
    + apply answers_append; [now apply left_answers|now apply right_answers].
    + now apply append_count.
  - apply chain_model; [eapply IHe1; eauto|].
    intros y Y. eapply IHe2; [exact B|apply fresh|exact V|exact Y].
  - destruct (IHe _ _ _ _ _ D Z V R) as [F [P C]].
    split; [now apply first_finished|]. split; simpl.
    + destruct (evalIn call env e x); simpl in *; intuition.
    + now apply first_count.
  - destruct (IHe _ _ _ _ _ D Z V R) as [F _].
    split; [now apply collect_finished|]. split; [|apply collect_count].
    generalize (collect (evalIn call env e x)). intro s. induction s; simpl; auto.
  - destruct (IHe _ _ _ _ _ D Z V R) as [F [P C]].
    split; [now apply check_finished|].
    destruct (evalIn call env e x); try destruct t; unfold counted; simpl in *; intuition lia.
  - destruct x as [[|n]|].
    + apply zero_model; [exact R|eapply IHe1; [eapply path_zero; [exact L|exact B]|now intro|exact V|exact R]].
    + eapply succ_model; [exact R|]. eapply IHe2; [eapply path_succ; [exact L|exact B]|apply fresh|exact V|].
      apply down_ok. exact R.
    + apply wrong_model.
  - destruct (calls x (strict_lt _ _ _ D R)) as [F C]. split; [exact F|]. split.
    + generalize (call x). intro s. induction s; simpl; auto.
    + eapply atGap_ok; eauto.
  - unfold lookup. revert index. induction V; intros [|i]; simpl; try apply wrong_model.
    + apply single_model. exact H.
    + apply IHV.
  - unfold addLocal. destruct x, (nth_error env index) as [[|]|]; try apply wrong_model.
    apply single_model. exact I.
  - apply chain_model; [eapply IHe1; eauto|].
    intros y Y. eapply IHe2; [exact B|exact Z|constructor; assumption|exact R].
  - destruct x as [|[|h xs]].
    + apply wrong_model.
    + apply zero_model; [exact R|eapply IHe1; [eapply path_zero; [exact L|exact B]|now intro|exact V|exact R]].
    + eapply succ_model; [exact R|]. eapply IHe2; [eapply path_succ; [exact L|exact B]|apply fresh|constructor; [exact I|exact V]|].
      apply down_ok. exact R.
  - unfold consLocal. destruct x, (nth_error env index) as [[|]|]; try apply wrong_model.
    apply single_model. apply up_ok. exact R.
Qed.

Lemma analyze_sound root f call
  (calls : forall v, rank v < root -> finished (call v) /\ counted (f (rank v)) (call v)) :
  forall e ctx env g x, descends (analyze ctx g e) = true ->
  Forall2 (tracks root) ctx env -> tracks root g x ->
  models root f (analyze ctx g e) (evalIn call env e x).
Proof.
  intros e ctx env g x D V R. eapply (path_analysis false) with (empty:=false); eauto using fresh.
  apply every_path; auto.
Qed.

Lemma iteration_sound ctx fixed body :
  Forall2 has ctx fixed -> descends (compileSizes ctx body) = true ->
  forall k x, rank x < k ->
    finished (runIn fixed k body x) /\
    counted (iterateCounts (compileSizes ctx body) k (rank x)) (runIn fixed k body x).
Proof.
  intros V D k. induction k as [|k IH]; intros x X; [lia|].
  assert (C : forall v, rank v < rank x ->
    finished (runIn fixed k body v) /\
    counted (iterateCounts (compileSizes ctx body) k (rank v)) (runIn fixed k body v)).
  { intros v H. apply IH. lia. }
  assert (E : Forall2 (tracks (rank x)) (repeat Untracked (length ctx)) fixed).
  { clear IH D C. induction V; simpl; constructor; [exact I|assumption]. }
  pose proof (analyze_sound _ _ _ C body _ _ _ x D E (Nat.add_0_r _)) as [F [_ B]].
  split; assumption.
Qed.

Lemma counted_prefix b s t : extendsTrace s t -> counted b t -> counted b s.
Proof.
  intros E [L U]. split.
  - intro H. rewrite <- (complete_final _ _ H E) in L. exact (L H).
  - assert (size s <= size t) by (clear L U; induction E; simpl; lia).
    destruct (hi b); simpl in *; auto; lia.
Qed.

(* The inferred interval applies at every depth. Its lower endpoint is
   required on completion, which is guaranteed above the input rank. *)
Theorem indexed_sound d q ctx fixed body f :
  Forall2 has ctx fixed -> inferCounts d q ctx body = Some f ->
  forall x n, has d x ->
    good (fst q) (f (rank x)) (runIn fixed n body x) /\
    (rank x < n -> complete (runIn fixed n body x)).
Proof.
  intros V. unfold inferCounts, totalIn.
  destruct (acceptsIn d q ctx body && descends (compileSizes ctx body)) eqn:E;
    intro H; inversion H; subst; clear H.
  apply andb_true_iff in E as [A D]. intros x n X.
  pose proof (fun k => proj1 (soundIn d q ctx fixed body V A k x X)) as S0.
  destruct (iteration_sound _ _ _ V D (S (rank x)) x (Nat.lt_succ_diag_r _)) as [F B].
  rewrite (index_stable ctx body D (rank x) _ (Nat.lt_succ_diag_r _)) in B.
  pose proof (safe_finished _ _ (S0 _) F) as C.
  destruct (le_dec (S (rank x)) n) as [L|L].
  - rewrite <- (complete_final _ _ C (more_fuel_leIn fixed body _ n x L)).
    split; [split; [apply S0|exact B]|auto].
  - split; [split; [apply S0|]|lia]. eapply counted_prefix; [|exact B].
    apply more_fuel_leIn. lia.
Qed.

Theorem terminationIn d q ctx fixed body :
  Forall2 has ctx fixed -> totalIn d q ctx body = true ->
  forall x n, has d x -> rank x < n -> complete (runIn fixed n body x).
Proof.
  intros V T x n H. assert (E : inferCounts d q ctx body = Some (indexCounts (compileSizes ctx body))).
  { unfold inferCounts. now rewrite T. }
  exact (proj2 (indexed_sound _ _ _ _ _ _ V E x n H)).
Qed.

Corollary indexed_exact d q ctx fixed body f x n k :
  Forall2 has ctx fixed -> inferCounts d q ctx body = Some f ->
  has d x -> rank x < n -> f (rank x) = exactly k ->
  size (runIn fixed n body x) = k.
Proof.
  intros V E H N B. destruct (indexed_sound _ _ _ _ _ _ V E x n H) as [[_ [L U]] C].
  specialize (L (C N)). rewrite B in L, U. simpl in L, U. lia.
Qed.

Print Assumptions indexed_sound.
Print Assumptions indexed_exact.

Theorem termination d q body : total d q body = true ->
  forall x n, has d x -> rank x < n -> complete (run n body x).
Proof. apply (terminationIn d q [] [] body). constructor. Qed.

Theorem total_erasure d q body : total d q body = true ->
  forall x n, has d x -> rank x < n ->
  run n body x = run n (erase body) x.
Proof.
  intros T x n H N. apply (completed_erasure d q); auto.
  - apply andb_true_iff in T. tauto.
  - exact (termination d q body T x n H N).
Qed.
Print Assumptions termination.
Print Assumptions total_erasure.

(* A total declaration supplies the lower bound without a completion premise. *)
Corollary total_count d t b body : total d (t,b) body = true ->
  forall x n, has d x -> rank x < n ->
    lo b <= size (run n body x) /\ capped (hi b) (size (run n body x)).
Proof.
  intros T x n H N. pose proof (termination _ _ _ T x n H N) as C.
  apply andb_true_iff in T as [A _].
  destruct (sound _ _ _ A n x H) as [_ [L U]]. split; [exact (L C)|exact U].
Qed.
