Require Export ModeErasure.
Import ListNotations.

(* Successful analyses have singleton intervals. A non-success names
   a fault present in the concrete trace for this entry, assuming that
   all reached definitions are transparent. *)
Definition faithful (b:result) (t:trace) :=
  match b with
  | Bounds l u => l = length t /\ u = Some l /\ normal t
  | Problem e => In (Fault e) t
  end.
Lemma plus_faithful a b t u : faithful a t -> faithful b u ->
  faithful (plus a b) (t++u).
Proof.
  destruct a as [l h|e],b as [m v|f]; cbn [faithful plus both].
  - intros [-> [-> A]] [-> [-> B]]. rewrite app_length, normal_app. auto.
  - intros. apply in_or_app. auto.
  - intros. apply in_or_app. auto.
  - intros. apply in_or_app. destruct (worst_member e f) as [-> | ->]; auto.
Qed.
Lemma empty_ok : faithful (exact 0) [].
Proof. repeat split; constructor. Qed.
Lemma fault_ok e h : faithful (Problem e) (bind (error e) h).
Proof. left; reflexivity. Qed.
Definition agreesK (k:consumer) (h:frame->trace) :=
  forall n s, faithful (k n s) (h s).
Definition faithfulAction (a:action) (f:frame->trace) :=
  forall n s k h, agreesK k h -> faithful (a n s k) (bind (f s) h).
Lemma primitive_ok t n k h : agreesK k h ->
  length t <= 1 -> faithful (forward t n k) (bind t h).
Proof.
  intros K H. destruct t as [|[s|e] [|a t]]; try (simpl in H; lia).
  - apply empty_ok.
  - change (faithful (k n s) (bind (unit s) h)). rewrite bind_unit. apply K.
  - apply fault_ok.
Qed.
Lemma inspect_faithful lib f g :
  (forall i, faithfulAction (lib i) (f i)) ->
  faithfulAction (inspect lib g) (run f g).
Proof.
  intro L. induction g; intros n s k h K; cbn [inspect run].
  - rewrite bind_unit. apply K.
  - apply empty_ok.
  - apply primitive_ok; auto. unfold equate.
    destruct (_ && _); [|simpl;lia]. destruct (get s x), (get s y), x, y;
      try destruct (_ =? _); simpl;lia.
  - apply primitive_ok; auto. unfold readSlot. destruct (present _); simpl; lia.
  - rewrite bind_app. apply plus_faithful; [apply IHg1|apply IHg2]; auto.
  - rewrite bind_assoc. apply IHg1. intros m r. apply IHg2,K.
  - rewrite bind_assoc. apply IHg. intros m r. rewrite bind_unit. apply K.
  - unfold invoke. destruct (allowed s args); [|apply fault_ok].
    rewrite bind_assoc. apply L. intros m r. rewrite bind_unit. apply K.
  - apply fault_ok.
Qed.
Definition clearLib := Forall (fun d => visible d = Transparent).
Lemma visible_faithful ds :
  clearLib ds -> forall i, faithfulAction (interfaces ds i) (monitored ds i).
Proof.
  intros H. induction H as [|d ds V H IH]; intros [|i]; cbn [interfaces monitored];
    try apply IH; intros n s k h K; try apply fault_ok.
  unfold exportMode,execute. destruct (lookup _ _); [|apply fault_ok].
  rewrite V. unfold checkedBody. rewrite bind_assoc. apply inspect_faithful; auto.
  intros j r. unfold finish. destruct (full r); [|apply fault_ok].
  rewrite bind_unit. apply K.
Qed.
Lemma count_faithful : agreesK count unit.
Proof. intros n s. repeat split; constructor; [exact I|constructor]. Qed.

Theorem transparent_evidence ds g s : clearLib ds -> ok (certify ds) = true ->
  faithful (infer ds g s) (run (monitored ds) g s).
Proof.
  intros A C. unfold infer. destruct (certify ds); [|discriminate].
  rewrite <- (bind_return (run _ _ _)).
  apply inspect_faithful; [apply visible_faithful,A|apply count_faithful].
Qed.
Print Assumptions transparent_evidence.

Theorem query_exact ds g s l u :
  clearLib ds -> infer ds g s = Bounds l u ->
  l = length (run (program ds) g s) /\ u = Some l.
Proof.
  intros V E. assert (C : ok (certify ds) = true).
  { unfold infer in E. destruct (certify ds); [reflexivity|discriminate]. }
  pose proof (transparent_evidence ds g s V C) as T.
  rewrite E, (erase_accepted _ _ _ _ _ E) in T. destruct T as [A [B _]]. auto.
Qed.

(* In a certified library, a definite complaint about a query has an
   event in the monitored trace. Missing directions and output checks
   are static obligations. A failed read is also a real runtime event. *)
Theorem query_problem ds g s e :
  ok (certify ds) = true -> infer ds g s = Problem e -> e <> UncertainPath ->
  In (Fault e) (run (monitored ds) g s).
Proof.
  intros C E F. pose proof (query_evidence ds g s C) as A.
  rewrite E in A. destruct A; [contradiction|assumption].
Qed.

Lemma hull_problem a b e : hull a b = Problem e -> a = Problem e \/ b = Problem e.
Proof.
  destruct a as [l u|f],b as [m v|g]; simpl; try discriminate; auto.
  destruct (worst_member f g) as [-> | ->]; auto.
Qed.
Lemma chosen_problem X (xs:list X) k e : xs <> [] ->
  choose xs k = Problem e -> exists x, In x xs /\ k x = Problem e.
Proof.
  destruct xs as [|a xs]; [contradiction|]. intros _. unfold choose,foldCases.
  induction xs as [|b xs IH].
  - intros H. exists a. auto using in_eq.
  - intro H. apply hull_problem in H as [H|H].
    + exists b. split; auto. right. left; auto.
    + destruct (IH H) as [x [[->|I] E]]; exists x; simpl; auto.
Qed.

(* A universal check selects a problem from a real representative row.
   The independent completion of a hidden call uses 'possible' instead. *)
Lemma row_problem ms n k e :
  enumerate (inputs ms) n k = Problem e ->
  exists m s, n <= m /\ mode s = ms /\ k m s = Problem e.
Proof.
  revert n k. induction ms as [|[|] ms IH]; intros n k H.
  - exists n,[]. repeat split; auto.
  - change (choose (seq 0 (S n)) (fun a =>
      enumerate (inputs ms) (S n) (fun j r => k j (Some a::r))) = Problem e) in H.
    apply chosen_problem in H as [a [_ H]]; [|discriminate].
    destruct (IH _ _ H) as [m [s [B [E K]]]]. exists m,(Some a::s). simpl. rewrite E. repeat split; auto; lia.
  - change (enumerate (inputs ms) n (fun j r => k j (None::r)) = Problem e) in H.
    destruct (IH _ _ H) as [m [s [B [E K]]]]. exists m,(None::s). simpl. rewrite E. repeat split; auto; lia.
Qed.


Lemma assessed_problem c b t e :
  accounts b t -> assess c b = Problem e -> e <> UncertainPath ->
  e <> Inconclusive ->
  In (Fault e) t \/ (e = CountViolation /\
    (length t < lower c \/ ~ within (upper c) (length t))).
Proof.
  destruct b as [l u|f]; cbn [accounts assess].
  - intros [_ [L U]] E A B.
    destruct (_ && _); [discriminate|].
    destruct (below u (lower c) || below (upper c) l) eqn:D; inversion E; subst.
    + right. split; auto. apply orb_true_iff in D as [D|D].
      * left. destruct u; simpl in *; [apply Nat.ltb_lt in D; lia|discriminate].
      * right. destruct (upper c); simpl in *; [apply Nat.ltb_lt in D; lia|discriminate].
    + congruence.
  - intros H E N _. inversion E; subst. destruct H; tauto.
Qed.

Definition counterexample d ds c s e :=
  let t := bind (run (monitored ds) (body d) s) finish in
  mode s = directions c /\
  (In (Fault e) t \/ (e = CountViolation /\
       (length t < lower c \/ ~ within (upper c) (length t)))).

Theorem mode_witness d ds c e :
  ok (certify ds) = true ->
  checkMode (budget d ds) (interfaces ds) d c = Problem e ->
  e <> Inconclusive -> e <> UncertainPath ->
  exists s, counterexample d ds c s e.
Proof.
  intros C H A B. unfold checkMode in H.
  apply row_problem in H as [m [s [M [V T]]]]. exists s. split; [exact V|].
  pose proof (checked_sound (budget d ds) _ _ d
     (library_sound ds C _ (Nat.le_max_r _ _)) (Nat.le_max_l _ _)
     m _ s count unit M (identity _) (terminal _ _ _)) as E.
  assert (I : code (fun x=>x) s = s).
  { clear. unfold code. induction s as [|[|] s IH]; simpl; auto; f_equal; exact IH. }
  rewrite bind_return,I in E. eapply assessed_problem; eauto.
Qed.

Theorem rejected_definition d ds e :
  ok (certify ds) = true -> certify (d::ds) = Problem e ->
  verdict (Problem e) = Reject ->
  exists c s, In c (modes d) /\ counterexample d ds c s e.
Proof.
  intros C H R. change (require (certify ds)
    (checkDef (interfaces ds) (budget d ds) d) = Problem e) in H.
  assert (D : checkDef (interfaces ds) (budget d ds) d = Problem e).
  { destruct (certify ds); [exact H|discriminate]. }
  unfold checkDef in D. destruct (modes d) as [|a ms]; [inversion D; subst; discriminate|].
  destruct (wellFormed _ _); [|inversion D; subst; discriminate].
  apply chosen_problem in D as [c [I E]]; [|discriminate].
  destruct (mode_witness d ds c e C E) as [s W];
    [intros ->;discriminate|intros ->;discriminate|].
  exists c,s. auto.
Qed.

Print Assumptions query_exact.
Print Assumptions query_problem.
Print Assumptions rejected_definition.

(* The monitor can stop a bad call. It cannot introduce a runtime
   fault on a path the evaluator does not follow. *)
Definition retained a :=
  match a with Fault (MissingMode | OpenReturn) => False | _ => True end.
Definition preserves t u := forall a, retained a -> In a t -> In a u.
Lemma preserve_bind t u k h :
  preserves t u -> (forall r, preserves (k r) (h r)) ->
  preserves (bind t k) (bind u h).
Proof.
  intros P K a R I. apply in_flat_map in I as [[s|e] [H A]].
  - apply in_flat_map. exists (Give s). split; [apply P; auto; exact Logic.I|apply K;auto].
  - destruct A as [A|[]]. subst a. apply in_flat_map. exists (Fault e).
    split; [apply P;auto|left;auto].
Qed.
Lemma preserve_run f h g :
  (forall i s, preserves (f i s) (h i s)) ->
  forall s, preserves (run f g s) (run h g s).
Proof.
  intro H. induction g; intro s; cbn [run]; try (unfold preserves; auto; fail).
  - intros a R I. apply in_app_iff in I. apply in_app_iff. destruct I;
      [left; apply IHg1|right;apply IHg2]; auto.
  - apply preserve_bind;auto.
  - apply preserve_bind;auto. unfold preserves; auto.
  - unfold invoke. destruct (allowed _ _); [apply preserve_bind; auto|]; unfold preserves; auto.
Qed.
Lemma preserve_library ds : forall i s, preserves (monitored ds i s) (program ds i s).
Proof.
  induction ds as [|d ds IH]; intros [|i] s; cbn [monitored]; try apply IH;
    try (unfold program; simpl; unfold preserves; auto; fail).
  unfold execute. destruct (lookup _ _).
  - intros a R I. apply in_flat_map in I as [[r|e] [H V]].
    + cbn [follow] in V. unfold finish in V. destruct (full r); destruct V as [V|[]];
        subst a; [|contradiction]. apply (preserve_run _ _ (body d) IH s); auto.
    + destruct V as [V|[]]. subst a. apply (preserve_run _ _ (body d) IH s); auto.
  - intros a R [E|[]]. subst; contradiction.
Qed.

Lemma no_open_bind t k : ~ In (Fault OpenReturn) t ->
  (forall r, ~ In (Fault OpenReturn) (k r)) -> ~ In (Fault OpenReturn) (bind t k).
Proof.
  intros N K I. apply in_flat_map in I as [[r|e] [H A]].
  - apply (K r), A.
  - destruct A as [A|[]]. rewrite <- A in N. auto.
Qed.
Lemma no_open_query ds g : ok (certify ds) = true ->
  forall s, ~ In (Fault OpenReturn) (run (monitored ds) g s).
Proof.
  intro C. assert (N : forall i s, ~ In (Fault OpenReturn) (monitored ds i s)).
  { clear g. induction ds as [|d ds IH]; intros [|i] s; cbn [monitored];
      try (intros [E|[]]; discriminate).
    - destruct (lookup (modes d) s) eqn:E.
      + destruct (monitored_certified_modes _ _ C s _ E) as [T _].
        rewrite Forall_forall in T. intro I. apply (T (Fault OpenReturn)), I.
      + unfold execute. rewrite E. intros [D|[]]. discriminate.
    - apply IH. apply ok_require in C. apply C. }
  induction g; intros s; cbn [run]; try (intros [E|[]]; discriminate).
  - simpl; tauto.
  - unfold equate. destruct (_ && _); [|intros [E|[]];discriminate].
    destruct (get s x), (get s y), x,y; try destruct (_ =? _);
      simpl; intuition discriminate.
  - unfold readSlot. destruct (present _); intros [E|[]]; discriminate.
  - rewrite in_app_iff. specialize (IHg1 s). specialize (IHg2 s). tauto.
  - apply no_open_bind; auto.
  - apply no_open_bind; auto. intros r [E|[]]; discriminate.
  - unfold invoke. destruct (allowed _ _); [apply no_open_bind;auto|intros [E|[]];discriminate].
    intros r [E|[]]; discriminate.
  - destruct form; intros [E|[]]; discriminate.
Qed.

Theorem rejected_query ds g s e :
  ok (certify ds) = true -> infer ds g s = Problem e ->
  verdict (Problem e) = Reject ->
  In (Fault e) (run (program ds) g s).
Proof.
  intros C H R.
  pose proof (query_problem ds g s e C H ltac:(intros ->;discriminate)) as T.
  assert (D : e <> OpenReturn) by (intros ->; apply (no_open_query ds g C s),T).
  apply (preserve_run _ _ g (preserve_library ds) s).
  - destruct e; simpl in *; intuition discriminate.
  - exact T.
Qed.
Print Assumptions rejected_query.
