(* An approved program keeps its promises, and every call it promises ends. *)
Require Export CheckSound Limit.
From Coq Require ConstructiveEpsilon.

(* Facts of a promise only speak of places, so they need no calls to read. *)
Definition reading (r:row val) := Env (fill r) (fun _ _ => []) (fun _ => 0).
Definition true_of (r:row val) (fs:world) := forallb (fact_holds (reading r)) fs.
Definition fits_promise p xs := given xs = inputs p /\ true_of xs (needs p) = true.
Definition keeps_promise p (xs:row val) (rows:list (row val)) :=
  count_ok (eff p) (length rows) = true /\
  Forall (fun r => length r = length xs /\ Forall (fun x => known (fun _:nat => x) 0 = true) r /\
                   (forall i v, nth i xs None = Some v -> nth i r None = Some v) /\ true_of r (gives p) = true) rows.

Lemma places_eval ok e : over_places ok e = true -> forall a b, inputs_of a = inputs_of b -> eval a e = eval b e.
Proof.
  induction e using exp_all; simpl; intros O a b E; try discriminate; auto.
  - now rewrite E.
  - f_equal. induction H; simpl in *; auto. apply andb_true_iff in O as [O1 O2]. f_equal; auto.
  - apply andb_true_iff in O as [O1 O2]. now rewrite (IHe1 O1 a b E),(IHe2 O2 a b E).
  - now rewrite (IHe O a b E).
  - now rewrite (IHe O a b E).
  - apply andb_true_iff in O as [O1 O2]. now rewrite (IHe1 O1 a b E),(IHe2 O2 a b E).
  - apply andb_true_iff in O as [O1 O2]. now rewrite (IHe1 O1 a b E),(IHe2 O2 a b E).
Qed.
Lemma query_eval q : forall ok, query_over ok q = true -> forall a b, inputs_of a = inputs_of b -> holds a q = holds b q.
Proof.
  induction q; intros ok O a' b' E; cbn [query_over holds] in *; try discriminate; try (apply andb_true_iff in O as [P Q]);
    repeat match goal with H: over_places _ ?e = true |- _ => rewrite (places_eval _ _ H a' b' E); clear H end; try reflexivity.
  induction (items (eval b' e)) as [|v vs IH]; auto. cbn [forallb]. rewrite IH. f_equal. f_equal. now apply (IHq (Nat.eqb 0)).
Qed.
Lemma facts_eval ok fs : forallb (fact_over ok) fs = true -> forall a b, inputs_of a = inputs_of b ->
  forallb (fact_holds a) fs = forallb (fact_holds b) fs.
Proof.
  intros O a b E; induction fs as [|[q t] fs IH]; simpl in *; auto. apply andb_true_iff in O as [O1 O2].
  rewrite (IH O2). f_equal. unfold fact_holds,fact_over in *; cbn [fst snd] in *. f_equal. now apply (query_eval q ok).
Qed.
Lemma well_formed_parts p : well_formed p = true ->
  (forall en xs, matches en p xs <-> fits_promise p xs) /\
  (forall en xs, measured en p xs = measured (reading xs) p xs) /\
  (forall en r, facts_at en r (gives p) <-> true_of r (gives p) = true).
Proof.
  unfold well_formed. intros H. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  repeat split; intros.
  - now destruct H.
  - destruct H as [_ H]. unfold facts_at in H. unfold true_of. rewrite <-H. now apply (facts_eval _ _ H1).
  - now destruct H.
  - destruct H as [_ H]. unfold true_of in H. unfold facts_at. rewrite <-H. now apply (facts_eval _ _ H1).
  - unfold measured. f_equal. now apply (places_eval _ _ H2).
  - unfold facts_at in H. unfold true_of. rewrite <-H. now apply (facts_eval _ _ H3).
  - unfold true_of in H. unfold facts_at. rewrite <-H. now apply (facts_eval _ _ H3).
Qed.
Lemma keeps_kept en p xs rows : well_formed p = true -> keeps_promise p xs rows <-> kept en p xs rows.
Proof.
  intros W. destruct (well_formed_parts _ W) as (_&_&G). unfold keeps_promise,kept.
  split; intros [C F]; split; auto; eapply Forall_impl; try exact F; intros r (A&B&D&E); repeat split; auto; now apply (G en).
Qed.

(* Exploring: some world of the search is the real one. *)
Lemma explore_sound en library own cur f real :
  (forall who xs p, In p (offers library own who) -> matches en p xs -> allowed en cur who p xs ->
     real who xs = Good (answers en who xs) /\ kept en p xs (answers en who xs)) ->
  forall fuel w, sat en w -> explore library own cur f fuel w = None -> exists w', sat en w' /\ f w' = Good tt.
Proof.
  intros P fuel; induction fuel; intros w S E; cbn [explore] in E;
    destruct (contradicts w []) eqn:C; try (exfalso; eapply contradicts_sound; [exact S| |exact C]; constructor);
    destruct (f w) as [[]|[q|r]] eqn:F; try discriminate; eauto.
  destruct (explore _ _ _ _ fuel ((q,true)::_)) eqn:E1; [discriminate|].
  destruct (holds en q) eqn:Q.
  - eapply IHfuel; [|exact E1]. unfold sat. cbn [app forallb]. rewrite forallb_app. unfold fact_holds at 1. cbn [fst snd].
    rewrite Q. cbn [Bool.eqb andb]. apply andb_true_iff; split; [|exact S]. eapply consequences_sat; eauto.
  - destruct (impossible w library own cur q) eqn:Im.
    + erewrite impossible_sound in Q; eauto; discriminate.
    + eapply IHfuel; [|exact E]. unfold sat. cbn [forallb]. unfold fact_holds at 1. cbn [fst snd]. rewrite Q. exact S.
Qed.

Section Judge.
Variable en : env.
Variables (library:list (list promise)) (own:list promise) (real:target -> proc) (p:promise) (g:goal) (xs:row val).
Hypothesis promised : forall who ys q, In q (offers library own who) -> matches en q ys -> allowed en (measure p) who q ys ->
  real who ys = Good (answers en who ys) /\ kept en q ys (answers en who ys).
Hypothesis shape : given xs = inputs p.
Hypothesis from_xs : inputs_of en = fill xs.
Lemma judge_sound w : sat en w -> judge library own g p w = Good tt ->
  exists rows, invoke enact_val (follow real (followed en)) Tup set_val g (counting p) xs = Good rows /\ kept en p xs rows.
Proof.
  intros S J. unfold judge in J. apply bind_good in J as (srows&I1&J).
  assert (R: outs (fun _ => True) (Forall2 (Forall2 (maybe (fun e v => eval en e = v))))
     (invoke (enact_sym w) (call_sym w library own (measure p)) Tuple (set_sym w) g (counting p) (arguments 0 (inputs p)))
     (invoke enact_val (follow real (followed en)) Tup set_val g (counting p) xs)).
  { apply (invoke_related _ eq).
    - intros; now apply enact_related'.
    - intros d d' t who as_ ys <- H. eapply call_related'; eauto.
    - intros es vs H. simpl. f_equal. clear - H. induction H; simpl; congruence.
    - intros; now apply set_related'.
    - reflexivity.
    - reflexivity.
    - apply arguments_related; auto. intros i _. now rewrite from_xs. }
  rewrite I1 in R. destruct R as (rows&I2&R). exists rows; split; auto.
  destruct (count_ok (eff p) (length srows)) eqn:C; [|discriminate]. apply bind_good in J as (ok&O&J).
  destruct ok; [|discriminate]. pose proof (Forall2_length R) as Len. split; [unfold row in *; congruence|].
  pose proof (invoke_rows _ _ _ _ _ I2) as K. rewrite Forall_forall in K. apply Forall_forall. intros r Hr.
  destruct (K _ Hr) as (A&B&D). repeat split; auto.
  assert (Q: exists sr, In sr srows /\ Forall2 (maybe (fun e v => eval en e = v)) sr r).
  { clear - R Hr. induction R; [destruct Hr|]; destruct Hr as [<-|Hr]; [eexists; split; [now left|auto]|]. destruct (IHR Hr) as (sr&X&Y).
    exists sr; split; auto. now right. }
  destruct Q as (sr&Hs&M).
  assert (T: forallb (fun r0 => forallb (fun f => fact_holds en (subst_query (filled r0) (fst f),snd f)) (gives p)) srows = true).
  { eapply every_good; [|exact O]. intros r0 c _ E. cbv beta in E. eapply every_good; [|exact E]. intros f c' _ E'. eapply holds_here_sound; eauto. }
  rewrite forallb_forall in T. specialize (T _ Hs). unfold facts_at. rewrite forallb_forall in *. intros f Hf.
  specialize (T _ Hf). unfold fact_holds in *. cbn [fst snd] in T. now rewrite (fact_at _ _ _ _ M) in T.
Qed.
End Judge.

Definition is_good {A} (m:out A) := match m with Good _ => true | Halt _ => false end.
Definition fits_b p xs := (if list_eq_dec Bool.bool_dec (given xs) (inputs p) then true else false) && true_of xs (needs p).
Lemma fits_b_true p xs : fits_b p xs = true <-> fits_promise p xs.
Proof. unfold fits_b,fits_promise. rewrite andb_true_iff. destruct (list_eq_dec _ _ _); intuition discriminate. Qed.
Definition ends code xs rows := exists n, forall m, n <= m -> run m code xs = Good rows.

Section Step.
Variables (r:relation) (rest:list relation).
Notation library := (map promises rest).
Notation bounded := (fun k who => match who with
  | Self => run k (map body (r::rest)) | Earlier i => run k (skipn i (map body rest)) end).
Hypothesis formed : forall who q, In q (offers library (promises r) who) -> well_formed q = true.
Hypothesis earlier : forall i q xs, In q (nth i library []) -> fits_promise q xs ->
  exists rows, ends (skipn i (map body rest)) xs rows /\ keeps_promise q xs rows.
Variables (p:promise) (xs:row val).
Hypothesis mine : In p (promises r).
Hypothesis fit : fits_promise p xs.
Hypothesis checked : complaint library r p = None.
Definition level q ys := measured (reading ys) q ys.
Hypothesis below : forall q ys, In q (promises r) -> fits_promise q ys -> (0 <= level p xs)%Z -> (level q ys < level p xs)%Z ->
  exists rows, ends (map body (r::rest)) ys rows /\ keeps_promise q ys rows.
Definition open_b who q ys := match who with Earlier _ => true
  | Self => (0 <=? level p xs)%Z && (level q ys <? level p xs)%Z end.
Definition proper who ys := existsb (fun q => fits_b q ys && open_b who q ys) (offers library (promises r) who).

Lemma proper_ends who ys : proper who ys = true -> exists rows,
  (exists n, forall m, n <= m -> bounded m who ys = Good rows) /\
  forall q, In q (offers library (promises r) who) -> fits_promise q ys -> open_b who q ys = true -> keeps_promise q ys rows.
Proof.
  assert (one: forall q, In q (offers library (promises r) who) -> fits_promise q ys -> open_b who q ys = true ->
     exists rows, (exists n, forall m, n <= m -> bounded m who ys = Good rows) /\ keeps_promise q ys rows).
  { intros q Q F O. destruct who as [|i]; simpl in *.
    - apply andb_true_iff in O as [O1 O2]. apply Z.leb_le in O1. apply Z.ltb_lt in O2. now apply below.
    - now apply earlier. }
  unfold proper. intros H. apply existsb_exists in H as (q&Q&H). apply andb_true_iff in H as [F O]. apply fits_b_true in F.
  destruct (one q Q F O) as (rows&(n&N)&_). exists rows. split; [eauto|]. intros q' Q' F' O'.
  destruct (one q' Q' F' O') as (rows'&(k&K)&P). replace rows with rows'; auto.
  specialize (N (Nat.max n k) ltac:(lia)). specialize (K (Nat.max n k) ltac:(lia)). congruence.
Qed.
Definition search who ys : proper who ys = true -> {n | is_good (bounded n who ys) = true}.
Proof.
  intros H. apply ConstructiveEpsilon.constructive_indefinite_ground_description_nat.
  - intros n. destruct (is_good _); [left|right]; congruence.
  - destruct (proper_ends _ _ H) as (rows&(n&N)&_). exists n. now rewrite N.
Defined.
Definition reply who ys : list (row val) :=
  match Bool.bool_dec (proper who ys) true with
  | left H => match bounded (proj1_sig (search who ys H)) who ys with Good rows => rows | Halt _ => [] end
  | right _ => []
  end.
Definition by_promise who ys : out (list (row val)) := if proper who ys then Good (reply who ys) else stop NoDirection.
Lemma bounded_stable who ys n m rows : n <= m -> bounded n who ys = Good rows -> bounded m who ys = Good rows.
Proof. destruct who; apply run_stable. Qed.
Lemma reply_good who ys : proper who ys = true ->
  (exists n, forall m, n <= m -> bounded m who ys = Good (reply who ys)) /\
  forall q, In q (offers library (promises r) who) -> fits_promise q ys -> open_b who q ys = true -> keeps_promise q ys (reply who ys).
Proof.
  intros H. unfold reply. destruct (Bool.bool_dec _ _) as [H'|]; [|contradiction]. destruct (search who ys H') as [n N]. cbn [proj1_sig].
  destruct (bounded n who ys) as [rows|] eqn:E; [|discriminate]. destruct (proper_ends _ _ H) as (rows'&(k&K)&P).
  assert (rows' = rows) as ->.
  { specialize (K (Nat.max n k) ltac:(lia)). rewrite (bounded_stable _ _ n (Nat.max n k) _ ltac:(lia) E) in K. congruence. }
  split; auto. exists n. intros m M. now apply (bounded_stable _ _ n).
Qed.

Lemma step : exists rows, ends (map body (r::rest)) xs rows /\ keeps_promise p xs rows.
Proof.
  pose proof (formed Self p mine) as W. destruct (well_formed_parts _ W) as (Wm&Wl&Wg).
  set (en c := Env (fill xs) reply c).
  assert (P: forall c who ys q, In q (offers library (promises r) who) -> matches (en c) q ys -> allowed (en c) (measure p) who q ys ->
     by_promise who ys = Good (answers (en c) who ys) /\ kept (en c) q ys (answers (en c) who ys)).
  { intros c who ys q Q M A. pose proof (formed _ _ Q) as Wq. destruct (well_formed_parts _ Wq) as (Qm&Ql&_).
    apply (Qm (en c)) in M. assert (O: open_b who q ys = true).
    { destruct who; auto. simpl in A. rewrite Ql in A.
      change (num (eval (en c) (measure p))) with (measured (en c) p xs) in A. rewrite Wl in A. unfold open_b, level.
      apply andb_true_iff; split; [now apply Z.leb_le|now apply Z.ltb_lt]. }
    assert (Pr: proper who ys = true).
    { unfold proper. apply existsb_exists. exists q; split; auto. apply andb_true_iff; split; auto. now apply fits_b_true. }
    unfold by_promise. rewrite Pr. split; auto. apply keeps_kept; auto. simpl. now apply (proj2 (reply_good _ _ Pr)). }
  assert (J: forall c, exists rows, invoke enact_val (follow by_promise c) Tup set_val (body r) (counting p) xs = Good rows /\ keeps_promise p xs rows).
  { intros c. unfold complaint in checked. rewrite W in checked.
    assert (Sat: sat (en c) (needs p)).
    { destruct fit as [_ F]. unfold sat, true_of in *. unfold well_formed in W. apply andb_true_iff in W as [W _]. apply andb_true_iff in W as [W _].
      rewrite <-F. now apply (facts_eval _ _ W). }
    destruct (explore_sound (en c) _ _ _ _ _ (P c) _ _ Sat checked) as (w&Sw&Jw).
    destruct (judge_sound (en c) _ _ _ _ _ xs (P c) (proj1 fit) eq_refl _ Sw Jw) as (rows&I1&K). exists rows. split; auto.
    now apply (keeps_kept (en c)). }
  assert (B: exists rows, invoke enact_val (exact by_promise) Tup set_val (body r) (counting p) xs = Good rows /\ keeps_promise p xs rows).
  { unfold keeps_promise in *. destruct (counting p) eqn:C.
    - destruct (J (fun _ => 0)) as (rows&I1&K). rewrite invoke_counted in I1. eauto.
    - unfold counting in C. destruct (eff p); try discriminate.
      destruct (invoke_followed by_promise _ _ _ (fun c => let (rows,H) := J c in ex_intro _ rows (conj (proj1 H) (proj2 (proj2 H))))) as (rows&I1&K).
      exists rows. split; auto. }
  destruct B as (rows&I1&K). exists rows. split; auto.
  assert (T: forall who ys rs, by_promise who ys = Good rs -> exists n, forall m, n <= m -> bounded m who ys = Good rs).
  { intros who ys rs H. unfold by_promise in H. destruct (proper who ys) eqn:Pr; [|discriminate]. injection H as <-. now apply (proj1 (reply_good _ _ Pr)). }
  destruct (tends_invoke by_promise bounded T _ _ _ _ I1) as (n&N). exists (S n). intros m M. destruct m; [lia|].
  specialize (N m ltac:(lia)). cbn [run map].
  pose proof (invoke_pointwise (fun who => bounded m who) (fun who => bounded m who) (body r) (counting p) false xs
    (fun who ys => match bounded m who ys as o return outs _ eq o o with Good _ => ex_intro _ _ (conj eq_refl eq_refl) | Halt _ => or_intror eq_refl end)) as X.
  cbv beta in N, X. rewrite N in X. destruct X as (b&X&<-). exact X.
Qed.
End Step.

Lemma approve_skip i code : approve_all code = true -> approve_all (skipn i code) = true.
Proof. revert i; induction code as [|r code IH]; intros [|i] H; auto. simpl in H. apply andb_true_iff in H as [H _]. now apply IH. Qed.
Lemma approve_formed code who r : approve_all (r::code) = true -> forall q, In q (offers (map promises code) (promises r) who) -> well_formed q = true.
Proof.
  assert (G: forall r code, approve_all (r::code) = true -> forall q, In q (promises r) -> well_formed q = true).
  { clear. intros r code H q Q. simpl in H. apply andb_true_iff in H as [_ H]. rewrite forallb_forall in H. specialize (H _ Q).
    unfold complaint in H. destruct (well_formed q); [auto|discriminate]. }
  intros H q Q. destruct who as [|i]; simpl in Q; [eauto|].
  change [] with (promises (Relation [] No)) in Q. rewrite map_nth in Q.
  destruct (Nat.lt_ge_cases i (length code)) as [L|L]; [|rewrite nth_overflow in Q by auto; destruct Q].
  apply (approve_skip (S i)) in H. simpl in H. rewrite <-(firstn_skipn i code) in Q.
  destruct (skipn i code) as [|r' code'] eqn:E.
  { assert (length (skipn i code) = 0) by now rewrite E. rewrite skipn_length in H0. lia. }
  rewrite app_nth2 in Q by (rewrite firstn_length; lia). rewrite firstn_length,Nat.min_l,Nat.sub_diag in Q by lia. simpl in Q. eauto.
Qed.
(* The main theorem. For every promise of the newest relation of an approved
   program, and every call that fits it: with enough budget the call ends,
   without getting stuck, with the promised number of answers and with every
   promised fact true of each of them. *)
Theorem approved_promises r rest : approve_all (r::rest) = true ->
  forall p xs, In p (promises r) -> fits_promise p xs ->
  exists rows, ends (map body (r::rest)) xs rows /\ keeps_promise p xs rows.
Proof.
  remember (length rest) as size. revert r rest Heqsize. induction size as [size IHsize] using lt_wf_ind. intros r rest -> H.
  assert (E: forall i q ys, In q (nth i (map promises rest) []) -> fits_promise q ys ->
     exists rows, ends (skipn i (map body rest)) ys rows /\ keeps_promise q ys rows).
  { intros i q ys Q F. simpl in H. apply andb_true_iff in H as [H _]. apply (approve_skip i) in H.
    destruct (Nat.lt_ge_cases i (length rest)) as [L|L]; [|rewrite nth_overflow in Q by (now rewrite map_length); destruct Q].
    pose proof (skipn_length i rest) as K. rewrite skipn_map. rewrite <-(firstn_skipn i rest) in Q.
    destruct (skipn i rest) as [|r' rest'] eqn:Er; [simpl in K; lia|]. simpl in K.
    rewrite map_app,app_nth2 in Q by (rewrite map_length,firstn_length; lia).
    rewrite map_length,firstn_length,Nat.min_l,Nat.sub_diag in Q by lia. simpl in Q.
    apply (IHsize (length rest') ltac:(lia) r' rest' eq_refl H q ys Q F). }
  assert (C: forall p, In p (promises r) -> complaint (map promises rest) r p = None).
  { intros p P. simpl in H. apply andb_true_iff in H as [_ H]. rewrite forallb_forall in H. specialize (H _ P). now destruct (complaint _ _ _). }
  intros p xs. remember (Z.to_nat (level p xs + 1)) as d. revert p xs Heqd. induction d as [d IHd] using lt_wf_ind. intros p xs -> P F.
  apply step; auto.
  - intros who q. now apply approve_formed.
  - intros q ys Q G L0 L. apply (IHd (Z.to_nat (level q ys + 1))); auto. lia.
Qed.
