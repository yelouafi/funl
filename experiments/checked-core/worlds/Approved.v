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
  induction (items (eval b' e)) as [|v vs IH]; auto. cbn [forallb]. rewrite IH. f_equal. f_equal. apply (IHq _ Q). cbn. now rewrite E.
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
  - unfold measured. apply map_ext_in. intros e I. rewrite forallb_forall in H2. f_equal. now apply (places_eval _ _ (H2 _ I)).
  - unfold facts_at in H. unfold true_of. rewrite <-H. now apply (facts_eval _ _ H3).
  - unfold true_of in H. unfold facts_at. rewrite <-H. now apply (facts_eval _ _ H3).
Qed.
Lemma keeps_kept en p xs rows : well_formed p = true -> keeps_promise p xs rows <-> kept en p xs rows.
Proof.
  intros W. destruct (well_formed_parts _ W) as (_&_&G). unfold keeps_promise,kept.
  split; intros [C F]; split; auto; eapply Forall_impl; try exact F; intros r (A&B&D&E); repeat split; auto; now apply (G en).
Qed.

(* The promises of the relations that come with f are kept if f keeps its own. *)
Lemma last_split {A} (xs:list A) d : xs <> [] -> xs = removelast xs ++ [last xs d].
Proof. apply app_removelast_last. Qed.
Lemma removelast_length {A} (xs:list A) : length (removelast xs) = pred (length xs).
Proof. induction xs as [|x [|y xs] IH]; auto. cbn [removelast length] in *. now rewrite IH. Qed.
Lemma query_over_subst q : forall ok ok' f, (forall k, ok k = true -> over_places ok' (f k) = true) ->
  query_over ok q = true -> query_over ok' (subst_query f q) = true.
Proof.
  assert (E: forall e ok ok' f, (forall k, ok k = true -> over_places ok' (f k) = true) -> over_places ok e = true -> over_places ok' (subst f e) = true).
  { assert (I: forall ok e i, over_places ok e = true -> over_places ok i = true -> over_places ok (item_of e i) = true).
    { intros ok e i E1 E2. unfold item_of.
      destruct e; try (cbn [over_places] in *; apply andb_true_iff; split; assumption).
      destruct i; try (cbn [over_places] in *; apply andb_true_iff; split; assumption).
      destruct (0 <=? z)%Z; [|reflexivity]. destruct (nth_in_or_default (Z.to_nat z) es (Const 0)) as [N| ->]; [|reflexivity].
      cbn [over_places] in E1. rewrite forallb_forall in E1. exact (E1 _ N). }
    induction e using exp_all; intros ok ok' h F; cbn [over_places subst]; auto; try discriminate;
      try (rewrite !andb_true_iff; intros [A B]; split; eauto; fail); try (intros A; eauto; fail);
      try (intros A; apply andb_true_iff in A as [A B]; apply I; eauto; fail).
    induction H; simpl; auto. rewrite !andb_true_iff. intros [A B]; split; eauto. }
  induction q; intros ok ok' f F; cbn [query_over subst_query]; try discriminate; rewrite ?andb_true_iff; try (intros [A B]; split); try (intros A); eauto.
  eapply IHq; [|exact B]. intros [|k] K; [reflexivity|]. cbn [under]. eapply E; [|exact (F _ K)]. intros i I. exact I.
Qed.
Lemma listed_formed p : result_only (inputs p) = true -> well_formed p = true -> well_formed (listed_promise p) = true.
Proof.
  unfold well_formed. intros R W. apply andb_true_iff in W as [W G]. apply andb_true_iff; split; [exact W|]. cbn [listed_promise inputs gives forallb].
  assert (L: 0 < length (inputs p)) by (destruct (inputs p); [discriminate|simpl; lia]). apply andb_true_iff; split.
  - unfold fact_over; cbn [fst query_over over_places]. apply Nat.ltb_lt. lia.
  - rewrite forallb_forall in *. intros f F. apply in_map_iff in F as (g&<-&F). specialize (G _ F). unfold fact_over in *. cbn [fst query_over over_places].
    apply andb_true_iff; split; [apply Nat.ltb_lt; lia|]. eapply query_over_subst; [|exact G].
    intros k K. unfold as_item. destruct (k =? _); [reflexivity|exact K].
Qed.
Lemma result_only_split xs : result_only (given xs) = true -> exists ys, xs = map Some ys ++ [None].
Proof.
  unfold result_only. intros H. apply andb_true_iff in H as [L R]. apply negb_true_iff in L.
  assert (N: xs <> []) by (intros ->; discriminate). rewrite (last_split xs None N) in *. set (zs := removelast xs) in *.
  unfold given in *. rewrite map_app in *. cbn [map] in *. rewrite removelast_last in R. rewrite last_last in L.
  destruct (last xs None); [discriminate|]. clear - R. exists (map (fun x => match x with Some v => v | None => nowhere end) zs). f_equal.
  induction zs as [|[z|] zs IH]; simpl in *; auto; [|discriminate]. f_equal; auto.
Qed.
Lemma fill_some ys : fill (map Some ys) = ys.
Proof. induction ys; simpl; congruence. Qed.
Lemma listed_keeps p xs rows : result_only (inputs p) = true -> given xs = inputs p -> keeps_promise p xs rows ->
  keeps_promise (listed_promise p) xs [removelast xs ++ [Some (Tup (map last_value rows))]].
Proof.
  intros R G [_ F]. rewrite <-G in R. destruct (result_only_split _ R) as (ys&->). split; [reflexivity|]. constructor; [|constructor].
  rewrite removelast_last. repeat split.
  - rewrite !app_length. reflexivity.
  - apply Forall_app; split; [|repeat constructor]. clear. induction ys; constructor; auto.
  - intros i v H. destruct (Nat.lt_ge_cases i (length (map Some ys))) as [L|L].
    + rewrite app_nth1 in * by exact L. exact H.
    + rewrite app_nth2 in H by exact L. destruct (i - _) as [|[|?]]; discriminate.
  - assert (N: length (inputs p) = S (length ys)) by (rewrite <-G; unfold given; rewrite map_length,app_length,map_length; simpl; lia).
    unfold true_of,listed_promise. cbn [gives]. rewrite N. cbn [pred].
    assert (Fl: fill (map Some ys ++ [Some (Tup (map last_value rows))]) = ys ++ [Tup (map last_value rows)]).
    { unfold fill. rewrite map_app. f_equal. apply fill_some. }
    cbn [forallb]. apply andb_true_iff; split.
    { unfold fact_holds,reading. cbn [fst snd holds eval inputs_of]. rewrite Fl,app_nth2,Nat.sub_diag by lia. reflexivity. }
    apply forallb_forall. intros f If. apply in_map_iff in If as (g&<-&If). unfold fact_holds,reading. cbn [fst snd holds eval inputs_of answers followed].
    rewrite Fl,(app_nth2 ys _ nowhere (le_n _)),Nat.sub_diag. cbn [nth items]. rewrite eqb_true_iff. apply forallb_forall. intros v V.
    apply in_map_iff in V as (r&<-&V). rewrite Forall_forall in F. destruct (F _ V) as (L&K&E&T). unfold true_of in T. rewrite forallb_forall in T.
    specialize (T _ If). unfold fact_holds,reading in T. rewrite <-T. f_equal. apply subst_holds.
    split; [reflexivity|]. split; [reflexivity|]. cbn [inputs_of]. rewrite app_length,map_length in L. cbn [length] in L.
    assert (Q: r = map Some ys ++ [last r None]).
    { assert (Rn: r <> []) by (intros ->; simpl in L; lia). rewrite (last_split r None Rn) at 1. f_equal.
      apply (nth_ext _ _ None None); [rewrite removelast_length,L,map_length; lia|]. intros i I. rewrite removelast_length,L in I. cbn [pred] in I.
      assert (I': i < length ys) by lia. destruct (nth_error ys i) as [y|] eqn:Y; [|apply nth_error_None in Y; lia].
      assert (M: nth i (map Some ys) None = Some y) by (apply nth_error_nth; now apply map_nth_error).
      rewrite M. specialize (E i y). rewrite app_nth1 in E by (rewrite map_length; lia). specialize (E M).
      rewrite (last_split r None Rn),app_nth1 in E by (rewrite removelast_length; lia). exact E. }
    assert (Fr: fill r = ys ++ [last_value r]).
    { transitivity (fill (map Some ys ++ [last r None])); [now rewrite <-Q|]. unfold fill. rewrite map_app.
      change (map _ (map Some ys)) with (fill (map Some ys)). rewrite fill_some. reflexivity. }
    intros k. rewrite Fr. unfold as_item. destruct (Nat.eqb_spec k (length ys)) as [->|Ne].
    + rewrite app_nth2,Nat.sub_diag by lia. reflexivity.
    + cbn [eval inputs_of nth]. destruct (Nat.lt_ge_cases k (length ys)); [now rewrite !app_nth1 by lia|].
      rewrite !nth_overflow by (rewrite app_length; simpl; lia). reflexivity.
Qed.
Lemma headed_keeps p xs rows : keeps_promise p xs rows -> keeps_promise (headed_promise p) xs (firstn 1 rows).
Proof.
  intros [C F]. split.
  - cbn [headed_promise eff]. destruct (eff p); destruct rows as [|r [|? ?]]; simpl in *; auto.
  - destruct rows as [|r rows]; [constructor|]. cbn [firstn]. constructor; [exact (Forall_inv F)|constructor].
Qed.
Lemma headed_formed p : well_formed p = true -> well_formed (headed_promise p) = true.
Proof. exact (fun H => H). Qed.

Lemma absurd_sound en w : sat en w -> absurd w = true -> False.
Proof.
  intros S. unfold absurd. rewrite orb_true_iff. intros [A|A]; [|eapply contradicts_sound; [exact S| |exact A]; constructor].
  apply existsb_exists in A as ([q b]&F&A). destruct q; try discriminate. destruct (surely_int w e) as [c|] eqn:C; [|discriminate].
  apply (surely_int_sound _ _ _ _ S) in C. unfold sat in S. rewrite forallb_forall in S. specialize (S _ F). unfold fact_holds in S.
  cbn [fst snd holds] in S. rewrite C in S. destruct b,c; discriminate.
Qed.
(* Exploring: some world of the search is the real one. *)
Lemma explore_sound en library own cur f real :
  (forall who xs p, In p (offers library own who) -> matches en p xs -> allowed en cur who p xs ->
     real who xs = Good (answers en who xs) /\ kept en p xs (answers en who xs)) ->
  forall fuel splits learnt w, sat en learnt -> sat en w -> explore library own cur f fuel splits learnt w = None ->
  exists w', sat en w' /\ f w' = Good tt.
Proof.
  intros P fuel; induction fuel; intros splits learnt w L S E; cbn [explore] in E;
    assert (A: sat en (learnt ++ w)) by (unfold sat in *; rewrite forallb_app,L; exact S);
    destruct (f (learnt ++ w)) as [[]|[q|r]] eqn:F; try discriminate; eauto.
  destruct splits as [|n]; [discriminate|]. destruct (decide w q) as [b|] eqn:D.
  { eapply (IHfuel _ ((q,b)::learnt)); [|exact S|exact E]. unfold sat. cbn [forallb]. unfold fact_holds at 1. cbn [fst snd].
    rewrite (decide_sound _ _ _ _ S D),eqb_reflx. exact L. }
  cbv zeta in E. destruct (holds en q) eqn:Q.
  - assert (S': sat en ((q,true)::consequences (learnt ++ w) library own cur q ++ w)).
    { unfold sat. cbn [app forallb]. rewrite forallb_app. unfold fact_holds at 1. cbn [fst snd].
      rewrite Q. cbn [Bool.eqb andb]. apply andb_true_iff; split; [|exact S]. eapply consequences_sat; eauto. }
    destruct (absurd ((q,true)::_)) eqn:C; [exfalso; eapply absurd_sound; [exact S'|exact C]|].
    destruct (explore _ _ _ _ fuel n learnt ((q,true)::_)) eqn:E1; [discriminate|]. eapply IHfuel; [exact L|exact S'|exact E1].
  - assert (S': sat en ((q,false)::w)) by (unfold sat; cbn [forallb]; unfold fact_holds at 1; cbn [fst snd]; rewrite Q; exact S).
    destruct (if absurd ((q,true)::_) then _ else _); [discriminate|].
    destruct (impossible (learnt ++ w) library own cur q) eqn:Im; [assert (T: holds en q = true) by (eapply (impossible_sound en (learnt ++ w) A library own cur real P); exact Im); congruence|].
    destruct (absurd ((q,false)::w)) eqn:C; [exfalso; eapply absurd_sound; [exact S'|exact C]|]. eapply IHfuel; [exact L|exact S'|exact E].
Qed.
Lemma first_bad_sound en library own cur f real :
  (forall who xs p, In p (offers library own who) -> matches en p xs -> allowed en cur who p xs ->
     real who xs = Good (answers en who xs) /\ kept en p xs (answers en who xs)) ->
  forall w, sat en w -> first_bad library own cur f w = None -> exists w', sat en w' /\ f w' = Good tt.
Proof.
  intros P w S E. unfold first_bad in E. destruct (absurd w) eqn:C; [exfalso; eapply absurd_sound; [exact S|exact C]|].
  eapply explore_sound; [exact P| |exact S|exact E]. reflexivity.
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
  assert (T: forallb (fun r0 => forallb (fun f => fact_holds en (subst_query (at_places (filled r0)) (fst f),snd f)) (gives p)) srows = true).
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
Notation bounded := (fun k => reach (run k (map body (r::rest))) (fun i => run k (skipn i (map body rest)))).
Hypothesis formed : forall who q, In q (offers library (promises r) who) -> well_formed q = true.
Hypothesis earlier : forall i q xs, In q (nth i library []) -> fits_promise q xs ->
  exists rows, ends (skipn i (map body rest)) xs rows /\ keeps_promise q xs rows.
Variables (p:promise) (xs:row val).
Hypothesis mine : In p (promises r).
Hypothesis fit : fits_promise p xs.
Hypothesis checked : complaint library r p = None.
Definition level q ys := measured (reading ys) q ys.
Hypothesis smaller_ends : forall q ys, In q (promises r) -> fits_promise q ys -> less_than (level q ys) (level p xs) = true ->
  exists rows, ends (map body (r::rest)) ys rows /\ keeps_promise q ys rows.
Fixpoint open_b who q ys := match who with Earlier _ => true
  | Listed f | Headed f => open_b f q ys | Self => less_than (level q ys) (level p xs) end.
Lemma open_same who q q' ys : measure q = measure q' -> open_b who q ys = open_b who q' ys.
Proof. intros E. induction who; cbn [open_b]; auto. unfold level, measured. now rewrite E. Qed.
Definition proper who ys := existsb (fun q => fits_b q ys && open_b who q ys) (offers library (promises r) who).

Lemma proper_ends who ys : proper who ys = true -> exists rows,
  (exists n, forall m, n <= m -> bounded m who ys = Good rows) /\
  forall q, In q (offers library (promises r) who) -> fits_promise q ys -> open_b who q ys = true -> keeps_promise q ys rows.
Proof.
  assert (one: forall q, In q (offers library (promises r) who) -> fits_promise q ys -> open_b who q ys = true ->
     exists rows, (exists n, forall m, n <= m -> bounded m who ys = Good rows) /\ keeps_promise q ys rows).
  { induction who as [|i|f IH|f IH]; intros q Q F O; cbn [offers open_b reach] in *.
    - now apply smaller_ends.
    - now apply earlier.
    - apply in_map_iff in Q as (q'&<-&Q). apply filter_In in Q as [Q R].
      rewrite (open_same f _ q') in O by reflexivity. destruct (IH q' Q F O) as (rows&(n&N)&K). eexists. split.
      + exists n. intros m M. unfold listed. rewrite N by exact M. reflexivity.
      + apply listed_keeps; auto. apply (proj1 F).
    - apply in_map_iff in Q as (q'&<-&Q). rewrite (open_same f _ q') in O by reflexivity. destruct (IH q' Q F O) as (rows&(n&N)&K). eexists. split.
      + exists n. intros m M. unfold headed. rewrite N by exact M. reflexivity.
      + now apply headed_keeps. }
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
Proof.
  revert rows; induction who; intros rows L; cbn [reach]; try (now apply run_stable); unfold listed,headed;
    destruct (reach _ _ who ys) as [rs|] eqn:E in |- * at 1; try discriminate; rewrite (IHwho _ L E); auto.
Qed.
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
    { clear Q M. revert A. induction who; cbn [allowed open_b]; auto. rewrite Ql.
      change (map (fun e => num (eval (en c) e)) (measure p)) with (measured (en c) p xs). now rewrite Wl. }
    assert (Pr: proper who ys = true).
    { unfold proper. apply existsb_exists. exists q; split; auto. apply andb_true_iff; split; auto. now apply fits_b_true. }
    unfold by_promise. rewrite Pr. split; auto. apply keeps_kept; auto. simpl. now apply (proj2 (reply_good _ _ Pr)). }
  assert (J: forall c, exists rows, invoke enact_val (follow by_promise c) Tup set_val (body r) (counting p) xs = Good rows /\ keeps_promise p xs rows).
  { intros c. unfold complaint in checked. rewrite W in checked.
    assert (Sat: sat (en c) (needs p)).
    { destruct fit as [_ F]. unfold sat, true_of in *. unfold well_formed in W. apply andb_true_iff in W as [W _]. apply andb_true_iff in W as [W _].
      rewrite <-F. now apply (facts_eval _ _ W). }
    destruct (first_bad_sound (en c) _ _ _ _ _ (P c) _ Sat checked) as (w&Sw&Jw).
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
  pose proof (invoke_pointwise (bounded m) (bounded m) (body r) (counting p) false xs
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
  intros H. induction who as [|i|f IH|f IH]; intros q Q; cbn [offers] in Q; [eauto| | |].
  2:{ apply in_map_iff in Q as (q'&<-&Q). apply filter_In in Q as [Q R]. apply listed_formed; auto. }
  2:{ apply in_map_iff in Q as (q'&<-&Q). apply headed_formed; auto. }
  change [] with (promises (Relation [] No)) in Q. rewrite map_nth in Q.
  destruct (Nat.lt_ge_cases i (length code)) as [L|L]; [|rewrite nth_overflow in Q by auto; destruct Q].
  apply (approve_skip (S i)) in H. simpl in H. rewrite <-(firstn_skipn i code) in Q.
  destruct (skipn i code) as [|r' code'] eqn:E.
  { assert (length (skipn i code) = 0) by now rewrite E. rewrite skipn_length in H0. lia. }
  rewrite app_nth2 in Q by (rewrite firstn_length; lia). rewrite firstn_length,Nat.min_l,Nat.sub_diag in Q by lia. simpl in Q. eauto.
Qed.
(* Measures of one length cannot go down forever. *)
Lemma less_than_ends : well_founded (fun a b => less_than a b = true).
Proof.
  assert (H: forall k l, length l = k -> Acc (fun a b => less_than a b = true) l).
  { induction k as [|k IH]; intros l L.
    - destruct l; [|discriminate]. constructor. intros [|? ?] X; discriminate.
    - destruct l as [|c cs]; [discriminate|]. injection L as L. remember (Z.to_nat (c + 1)) as d. revert c Heqd cs L.
      induction d as [d IHd] using lt_wf_ind. intros c -> cs L. pose proof (IH cs L) as A. induction A as [cs _ IHA].
      constructor. intros [|n ns] X; [discriminate|]. unfold less_than in X. cbn [length below] in X. apply andb_true_iff in X as [E X].
      apply Nat.eqb_eq in E. injection E as E. apply orb_true_iff in X as [X|X]; apply andb_true_iff in X as [X Y].
      + apply Z.leb_le in X. apply Z.ltb_lt in Y. apply (IHd (Z.to_nat (n + 1)) ltac:(lia) n eq_refl). congruence.
      + apply Z.eqb_eq in X as ->. apply IHA; [|congruence]. unfold less_than. rewrite E,Nat.eqb_refl. exact Y. }
  intros l. exact (H _ l eq_refl).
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
  intros p xs. remember (level p xs) as d. revert p xs Heqd. induction d as [d IHd] using (well_founded_induction less_than_ends).
  intros p xs -> P F. apply step; auto.
  - intros who q. now apply approve_formed.
  - intros q ys Q G L. exact (IHd _ L q ys eq_refl Q G).
Qed.
