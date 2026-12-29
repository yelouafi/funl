(* An approved program keeps its promises, and every call it promises ends. *)
Require Export CheckSound Limit.
From Coq Require ConstructiveEpsilon.

(* What a program's types accept. A relation used as a type accepts arguments
   that fit one of its tests if it has an answer for them. Its number counts
   the relations before it. *)
Definition alone (vs:list val) := Env (vs ++ [nowhere]) (fun _ _ => []) (fun _ => 0) (fun _ _ => false).
Definition fits_test vs p := is_test p && (length (inputs p) =? S (length vs)) && forallb (fact_holds (alone vs)) (needs p).
Definition takes r vs := is_type r && existsb (fits_test vs) (promises r).
Definition agrees (code:list relation) (kinds:acceptance) := forall i r vs rows, nth_error code i = Some r -> takes r vs = true ->
  (exists n, forall m, n <= m -> run m (skipn i (map body code)) (map Some vs ++ [None]) = Good rows) ->
  kinds (length code - S i) vs = (0 <? length rows).

Lemma nth_library code i : nth i (library_of code) [] = match nth_error code i with Some r => offered (length code - S i) r | None => [] end.
Proof.
  revert i; induction code as [|r code IH]; intros [|i]; cbn [library_of nth nth_error]; try exact (IH i); try reflexivity.
  simpl. now rewrite Nat.sub_0_r.
Qed.
Section Kinds.
Variable accepts : acceptance.
(* Facts of a promise only speak of places, so they need no calls to read. *)
Definition reading (r:row val) := Env (fill r) (fun _ _ => []) (fun _ => 0) accepts.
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
Lemma query_eval q : forall ok, query_over ok q = true -> forall a b, inputs_of a = inputs_of b ->
  (says_type q = true -> kinds a = kinds b) -> holds a q = holds b q.
Proof.
  induction q; intros ok O a' b' E Ek; cbn [query_over holds says_type] in *; try discriminate; try (apply andb_true_iff in O as [P Q]);
    repeat match goal with H: over_places _ ?e = true |- _ => rewrite (places_eval _ _ H a' b' E); clear H end; try reflexivity.
  2:{ rewrite (Ek eq_refl). f_equal. apply map_ext_in. intros e I. rewrite forallb_forall in O. exact (places_eval _ _ (O _ I) a' b' E). }
  induction (items (eval b' e)) as [|v vs IH]; auto. cbn [forallb]. rewrite IH. f_equal. f_equal. apply (IHq _ Q); cbn; [now rewrite E|assumption].
Qed.
(* Facts that say nothing of types do not depend on what these accept. *)
Lemma plain_eval ok fs : forallb (fact_over ok) fs = true -> existsb (fun f => says_type (fst f)) fs = false ->
  forall a b, inputs_of a = inputs_of b -> forallb (fact_holds a) fs = forallb (fact_holds b) fs.
Proof.
  intros O N a b E; induction fs as [|[q t] fs IH]; simpl in *; auto. apply andb_true_iff in O as [O1 O2]. apply orb_false_iff in N as [N1 N2].
  rewrite (IH O2 N2). f_equal. unfold fact_holds,fact_over in *; cbn [fst snd] in *. f_equal. apply (query_eval q ok); auto. congruence.
Qed.
Lemma facts_eval ok fs : forallb (fact_over ok) fs = true -> forall a b, inputs_of a = inputs_of b -> kinds a = kinds b ->
  forallb (fact_holds a) fs = forallb (fact_holds b) fs.
Proof.
  intros O a b E Ek; induction fs as [|[q t] fs IH]; simpl in *; auto. apply andb_true_iff in O as [O1 O2].
  rewrite (IH O2). f_equal. unfold fact_holds,fact_over in *; cbn [fst snd] in *. f_equal. now apply (query_eval q ok).
Qed.
Lemma well_formed_parts p : well_formed p = true ->
  (forall en xs, kinds en = accepts -> matches en p xs <-> fits_promise p xs) /\
  (forall en xs, measured en p xs = measured (reading xs) p xs) /\
  (forall en r, kinds en = accepts -> facts_at en r (gives p) <-> true_of r (gives p) = true).
Proof.
  unfold well_formed. intros H. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  repeat split; intros.
  - now destruct H0.
  - destruct H0 as [_ F]. unfold facts_at in F. unfold true_of. rewrite <-F. now apply (facts_eval _ _ H1).
  - now destruct H0.
  - destruct H0 as [_ F]. unfold true_of in F. unfold facts_at. rewrite <-F. now apply (facts_eval _ _ H1).
  - unfold measured. apply map_ext_in. intros e I. rewrite forallb_forall in H2. f_equal. now apply (places_eval _ _ (H2 _ I)).
  - unfold facts_at in H0. unfold true_of. rewrite <-H0. now apply (facts_eval _ _ H3).
  - unfold true_of in H0. unfold facts_at. rewrite <-H0. now apply (facts_eval _ _ H3).
Qed.
Lemma keeps_kept en p xs rows : kinds en = accepts -> well_formed p = true -> keeps_promise p xs rows <-> kept en p xs rows.
Proof.
  intros Ek W. destruct (well_formed_parts _ W) as (_&_&G). unfold keeps_promise,kept.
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
  2:{ rewrite forallb_forall in *. intros x X. apply in_map_iff in X as (e&<-&X). eauto. }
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
    split; [reflexivity|]. split; [now split|]. cbn [inputs_of]. rewrite app_length,map_length in L. cbn [length] in L.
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
Notation library := (library_of rest).
Notation bounded := (fun k => reach (run k (map body (r::rest))) (fun i => run k (skipn i (map body rest)))).
Hypothesis formed : forall who q, In q (offers library (promises r) who) -> well_formed q = true.
Hypothesis earlier : forall i q xs, In q (nth i library []) -> fits_promise q xs ->
  exists rows, ends (skipn i (map body rest)) xs rows /\ keeps_promise q xs rows.
Variables (p:promise) (xs:row val).
Hypothesis mine : In p (promises r).
Hypothesis fit : fits_promise p xs.
Hypothesis checked : complaint rest r p = None.
Hypothesis agreed : agrees rest accepts.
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

Lemma ends_by who ys rs : by_promise who ys = Good rs -> exists n, forall m, n <= m -> bounded m who ys = Good rs.
Proof.
  intros H. unfold by_promise in H. destruct (proper who ys) eqn:Pr; [|discriminate]. injection H as <-. now apply (proj1 (reply_good _ _ Pr)).
Qed.
(* The run of a body on promises is the run of its relation. *)
Lemma run_body m g code d xs' rows : invoke enact_val (exact (reach (run m (g::code)) (fun i => run m (skipn i code)))) Tup set_val g d xs' = Good rows ->
  run (S m) (g::code) xs' = Good rows.
Proof.
  intros N. cbn [run]. set (c := reach _ _) in *.
  pose proof (invoke_pointwise c c g d false xs'
    (fun who ys => match c who ys as o return outs _ eq o o with Good _ => ex_intro _ _ (conj eq_refl eq_refl) | Halt _ => or_intror eq_refl end)) as X.
  rewrite N in X. destruct X as (b&X&<-). exact X.
Qed.

(* Unfolding a type is right, as a type is what its relation does. *)
Section Unfold.
Variable c : nat -> nat.
Notation en := (Env (fill xs) reply c accepts).
Hypothesis P : forall who ys q, In q (offers library (promises r) who) -> matches en q ys -> allowed en (measure p) who q ys ->
  by_promise who ys = Good (answers en who ys) /\ kept en q ys (answers en who ys).
Lemma seen_reach m i r' code : skipn i (map body rest) = body r'::code -> code = skipn (S i) (map body rest) -> forall who ys,
  bounded m (seen_from i who) ys = reach (run m (body r'::code)) (fun j => run m (skipn j code)) who ys.
Proof.
  intros E -> who. induction who as [|j|f IH|f IH]; intros ys; cbn [seen_from reach].
  - now rewrite E.
  - f_equal. rewrite skipn_skipn. f_equal. lia.
  - unfold listed. now rewrite IH.
  - unfold headed. now rewrite IH.
Qed.
Lemma try_type_sound w i r' es srows : sat en w -> nth_error rest i = Some r' -> takes r' (map (eval en) es) = true ->
  try_type rest (promises r) (measure p) w i r' es = Good srows ->
  accepts (length rest - S i) (map (eval en) es) = (0 <? length srows).
Proof.
  intros Sw N T E. unfold try_type in E. set (vs := map (eval en) es).
  assert (R: outs (fun _ => True) (Forall2 (Forall2 (maybe (fun e v => eval en e = v))))
     (invoke (enact_sym w) (fun d t who => call_sym w library (promises r) (measure p) d t (seen_from i who)) Tuple (set_sym w)
        (body r') true (map Some es ++ [None]))
     (invoke enact_val (follow (fun who => by_promise (seen_from i who)) c) Tup set_val (body r') true (map Some vs ++ [None]))).
  { apply (invoke_related _ eq).
    - intros; now apply enact_related'.
    - intros d d' t who as_ ys <- H.
      change (outs (fun _ => True) (Forall2 (Forall2 (maybe (fun e v => eval en e = v))))
        (call_sym w library (promises r) (measure p) d t (seen_from i who) as_) (follow by_promise (followed en) d t (seen_from i who) ys)).
      eapply call_related'; eauto.
    - intros es' vs' H. simpl. f_equal. clear - H. induction H; simpl; congruence.
    - intros; now apply set_related'.
    - reflexivity.
    - reflexivity.
    - apply Forall2_app; [|repeat constructor]. subst vs. clear. induction es; constructor; simpl; auto. }
  rewrite E in R. destruct R as (rows&I&R). apply Forall2_length in R. unfold row in *. rewrite R. clear E R srows.
  rewrite invoke_counted in I.
  destruct (tends_invoke (fun who => by_promise (seen_from i who)) (fun m who => bounded m (seen_from i who))
    (fun who ys rs H => ends_by (seen_from i who) ys rs H) _ _ _ _ I) as (n&N').
  apply (agreed i r' vs rows N T). exists (S n). intros m M. destruct m as [|m]; [lia|].
  specialize (N' m ltac:(lia)).
  assert (Sk: skipn i (map body rest) = body r'::skipn (S i) (map body rest)).
  { clear - N. revert i N. induction rest as [|r0 l IH]; intros [|i] N; try discriminate.
    - injection N as ->. reflexivity.
    - exact (IH i N). }
  rewrite Sk. apply (run_body m _ _ true).
  pose proof (invoke_pointwise (fun who => bounded m (seen_from i who))
    (reach (run m (body r'::skipn (S i) (map body rest))) (fun j => run m (skipn j (skipn (S i) (map body rest))))) (body r') true true (map Some vs ++ [None])) as X.
  match type of X with ?A -> _ => assert (A0: A) end.
  { intros who ys. rewrite (seen_reach m i r' _ Sk eq_refl who ys).
    destruct (reach _ _ who ys) as [rs|h]; [eexists; split; reflexivity|right; reflexivity]. }
  specialize (X A0). cbv beta in X,N'. rewrite N' in X. destruct X as (b&X&<-). exact X.
Qed.
Lemma surely_takes_sound w r' es : sat en w -> (forall q, In q (promises r') -> well_formed q = true) -> surely_takes w r' es = true ->
  takes r' (map (eval en) es) = true.
Proof.
  intros Sw W T. unfold surely_takes in T. unfold takes. apply andb_true_iff in T as [-> T]. cbn [andb].
  apply existsb_exists in T as (q&Q&T). apply existsb_exists. exists q. split; auto. apply andb_true_iff in T as [T N]. apply andb_true_iff in T as [T L].
  unfold fits_test. rewrite T,map_length,L. cbn [andb]. specialize (W _ Q). unfold well_formed in W. apply andb_true_iff in W as [W _]. apply andb_true_iff in W as [W _].
  unfold is_test in T. apply andb_true_iff in T as [T _]. apply andb_true_iff in T as [_ T]. apply negb_true_iff in T.
  rewrite (plain_eval _ _ W T _ (Env (map (eval en) (es ++ [Const 0])) (answers en) (followed en) (kinds en))) by (cbn [alone inputs_of]; now rewrite map_app).
  rewrite forallb_forall in *. intros f F. specialize (N _ F). unfold fact_holds. rewrite <-(subst_holds _ _ _ _ (placed_row en (es ++ [Const 0]))).
  destruct (decide_plain _ _) eqn:D; [|discriminate]. now rewrite (decide_plain_sound _ _ _ _ Sw D).
Qed.
Lemma unfold_sound w facts other : sat en w -> forallb (fact_holds en) facts = true ->
  unfold_types rest (promises r) (measure p) w facts other = Good tt -> other = Good tt.
Proof.
  intros Sw; induction facts as [|[q b] facts IH]; intros F U; [exact U|]. cbn [forallb] in F. apply andb_true_iff in F as [F1 F].
  specialize (IH F). cbn [unfold_types] in U. destruct q; auto. destruct (nth_error rest _) as [r'|] eqn:N; auto.
  destruct ((_ <? _) && _) eqn:G; auto. apply andb_true_iff in G as [L G]. apply Nat.ltb_lt in L.
  apply (surely_takes_sound _ _ _ Sw) in G.
  2:{ intros q Q. apply (formed (Earlier (length rest - S kind))). cbn [offers]. rewrite nth_library,N. unfold offered. apply in_or_app; now right. }
  destruct (try_type _ _ _ _ _ _ _) as [rows|[]] eqn:E; auto; try discriminate.
  destruct (Bool.eqb _ b) eqn:B; auto. exfalso. pose proof (try_type_sound _ _ _ _ _ Sw N G E) as A.
  replace (length rest - S (length rest - S kind)) with kind in A by lia.
  unfold fact_holds in F1. cbn [fst snd holds] in F1. change (kinds en) with accepts in F1. rewrite A in F1. congruence.
Qed.
Lemma with_types_sound n f w : sat en w -> with_types rest (promises r) (measure p) n f w = Good tt -> f w = Good tt.
Proof.
  intros Sw H. unfold with_types in H. destruct (f w) as [[]|[]]; auto; try discriminate. exfalso.
  apply unfold_sound in H; [discriminate|exact Sw|]. unfold sat in Sw. rewrite forallb_forall in *. intros x X. apply Sw.
  unfold of_types in X. set (l := _ ++ _) in X.
  assert (I: In x l) by (rewrite <-(firstn_skipn mostUnfolded); apply in_or_app; now left).
  subst l. apply in_app_or in I. destruct I as [I|I]; apply filter_In in I; now apply in_rev.
Qed.
End Unfold.

Lemma step : exists rows, ends (map body (r::rest)) xs rows /\ keeps_promise p xs rows.
Proof.
  pose proof (formed Self p mine) as W. destruct (well_formed_parts _ W) as (Wm&Wl&Wg).
  set (en c := Env (fill xs) reply c accepts).
  assert (P: forall c who ys q, In q (offers library (promises r) who) -> matches (en c) q ys -> allowed (en c) (measure p) who q ys ->
     by_promise who ys = Good (answers (en c) who ys) /\ kept (en c) q ys (answers (en c) who ys)).
  { intros c who ys q Q M A. pose proof (formed _ _ Q) as Wq. destruct (well_formed_parts _ Wq) as (Qm&Ql&_).
    apply (Qm (en c) _ eq_refl) in M. assert (O: open_b who q ys = true).
    { clear Q M. revert A. induction who; cbn [allowed open_b]; auto. rewrite Ql.
      change (map (fun e => num (eval (en c) e)) (measure p)) with (measured (en c) p xs). now rewrite Wl. }
    assert (Pr: proper who ys = true).
    { unfold proper. apply existsb_exists. exists q; split; auto. apply andb_true_iff; split; auto. now apply fits_b_true. }
    unfold by_promise. rewrite Pr. split; auto. apply (keeps_kept (en c)); auto. simpl. now apply (proj2 (reply_good _ _ Pr)). }
  assert (J: forall c, exists rows, invoke enact_val (follow by_promise c) Tup set_val (body r) (counting p) xs = Good rows /\ keeps_promise p xs rows).
  { intros c. unfold complaint in checked. rewrite W in checked.
    assert (Sat: sat (en c) (needs p)).
    { destruct fit as [_ F]. unfold sat, true_of in *. unfold well_formed in W. apply andb_true_iff in W as [W _]. apply andb_true_iff in W as [W _].
      rewrite <-F. now apply (facts_eval _ _ W). }
    destruct (first_bad_sound (en c) _ _ _ _ _ (P c) _ Sat checked) as (w&Sw&Jw).
    apply (with_types_sound c (P c)) in Jw; [|exact Sw].
    destruct (judge_sound (en c) _ _ _ _ _ xs (P c) (proj1 fit) eq_refl _ Sw Jw) as (rows&I1&K). exists rows. split; auto.
    now apply (keeps_kept (en c) _ _ _ eq_refl). }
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
Lemma type_formed t p : well_formed p = true -> forall q, In q (type_promises t p) -> well_formed q = true.
Proof.
  unfold type_promises. intros W q Q. destruct (is_test p) eqn:T; [|destruct Q]. unfold is_test in T.
  apply andb_true_iff in T as [T _]. apply andb_true_iff in T as [R _].
  unfold well_formed in W. apply andb_true_iff in W as [W G]. apply andb_true_iff in W as [K0 M].
  assert (N: forall b, fact_over (fun k => nth k (inputs p) false) (Is t (map Arg (seq 0 (pred (length (inputs p))))),b) = true).
  { intros b. unfold fact_over. cbn [fst query_over]. apply forallb_forall. intros x X. apply in_map_iff in X as (k&<-&K). apply in_seq in K. cbn [over_places].
    unfold result_only in R. apply andb_true_iff in R as [_ R]. rewrite forallb_forall in R.
    assert (Ne: inputs p <> []) by (intros E; rewrite E in K; simpl in K; lia).
    assert (N: nth k (inputs p) false = nth k (removelast (inputs p)) false).
    { rewrite (last_split _ false Ne) at 1. apply app_nth1. rewrite removelast_length. lia. }
    rewrite N. apply R,nth_In. rewrite removelast_length. lia. }
  destruct Q as [<-|[<-|[]]]; unfold well_formed; cbn [inputs needs gives measure]; rewrite forallb_app; cbn [forallb]; rewrite N,K0,M; [exact G|reflexivity].
Qed.
Lemma offered_formed t r : (forall q, In q (promises r) -> well_formed q = true) -> forall q, In q (offered t r) -> well_formed q = true.
Proof.
  intros H q Q. unfold offered in Q. apply in_app_or in Q as [Q|Q]; [|auto]. destruct (is_type r); [|destruct Q].
  apply in_flat_map in Q as (p&P&Q). eapply type_formed; eauto.
Qed.
Lemma approve_own r code : approve_all (r::code) = true -> forall q, In q (promises r) -> well_formed q = true.
Proof.
  intros H q Q. simpl in H. apply andb_true_iff in H as [_ H]. rewrite forallb_forall in H. specialize (H _ Q).
  unfold complaint in H. destruct (well_formed q); [auto|discriminate].
Qed.
Lemma skipn_nth {A} (l:list A) i x : nth_error l i = Some x -> skipn i l = x::skipn (S i) l.
Proof. revert i; induction l as [|y l IH]; intros [|i] E; try discriminate; [now injection E as ->|exact (IH i E)]. Qed.
Lemma approve_formed code who r : approve_all (r::code) = true -> forall q, In q (offers (library_of code) (promises r) who) -> well_formed q = true.
Proof.
  intros H. induction who as [|i|f IH|f IH]; intros q Q; cbn [offers] in Q; [eapply approve_own; eauto| | |].
  2:{ apply in_map_iff in Q as (q'&<-&Q). apply filter_In in Q as [Q R]. apply listed_formed; auto. }
  2:{ apply in_map_iff in Q as (q'&<-&Q). apply headed_formed; auto. }
  rewrite nth_library in Q. destruct (nth_error code i) as [r'|] eqn:N; [|destruct Q].
  apply (approve_skip (S i)) in H. cbn [skipn] in H. rewrite (skipn_nth _ _ _ N) in H.
  eapply offered_formed; [|exact Q]. exact (approve_own _ _ H).
Qed.
Lemma agrees_skip code i : agrees code accepts -> agrees (skipn i code) accepts.
Proof.
  intros A j r vs rows N T E. rewrite skipn_length. replace (length code - i - S j) with (length code - S (i + j)) by lia.
  apply (A (i + j) r); auto.
  - rewrite <-N. clear. revert i; induction code as [|x code IH]; intros [|i]; simpl; auto; now destruct j.
  - rewrite <-skipn_map,skipn_skipn in E. now rewrite Nat.add_comm.
Qed.
(* What a test needs does not depend on what types accept. *)
Lemma fill_args vs : fill (map Some vs ++ [None]) = vs ++ [nowhere].
Proof. unfold fill. rewrite map_app. fold (fill (map Some vs)). now rewrite fill_some. Qed.
Lemma test_needs p vs : well_formed p = true -> is_test p = true -> true_of (map Some vs ++ [None]) (needs p) = forallb (fact_holds (alone vs)) (needs p).
Proof.
  intros W T. unfold well_formed in W. apply andb_true_iff in W as [W _]. apply andb_true_iff in W as [W _].
  unfold is_test in T. apply andb_true_iff in T as [T _]. apply andb_true_iff in T as [_ T]. apply negb_true_iff in T.
  unfold true_of. apply (plain_eval _ _ W T). cbn [reading alone inputs_of]. apply fill_args.
Qed.
(* What a type promises follows from what its relation promises. *)
Lemma offered_kept r rest : agrees (r::rest) accepts -> (forall p, In p (promises r) -> well_formed p = true) ->
  (forall p xs, In p (promises r) -> fits_promise p xs -> exists rows, ends (map body (r::rest)) xs rows /\ keeps_promise p xs rows) ->
  forall q xs, In q (offered (length rest) r) -> fits_promise q xs -> exists rows, ends (map body (r::rest)) xs rows /\ keeps_promise q xs rows.
Proof.
  intros A W H q xs Q F. unfold offered in Q. apply in_app_or in Q as [Q|Q]; [|auto]. destruct (is_type r) eqn:Ty; [|destruct Q].
  apply in_flat_map in Q as (p&P&Q). unfold type_promises in Q. destruct (is_test p) eqn:T; [|destruct Q].
  pose proof T as T'. unfold is_test in T'. apply andb_true_iff in T' as [T' Ef]. apply andb_true_iff in T' as [R _].
  assert (G: given xs = inputs p) by (destruct F as [F _]; destruct Q as [<-|[<-|[]]]; exact F).
  rewrite <-G in R. destruct (result_only_split _ R) as (ys&->).
  assert (Np: true_of (map Some ys ++ [None]) (needs p) = true).
  { destruct F as [_ F]. unfold true_of in *. destruct Q as [<-|[<-|[]]]; cbn [needs] in F; rewrite forallb_app in F; now apply andb_true_iff in F as [F _]. }
  assert (Fp: fits_promise p (map Some ys ++ [None])) by (split; [exact G|exact Np]).
  destruct (H p _ P Fp) as (rows&E&C&K). exists rows. split; [exact E|].
  assert (L: length (inputs p) = S (length ys)) by (rewrite <-G; unfold given; rewrite map_length,app_length,map_length; simpl; lia).
  assert (V: accepts (length rest) ys = (0 <? length rows)).
  { replace (length rest) with (length (r::rest) - S 0) by (simpl; lia). apply (A 0 r); [reflexivity| |exact E].
    unfold takes. rewrite Ty. cbn [andb]. apply existsb_exists. exists p. split; [exact P|]. unfold fits_test.
    rewrite T,L,Nat.eqb_refl. cbn [andb]. rewrite <-(test_needs _ _ (W _ P) T). exact Np. }
  assert (B: forall b, true_of (map Some ys ++ [None]) (needs p ++ [(Is (length rest) (map Arg (seq 0 (pred (length (inputs p))))),b)]) = Bool.eqb (0 <? length rows) b).
  { intros b. unfold true_of in *. rewrite forallb_app,Np. cbn [forallb andb]. rewrite andb_true_r. unfold fact_holds,reading. cbn [fst snd holds kinds]. rewrite <-V. do 2 f_equal.
    rewrite L. cbn [pred]. rewrite map_map. cbn [eval inputs_of]. rewrite fill_args.
    apply (nth_ext _ _ nowhere nowhere); [now rewrite map_length,seq_length|]. intros k K'. rewrite map_length,seq_length in K'.
    rewrite (nth_indep _ nowhere (nth 0 (ys ++ [nowhere]) nowhere)) by (now rewrite map_length,seq_length).
    rewrite (map_nth (fun k => nth k (ys ++ _) nowhere)),seq_nth by exact K'. now rewrite app_nth1. }
  destruct F as [_ F]. destruct Q as [<-|[<-|[]]]; cbn [needs] in F; rewrite B in F; unfold keeps_promise; cbn [eff gives].
  - split; [|exact K]. destruct (eff p); try discriminate; destruct rows as [|? [|? ?]]; simpl in *; auto; discriminate.
  - destruct rows; [split; [reflexivity|constructor]|discriminate].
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
Theorem approved_promises r rest : approve_all (r::rest) = true -> agrees (r::rest) accepts ->
  forall p xs, In p (promises r) -> fits_promise p xs ->
  exists rows, ends (map body (r::rest)) xs rows /\ keeps_promise p xs rows.
Proof.
  remember (length rest) as size. revert r rest Heqsize. induction size as [size IHsize] using lt_wf_ind. intros r rest -> H A.
  assert (Ar: agrees rest accepts) by exact (agrees_skip _ 1 A).
  assert (E: forall i q ys, In q (nth i (library_of rest) []) -> fits_promise q ys ->
     exists rows, ends (skipn i (map body rest)) ys rows /\ keeps_promise q ys rows).
  { intros i q ys Q F. simpl in H. apply andb_true_iff in H as [H _]. apply (approve_skip i) in H.
    rewrite nth_library in Q. destruct (nth_error rest i) as [r'|] eqn:N; [|destruct Q].
    pose proof (skipn_length i rest) as K. rewrite skipn_map. apply (agrees_skip _ i) in Ar. rewrite (skipn_nth _ _ _ N) in *.
    set (rest' := skipn (S i) rest) in *. cbn [length] in K. replace (length rest - S i) with (length rest') in Q by lia.
    apply (offered_kept r' rest' Ar); auto; [exact (approve_own _ _ H)|]. apply (IHsize (length rest')); auto. lia. }
  assert (C: forall p, In p (promises r) -> complaint rest r p = None).
  { intros p P. simpl in H. apply andb_true_iff in H as [_ H]. rewrite forallb_forall in H. specialize (H _ P). now destruct (complaint _ _ _). }
  intros p xs. remember (level p xs) as d. revert p xs Heqd. induction d as [d IHd] using (well_founded_induction less_than_ends).
  intros p xs -> P F. apply step; auto.
  - intros who q. now apply approve_formed.
  - intros q ys Q G L. exact (IHd _ L q ys eq_refl Q G).
Qed.
End Kinds.

(* What the types of an approved program accept is a function: they all end. *)
Lemma agrees_length code kinds kinds' : (forall t vs, t < length code -> kinds t vs = kinds' t vs) -> agrees code kinds -> agrees code kinds'.
Proof.
  intros E A i r vs rows N T R. rewrite <-E; [eauto|]. assert (i < length code) by (apply nth_error_Some; congruence). lia.
Qed.
Theorem types_exist code : approve_all code = true -> exists kinds, agrees code kinds.
Proof.
  induction code as [|r rest IH]; intros H.
  { exists (fun _ _ => false). intros [|i] r vs rows N; discriminate. }
  pose proof H as H'. cbn [approve_all] in H'. apply andb_true_iff in H' as [Hr _]. destruct (IH Hr) as (old&O).
  set (xs vs := map Some vs ++ [None] : row val).
  assert (F: forall vs, takes r vs = true -> exists rows, ends (map body (r::rest)) (xs vs) rows).
  { (* Its own promise says nothing of its own type, so any choice for that will do. *)
    intros vs T. unfold takes in T. apply andb_true_iff in T as [_ T]. apply existsb_exists in T as (p&P&T).
    unfold fits_test in T. apply andb_true_iff in T as [T N]. apply andb_true_iff in T as [T L]. apply Nat.eqb_eq in L.
    rewrite <-(test_needs old p vs (approve_own _ _ H _ P) T) in N. unfold is_test in T. apply andb_true_iff in T as [T _]. apply andb_true_iff in T as [R _].
    assert (E: forall i q ys, In q (nth i (library_of rest) []) -> fits_promise old q ys ->
       exists rows, ends (skipn i (map body rest)) ys rows /\ keeps_promise old q ys rows).
    { intros i q ys Q G. rewrite nth_library in Q. destruct (nth_error rest i) as [r'|] eqn:Nr; [|destruct Q].
      pose proof (skipn_length i rest) as K. rewrite skipn_map. pose proof (agrees_skip old _ i O) as Oi. pose proof (approve_skip i _ Hr) as Hi.
      rewrite (skipn_nth _ _ _ Nr) in *. set (rest' := skipn (S i) rest) in *. cbn [length] in K. replace (length rest - S i) with (length rest') in Q by lia.
      apply (offered_kept old r' rest' Oi); auto; [exact (approve_own _ _ Hi)|]. now apply approved_promises. }
    assert (C: forall p, In p (promises r) -> complaint rest r p = None).
    { intros q Q. simpl in H. apply andb_true_iff in H as [_ H]. rewrite forallb_forall in H. specialize (H _ Q). now destruct (complaint _ _ _). }
    assert (All: forall d q ys, d = level old q ys -> In q (promises r) -> fits_promise old q ys ->
      exists rows, ends (map body (r::rest)) ys rows /\ keeps_promise old q ys rows).
    { induction d as [d IHd] using (well_founded_induction less_than_ends). intros q ys -> Q G. apply step; auto.
      - intros who q'. now apply approve_formed.
      - intros q' ys' Q' G' Lt. exact (IHd _ Lt q' ys' eq_refl Q' G'). }
    destruct (All _ p (xs vs) eq_refl P) as (rows&E'&_); [|eauto]. split; [|exact N].
    assert (Ne: inputs p <> []) by (intros X; rewrite X in L; discriminate). unfold result_only in R. apply andb_true_iff in R as [Rl Ri].
    rewrite (last_split _ true Ne). subst xs. unfold given. rewrite map_app,map_map. cbn [map]. apply negb_true_iff in Rl. rewrite Rl. f_equal.
    assert (Lr: length (removelast (inputs p)) = length vs) by (rewrite removelast_length; lia). clear - Ri Lr. revert vs Lr.
    induction (removelast (inputs p)) as [|b bs IHb]; intros [|v vs] Lr; try discriminate; [reflexivity|]. simpl in Ri. apply andb_true_iff in Ri as [-> Ri].
    cbn [map]. f_equal. apply IHb; auto. }
  assert (D: forall vs, takes r vs = true -> {n | is_good (run n (map body (r::rest)) (xs vs)) = true}).
  { intros vs T. apply ConstructiveEpsilon.constructive_indefinite_ground_description_nat.
    - intros n. destruct (is_good _); [left|right]; congruence.
    - destruct (F vs T) as (rows&n&N). exists n. now rewrite N. }
  set (new vs := match Bool.bool_dec (takes r vs) true with
    | left T => match run (proj1_sig (D vs T)) (map body (r::rest)) (xs vs) with Good rows => 0 <? length rows | Halt _ => false end
    | right _ => false end).
  exists (fun t vs => if t =? length rest then new vs else old t vs).
  intros [|i] r' vs rows N T E.
  - injection N as <-. replace (length (r::rest) - 1) with (length rest) by (simpl; lia). rewrite Nat.eqb_refl. subst new. cbv beta.
    destruct (Bool.bool_dec _ _) as [T'|]; [|contradiction]. destruct (D vs T') as [n G]. cbn [proj1_sig]. destruct E as (k&E). cbn [skipn] in E.
    destruct (run n _ _) as [rows'|] eqn:R; [|discriminate]. apply (run_stable _ (Nat.max n k)) in R; [|lia]. subst xs. cbv beta in R.
    rewrite E in R by lia. now injection R as <-.
  - assert (L: i < length rest) by (apply nth_error_Some; cbn [nth_error] in N; congruence).
    replace (length (r::rest) - S (S i)) with (length rest - S i) by (simpl; lia). destruct (Nat.eqb_spec (length rest - S i) (length rest)); [lia|].
    exact (O i r' vs rows N T E).
Qed.
(* So the main theorem is about something: with the meaning that the types of
   the program have when they run, all its promises are kept. *)
Corollary approved_program r rest : approve_all (r::rest) = true ->
  exists kinds, agrees (r::rest) kinds /\ forall p xs, In p (promises r) -> fits_promise kinds p xs ->
  exists rows, ends (map body (r::rest)) xs rows /\ keeps_promise kinds p xs rows.
Proof. intros H. destruct (types_exist _ H) as (k&A). exists k. split; [exact A|]. now apply approved_promises. Qed.
