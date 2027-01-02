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
  Forall (fun r => length r = length xs /\ Forall (fun x => known (enter [x]) 0 = true) r /\
                   (forall i v, nth i xs None = Some v -> nth i r None = Some v) /\ true_of r (gives p) = true) rows.

(* Only the places that are mentioned matter. *)
Definition alike ok a b := forall k, ok k = true -> nth k (inputs_of a) nowhere = nth k (inputs_of b) nowhere.
Lemma places_agree ok e : over_places ok e = true -> forall a b, alike ok a b -> eval a e = eval b e.
Proof.
  induction e using exp_all; simpl; intros O a b E; try discriminate; auto.
  - f_equal. induction H; simpl in *; auto. apply andb_true_iff in O as [O1 O2]. f_equal; auto.
  - apply andb_true_iff in O as [O1 O2]. now rewrite (IHe1 O1 a b E),(IHe2 O2 a b E).
  - now rewrite (IHe O a b E).
  - now rewrite (IHe O a b E).
  - apply andb_true_iff in O as [O1 O2]. now rewrite (IHe1 O1 a b E),(IHe2 O2 a b E).
  - now rewrite (IHe O a b E).
  - apply andb_true_iff in O as [O1 O2]. now rewrite (IHe1 O1 a b E),(IHe2 O2 a b E).
Qed.
Lemma query_agree q : forall ok, query_over ok q = true -> forall a b, alike ok a b ->
  (says_type q = true -> kinds a = kinds b) -> holds a q = holds b q.
Proof.
  induction q; intros ok O a' b' E Ek; cbn [query_over holds says_type] in *; try discriminate; try (apply andb_true_iff in O as [P Q]);
    repeat match goal with H: over_places _ ?e = true |- _ => rewrite (places_agree _ _ H a' b' E); clear H end; try reflexivity.
  2:{ rewrite (Ek eq_refl). f_equal. apply map_ext_in. intros e I. rewrite forallb_forall in O. exact (places_agree _ _ (O _ I) a' b' E). }
  induction (items (eval b' e)) as [|v vs IH]; auto. cbn [forallb]. rewrite IH. f_equal. f_equal. apply (IHq _ Q); [|exact Ek].
  intros [|k] K; [reflexivity|]. exact (E k K).
Qed.
Lemma alike_same ok a b : inputs_of a = inputs_of b -> alike ok a b.
Proof. intros E k _. now rewrite E. Qed.
Lemma places_eval ok e : over_places ok e = true -> forall a b, inputs_of a = inputs_of b -> eval a e = eval b e.
Proof. intros O a b E. apply (places_agree _ _ O). now apply alike_same. Qed.
Lemma query_eval q : forall ok, query_over ok q = true -> forall a b, inputs_of a = inputs_of b ->
  (says_type q = true -> kinds a = kinds b) -> holds a q = holds b q.
Proof. intros ok O a b E. apply (query_agree _ _ O). now apply alike_same. Qed.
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
    { intros ok e i E1 E2.
      assert (T: forall es n, forallb (over_places ok) es = true -> over_places ok (nth n es (Const 0)) = true).
      { intros es n F. destruct (nth_in_or_default n es (Const 0)) as [N| ->]; [|reflexivity]. rewrite forallb_forall in F. exact (F _ N). }
      assert (N: forall n, over_places ok (nth_item e n) = true).
      { clear E2. revert E1. induction e; intros E1 n; cbn [nth_item over_places] in *; rewrite ?E1; try reflexivity; auto.
        apply andb_true_iff in E1 as [A B].
        destruct e1; cbn [over_places] in *; rewrite ?A,?B; try reflexivity. destruct (n <? _); auto. }
      assert (P: over_places ok (Part e i) = true) by (cbn [over_places]; apply andb_true_iff; now split).
      destruct i; try exact P. unfold item_of. destruct (0 <=? z)%Z; [apply N|]. destruct e; try exact P. reflexivity. }
    assert (R: forall ok e, over_places ok e = true -> over_places ok (rest_of e) = true).
    { intros ok e E. destruct e; auto.
      - cbn [rest_of over_places] in *. destruct es; auto. cbn [forallb] in E. now apply andb_true_iff in E as [_ E].
      - destruct e1; auto. destruct es; cbn [rest_of over_places forallb] in *; [exact E|].
        apply andb_true_iff in E as [E1 E2]. apply andb_true_iff in E1 as [_ E1]. now rewrite E1,E2. }
    induction e using exp_all; intros ok ok' h F; cbn [over_places subst]; auto; try discriminate;
      try (rewrite !andb_true_iff; intros [A B]; split; eauto; fail); try (intros A; eauto; fail);
      try (intros A; apply andb_true_iff in A as [A B]; apply I; eauto; fail).
    induction H; simpl; auto. rewrite !andb_true_iff. intros [A B]; split; eauto. }
  induction q; intros ok ok' f F; cbn [query_over subst_query]; try discriminate; rewrite ?andb_true_iff; try (intros [A B]; split); try (intros A); eauto.
  2:{ rewrite forallb_forall in *. intros x X. apply in_map_iff in X as (e&<-&X). eauto. }
  eapply IHq; [|exact B]. intros [|k] K; [reflexivity|]. cbn [under]. eapply E; [|exact (F _ K)]. intros i I. exact I.
Qed.
Lemma a_tuple_over ok e : over_places ok e = true -> forallb (fact_over ok) (a_tuple e) = true.
Proof. intros O. unfold a_tuple. destruct letters; cbn [forallb]; unfold fact_over; cbn [fst query_over]; now rewrite O. Qed.
Lemma a_tuple_holds en e : forallb (fact_holds en) (a_tuple e) = is_tuple (eval en e).
Proof.
  unfold a_tuple. rewrite is_tuple_kinds. destruct letters eqn:L; cbn [forallb]; unfold fact_holds; cbn [fst snd holds].
  - now destruct (is_int _),(is_char _).
  - rewrite no_character by exact L. now destruct (is_int _).
Qed.
Lemma listed_formed p : result_only (inputs p) = true -> well_formed p = true -> well_formed (listed_promise p) = true.
Proof.
  unfold well_formed. intros R W. apply andb_true_iff in W as [W G]. apply andb_true_iff; split; [exact W|]. cbn [listed_promise inputs gives]. rewrite forallb_app.
  assert (L: 0 < length (inputs p)) by (destruct (inputs p); [discriminate|simpl; lia]). apply andb_true_iff; split.
  - apply a_tuple_over. cbn [over_places]. apply Nat.ltb_lt. lia.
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
    rewrite forallb_app. apply andb_true_iff; split.
    { rewrite a_tuple_holds. unfold reading. cbn [eval inputs_of]. rewrite Fl,app_nth2,Nat.sub_diag by lia. reflexivity. }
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

(* [Everywhere n f]: one call of f for each item of argument n. *)
Lemma put_nth {X} n (v:X) xs k : n < length xs -> nth k (put n v xs) None = if k =? n then Some v else nth k xs None.
Proof.
  unfold put. revert n k; induction xs as [|x xs IH]; intros [|n] [|k] L; simpl in *; try lia; auto. apply IH. lia.
Qed.
Lemma put_length {X} n (v:X) xs : n < length xs -> length (put n v xs) = length xs.
Proof. intros L. unfold put. rewrite app_length. cbn [length]. rewrite firstn_length,skipn_length. lia. Qed.
Lemma given_put n v w xs : nth n xs None = Some w -> given (put n v xs) = given xs.
Proof.
  unfold put,given. revert n; induction xs as [|x xs IH]; intros [|n] N; simpl in *; try discriminate; [now subst|]. f_equal. now apply IH.
Qed.
Lemma as_item_holds n v (rs is:row val) q ok : query_over ok q = true ->
  (forall k, ok k = true -> nth k (fill is) nowhere = if k =? n then v else nth k (fill rs) nowhere) ->
  holds (Env (v::fill rs) (fun _ _ => []) (fun _ => 0) accepts) (subst_query (as_item n) q) = holds (reading is) q.
Proof.
  intros O H. set (at_ k := if k =? n then v else nth k (fill rs) nowhere).
  set (big := Env (map at_ (seq 0 (S n + length (fill rs)))) (fun _ _ => []) (fun _ => 0) accepts).
  assert (N: forall k, nth k (inputs_of big) nowhere = at_ k).
  { intros k. cbn [big inputs_of]. destruct (Nat.lt_ge_cases k (S n + length (fill rs))) as [L|L].
    - rewrite (nth_indep _ nowhere (at_ 0)) by (now rewrite map_length,seq_length). now rewrite map_nth,seq_nth.
    - rewrite nth_overflow by (now rewrite map_length,seq_length). unfold at_. destruct (Nat.eqb_spec k n); [lia|]. now rewrite nth_overflow by lia. }
  rewrite (subst_holds _ _ _ big).
  - apply (query_agree _ _ O); [|reflexivity]. intros k K. rewrite N. symmetry. exact (H k K).
  - split; [reflexivity|]. split; [now split|]. intros k. rewrite N. unfold at_,as_item. now destruct (k =? n).
Qed.
Definition lowers a b := (a = b \/ 0 <= a <= b)%Z.
Lemma less_than_lower c a b : Forall2 lowers c a -> less_than a b = true -> less_than c b = true.
Proof.
  unfold less_than. intros H. rewrite (Forall2_length H). rewrite !andb_true_iff. intros [L B]; split; [exact L|]. clear L.
  revert b B; induction H as [|c a cs as_ C H IH]; intros [|b bs] B; try discriminate; auto. cbn [below] in *.
  assert (P: (0 <= b /\ c < b)%Z \/ (c = b /\ below cs bs = true)).
  { apply orb_true_iff in B as [B|B]; apply andb_true_iff in B as [B1 B2].
    - apply Z.leb_le in B1. apply Z.ltb_lt in B2. left. unfold lowers in C. destruct C as [->|C]; split; lia.
    - apply Z.eqb_eq in B1. unfold lowers in C. destruct (Z.eq_dec c b) as [E|E]; [right; auto|left]. destruct C as [C|C]; [congruence|]. subst b. split; lia. }
  apply orb_true_iff. destruct P as [[P1 P2]|[-> P2]].
  - left. apply andb_true_iff. split; [now apply Z.leb_le|now apply Z.ltb_lt].
  - right. now rewrite Z.eqb_refl,P2.
Qed.
Lemma item_lighter v vs : In v vs -> (0 <= weight v <= weight (Tup vs) - 1)%Z.
Proof. intros I. pose proof (item_weight v vs I). pose proof (weight_pos v). change (weight (Tup vs)) with (1 + items_weight vs)%Z. lia. Qed.
Lemma fill_put n v xs k : n < length xs -> nth k (fill (put n v xs)) nowhere = if k =? n then v else nth k (fill xs) nowhere.
Proof. intros L. rewrite !fill_nth,put_nth by exact L. now destruct (k =? n). Qed.
Lemma of_item_lower n v vs xs e e' : nth n xs None = Some (Tup vs) -> In v vs -> of_item n e = Some e' ->
  lowers (num (eval (reading (put n v xs)) e)) (num (eval (reading xs) e')).
Proof.
  intros N I. assert (L: n < length xs) by (apply nth_error_Some; intros E; now rewrite (nth_error_nth' _ None) in N || (apply nth_error_None in E; rewrite nth_overflow in N)).
  unfold of_item. destruct (exp_eqb e _) eqn:E.
  - apply exp_eqb_true in E as ->. intros [= <-]. right. cbn [eval inputs_of reading num compute]. rewrite fill_put,Nat.eqb_refl,fill_nth,N by exact L.
    pose proof (item_lighter v vs I). cbn [num]. lia.
  - destruct (over_places _ e) eqn:O; [|discriminate]. intros [= <-]. left. f_equal. apply (places_agree _ _ O).
    intros k K. cbn [reading inputs_of]. rewrite fill_put by exact L. now destruct (k =? n).
Qed.
Lemma present_map {A B} (f:A -> option B) xs ys : present (map f xs) = Some ys -> Forall2 (fun x y => f x = Some y) xs ys.
Proof.
  revert ys; induction xs as [|x xs IH]; intros ys H; simpl in H; [injection H as <-; constructor|].
  destruct (f x) eqn:F; [|discriminate]. destruct (present (map f xs)) eqn:P; [|discriminate]. injection H as <-. constructor; auto.
Qed.
Lemma everywhere_parts n p q : In q (everywhere_promise n p) -> let last := pred (length (inputs p)) in
  exists smaller, Forall2 (fun e e' => of_item n e = Some e') (measure p) smaller /\ (eff p = Succeeds \/ eff p = Decides) /\
    result_only (inputs p) = true /\ n < last /\
    q = Promise (inputs p) (a_tuple (Arg n) ++ map (for_all n) (needs p)) (eff p)
           ((Eq (Arg last) (Arg n),true)::map (for_items n) (filter (without last) (gives p))) smaller.
Proof.
  unfold everywhere_promise. destruct (present _) as [smaller|] eqn:P; [|intros []]. apply present_map in P. intros Q.
  assert (E: eff p = Succeeds \/ eff p = Decides) by (destruct (eff p); auto; destruct Q).
  exists smaller. destruct (eff p) eqn:Ef; try (destruct E; discriminate); destruct (_ && _) eqn:R in Q; try destruct Q as [<-|[]];
    try destruct Q; apply andb_true_iff in R as [R L]; apply Nat.ltb_lt in L; auto.
Qed.
Lemma for_items_formed n len f : n < len -> fact_over (fun k => k <? len) f = true -> fact_over (fun k => k <? len) (for_items n f) = true.
Proof.
  intros L F. unfold fact_over,for_items in *. cbn [fst query_over over_places]. apply andb_true_iff; split; [now apply Nat.ltb_lt|].
  eapply query_over_subst; [|exact F]. intros k K. unfold as_item. destruct (k =? n); [reflexivity|exact K].
Qed.
Lemma everywhere_formed n p q : well_formed p = true -> In q (everywhere_promise n p) -> well_formed q = true.
Proof.
  intros W Q. apply everywhere_parts in Q as (smaller&M&_&R&L&->). unfold well_formed in *. cbn [inputs needs measure gives].
  apply andb_true_iff in W as [W G]. apply andb_true_iff in W as [Ne Me]. rewrite forallb_forall in Ne,Me,G.
  assert (In_: nth n (inputs p) false = true).
  { unfold result_only in R. apply andb_true_iff in R as [_ R]. rewrite forallb_forall in R.
    assert (Z: inputs p <> []) by (intros E; rewrite E in L; simpl in L; lia). rewrite (last_split _ false Z),app_nth1 by (rewrite removelast_length; exact L).
    apply R,nth_In. rewrite removelast_length. exact L. }
  apply andb_true_iff; split; [apply andb_true_iff; split|]; cbn [forallb].
  - rewrite forallb_app. apply andb_true_iff; split; [now apply a_tuple_over|]. apply forallb_forall. intros f F. apply in_map_iff in F as (g&<-&F). specialize (Ne _ F).
    unfold for_all. destruct (without n g); [exact Ne|]. unfold fact_over,for_items in *. cbn [fst query_over over_places]. rewrite In_. cbn [andb].
    eapply query_over_subst; [|exact Ne]. intros k K. unfold as_item. destruct (k =? n); [reflexivity|exact K].
  - apply forallb_forall. intros e' E. induction M as [|e e2 es es' O M IH]; [destruct E|]. destruct E as [<-|E].
    + specialize (Me e (or_introl eq_refl)). unfold of_item in O. destruct (exp_eqb _ _); [injection O as <-; cbn [over_places]; now rewrite In_|].
      destruct (over_places (fun k => negb (k =? n)) e); [|discriminate]. injection O as <-. exact Me.
    + apply IH; auto. intros x X. apply Me. now right.
  - apply andb_true_iff; split.
    + unfold fact_over. cbn [fst query_over over_places]. apply andb_true_iff; split; apply Nat.ltb_lt; lia.
    + apply forallb_forall. intros f F. apply in_map_iff in F as (g&<-&F). apply filter_In in F as [F _]. apply for_items_formed; [lia|]. exact (G _ F).
Qed.
Lemma as_called_formed who p : well_formed p = true -> well_formed (as_called who p) = true.
Proof.
  unfold as_called. destruct (calls_self who); auto. unfold well_formed. cbn [inputs needs measure gives]. rewrite !andb_true_iff. cbn [forallb]. tauto.
Qed.
(* What each call for an item needs, and what follows if all have answers. *)
Lemma everywhere_fits n p q xs : well_formed p = true -> In q (everywhere_promise n p) -> fits_promise q xs ->
  exists vs, nth n xs None = Some (Tup vs) /\ forall v, In v vs -> fits_promise p (put n v xs) /\
    Forall2 lowers (measured (reading (put n v xs)) p (put n v xs)) (measured (reading xs) q xs).
Proof.
  intros W Q [G F]. apply everywhere_parts in Q as (smaller&M&_&R&L&->). cbn [inputs needs measure] in *.
  unfold true_of in F. rewrite forallb_app in F. apply andb_true_iff in F as [F1 F]. rewrite a_tuple_holds in F1. rewrite forallb_forall in F.
  assert (Lx: length xs = length (inputs p)) by (rewrite <-G; unfold given; now rewrite map_length).
  unfold reading in F1. cbn [eval inputs_of] in F1. rewrite fill_nth in F1.
  destruct (nth n xs None) as [[z|vs|]|] eqn:N; try discriminate. exists vs. split; [reflexivity|]. intros v V. split; [split|].
  - rewrite (given_put _ _ _ _ N). exact G.
  - unfold true_of. apply forallb_forall. intros f If. specialize (F _ (in_map _ _ _ If)). unfold for_all in F.
    unfold well_formed in W. apply andb_true_iff in W as [W _]. apply andb_true_iff in W as [W _]. rewrite forallb_forall in W. specialize (W _ If).
    destruct (without n f) eqn:O.
    + rewrite <-F. unfold fact_holds. f_equal. apply (query_agree _ _ O); [|reflexivity]. intros k K. cbn [reading inputs_of].
      rewrite fill_put by lia. now destruct (k =? n).
    + unfold for_items,fact_holds,reading in F. cbn [fst snd holds eval inputs_of answers followed kinds] in F. rewrite fill_nth,N in F. cbn [items] in F.
      apply eqb_prop in F. rewrite forallb_forall in F. specialize (F _ V). unfold fact_holds. rewrite <-F. f_equal. symmetry.
      eapply as_item_holds; [exact W|]. intros k _. apply fill_put. lia.
  - unfold measured. cbn [measure]. clear - M N V. induction M as [|e e' es es' O M IH]; cbn [map]; constructor; auto.
    pose proof (of_item_lower n v vs xs e e' N V O) as X. exact X.
Qed.
Lemma everywhere_keeps n p q xs vs (b:bool) : well_formed p = true -> In q (everywhere_promise n p) -> given xs = inputs q -> nth n xs None = Some (Tup vs) ->
  (if b then forall v, In v vs -> exists r rows, keeps_promise p (put n v xs) (r::rows) else exists v, In v vs /\ keeps_promise p (put n v xs) []) ->
  keeps_promise q xs (if b then [removelast xs ++ [Some (Tup vs)]] else []).
Proof.
  intros W Q G N H. apply everywhere_parts in Q as (smaller&_&E&R&L&->). cbn [inputs] in G. set (lst := pred (length (inputs p))) in *.
  destruct b.
  2:{ destruct H as (v&_&C&_). split; [exact C|constructor]. }
  split; [destruct E as [E|E]; cbn [eff]; rewrite E; reflexivity|]. constructor; [|constructor].
  rewrite <-G in R. destruct (result_only_split _ R) as (ys&->). rewrite removelast_last.
  assert (Ly: length (inputs p) = S (length ys)) by (rewrite <-G; unfold given; rewrite map_length,app_length,map_length; simpl; lia).
  assert (El: lst = length ys) by (unfold lst; rewrite Ly; reflexivity).
  assert (Fl: fill (map Some ys ++ [Some (Tup vs)]) = ys ++ [Tup vs]) by (unfold fill; rewrite map_app; f_equal; apply fill_some).
  assert (Ny: nth n ys nowhere = Tup vs).
  { rewrite app_nth1 in N by (rewrite map_length; lia). rewrite (nth_indep _ None (Some nowhere)) in N by (rewrite map_length; lia).
    rewrite (map_nth Some) in N. congruence. }
  repeat split.
  - rewrite !app_length. reflexivity.
  - apply Forall_app; split; [|repeat constructor]. clear. induction ys; constructor; auto.
  - intros i v I. destruct (Nat.lt_ge_cases i (length (map Some ys))) as [X|X].
    + rewrite app_nth1 in * by exact X. exact I.
    + rewrite app_nth2 in I by exact X. destruct (i - _) as [|[|?]]; discriminate.
  - unfold true_of. cbn [gives forallb]. apply andb_true_iff; split.
    { unfold fact_holds,reading. cbn [fst snd holds eval inputs_of]. rewrite Fl,El,(app_nth2 ys _ nowhere (le_n _)),Nat.sub_diag,app_nth1,Ny by lia.
      cbn [nth]. replace (val_eqb _ _) with true; [reflexivity|]. symmetry. now apply val_eqb_true. }
    apply forallb_forall. intros f If. apply in_map_iff in If as (g&<-&If). apply filter_In in If as [If O].
    unfold fact_holds,for_items,reading. cbn [fst snd holds eval inputs_of answers followed kinds]. rewrite Fl,app_nth1,Ny by lia. cbn [items].
    rewrite eqb_true_iff. apply forallb_forall. intros v V. destruct (H v V) as (r&rows&_&K). apply Forall_inv in K as (Lr&Kr&Er&T).
    unfold true_of in T. rewrite forallb_forall in T. specialize (T _ If). unfold fact_holds in T. rewrite <-T. f_equal. rewrite <-Fl.
    apply (as_item_holds n v _ r _ _ O). intros k Kk. rewrite negb_true_iff in Kk. apply Nat.eqb_neq in Kk. rewrite El in Kk.
    assert (Ln: n < length (map Some ys ++ [None])) by (rewrite app_length,map_length; simpl; lia). rewrite put_length in Lr by exact Ln.
    rewrite Fl. destruct (Nat.lt_ge_cases k (length ys)) as [Y|Y].
    2:{ assert (n <> k) by lia. rewrite (proj2 (Nat.eqb_neq k n)) by lia. rewrite !nth_overflow; auto.
        - rewrite app_length. simpl. lia.
        - unfold fill. rewrite map_length,Lr,app_length,map_length. simpl. lia. }
    rewrite fill_nth. erewrite (Er k (if k =? n then v else nth k ys nowhere)).
    + destruct (k =? n); [reflexivity|]. now rewrite app_nth1.
    + rewrite put_nth by exact Ln. destruct (k =? n); [reflexivity|]. rewrite app_nth1 by (rewrite map_length; lia).
      rewrite (nth_indep _ None (Some nowhere)) by (rewrite map_length; lia). now rewrite (map_nth Some).
Qed.

Lemma absurd_sound en w : sat en w -> absurd w = true -> False.
Proof.
  intros S. unfold absurd,disagree. rewrite orb_true_iff. intros [A|A]; [|eapply contradicts_sound; [exact S| |exact A]; constructor].
  apply existsb_exists in A as ([q b]&F&A).
  assert (Two: forall u, sat en u -> b = false -> existsb (fun g => query_eqb q (fst g) && snd g) u = true -> False).
  { intros u Su -> X. apply existsb_exists in X as ([q' b']&F'&X). apply andb_true_iff in X as [X Y]. cbn [fst snd] in *. apply query_eqb_true in X as <-. subst b'.
    unfold sat in S,Su. rewrite forallb_forall in S,Su. pose proof (S _ F) as S1. pose proof (Su _ F') as S2. unfold fact_holds in S1,S2. cbn [fst snd] in S1,S2.
    destruct (holds en q); discriminate. }
  destruct q; try discriminate; try (destruct b; [discriminate|]; exact (Two _ (with_items_sat en _ _ S) eq_refl A)).
  3: { destruct b.
       { destruct (letters_say w a b0) as [t|] eqn:G; [|discriminate]. apply (letters_say_sound _ _ _ _ _ S) in G.
         unfold sat in S. rewrite forallb_forall in S. specialize (S _ F). unfold fact_holds in S. cbn [fst snd holds] in S. rewrite G in S. now destruct t. }
       apply exp_eqb_true in A as ->. unfold sat in S. rewrite forallb_forall in S. specialize (S _ F).
       unfold fact_holds in S. cbn [fst snd holds] in S. rewrite (proj2 (val_eqb_true _ _) eq_refl) in S. discriminate. }
  3: { pose proof S as S'. unfold sat in S'. rewrite forallb_forall in S'. specialize (S' _ F).
       unfold fact_holds in S'. cbn [fst snd] in S'. destruct b.
       - apply existsb_exists in A as (x&I&A). apply written_items_in with (en:=en) in I.
         destruct (recall w _) as [b|] eqn:R; [|discriminate]. apply (recall_sound _ _ _ _ S) in R.
         rewrite (subst_holds _ _ _ _ (placed_item en x)) in R. cbn [holds] in S'. apply eqb_prop in S'.
         rewrite forallb_forall in S'. specialize (S' _ I). rewrite R in S'. now rewrite S' in A.
       - rewrite (of_every_sound _ _ _ _ _ S A) in S'. discriminate. }
  1: destruct (surely_int w e) as [c|] eqn:C; [|discriminate]; apply (surely_int_sound _ _ _ _ S) in C.
  2: destruct (surely_char w e) as [c|] eqn:C; [|discriminate]; apply (surely_char_sound _ _ _ _ S) in C.
  all: unfold sat in S; rewrite forallb_forall in S; specialize (S _ F); unfold fact_holds in S; cbn [fst snd holds] in S; rewrite C in S;
    destruct b,c; discriminate.
Qed.
(* Exploring: some world of the search is the real one. *)
Lemma fact_eqb_true f g : fact_eqb f g = true -> f = g.
Proof.
  destruct f,g. unfold fact_eqb. cbn [fst snd]. intros H. apply andb_true_iff in H as [H B]. apply query_eqb_true in H as ->. now apply eqb_prop in B as ->.
Qed.
Lemma said_in_true w f : said_in w f = true -> In f w.
Proof. intros H. apply existsb_exists in H as (g&G&E). now apply fact_eqb_true in E as ->. Qed.
Lemma sat_in en w : sat en w <-> forall f, In f w -> fact_holds en f = true.
Proof. unfold sat. apply forallb_forall. Qed.
Lemma sat_left_out en v w : (forall f, In f v -> fact_holds en f = true) -> sat en (leaving_out v w) -> sat en w.
Proof.
  rewrite !sat_in. intros V H f F. destruct (said_in v f) eqn:E; [now apply V,said_in_true|]. apply H,filter_In. now rewrite E.
Qed.
Lemma sat_both en v w : sat en (both v w) -> sat en v /\ sat en w.
Proof.
  unfold both. intros H. assert (V: sat en v) by (rewrite sat_in in *; intros; apply H; apply in_or_app; now left). split; [exact V|].
  apply (sat_left_out en v); [now apply sat_in|]. rewrite sat_in in *. intros; apply H; apply in_or_app; now right.
Qed.
Lemma sat_within en w c : sat en w -> forallb (said_in w) c = true -> sat en c.
Proof. rewrite !sat_in,forallb_forall. intros H C f F. now apply H,said_in_true,C. Qed.
Lemma needed_true test w : test w = true -> test (needed test w) = true.
Proof. intros T. unfold needed. now destruct (test (left_over _ _ _ _ _)) eqn:E. Qed.

(* Coq would compute them where it compares terms. *)
Opaque confirms needed contradicts disagree consequences impossible decide first_to_know.
Lemma explore_sound en library own cur close (wanted:Prop) real :
  (forall who xs p, In p (offers library own who) -> matches en p xs -> allowed en cur who p xs ->
     real who xs = Good (answers en who xs) /\ kept en p xs (answers en who xs)) ->
  (forall w core, close w = Good core -> sat en core -> wanted) ->
  forall fuel splits learnt w core, explore library own cur close fuel splits learnt w = Closed core -> sat en core -> wanted.
Proof.
  intros P C fuel; induction fuel; intros splits learnt w core E Sc; cbn [explore] in E;
    destruct (close (learnt ++ w)) as [c|[q|r]] eqn:F; try discriminate; try (injection E as <-; now eauto).
  destruct splits as [|n]; [discriminate|]. destruct (decide w q) as [b|] eqn:D.
  { match type of E with match ?entered with _ => _ end = _ => destruct entered as [c|] eqn:R; [|discriminate] end.
    assert (IH: sat en c -> wanted) by (intros Sc'; destruct (tells_length (q,b)); eapply IHfuel; eauto).
    destruct (forallb (said_in _) c); injection E as <-; [auto|]. apply sat_both in Sc as [W K]. apply IH.
    assert (Q: holds en q = b).
    { destruct (confirms w q b) eqn:Cf; [exact (confirms_sound _ _ _ _ W (needed_true (fun u => confirms u q b) _ Cf))|].
      match type of W with sat en (needed ?t w) => pose proof (needed_true t w) as N; cbv beta in N end.
      rewrite D,eqb_reflx in N. specialize (N eq_refl). match type of N with match ?d with _ => _ end = _ => destruct d as [b'|] eqn:D'; [|discriminate] end.
      apply eqb_prop in N as <-. exact (decide_sound _ _ _ _ W D'). }
    apply (sat_left_out _ [(q,b)]); [|exact K]. intros f [<-|[]]. unfold fact_holds. cbn [fst snd]. rewrite Q. apply eqb_reflx. }
  (* It doesn't matter what the world is split on. *)
  cbv zeta in E. remember (first_to_know (learnt ++ w) q) as other eqn:O. clear O F D q. rename other into q.
  set (all := learnt ++ w) in *. set (more := consequences all library own cur q) in *.
  assert (Enter: forall new u c, (if absurd_since new u then Closed (needed (if disagree u then disagree else absurd) u) else explore library own cur close fuel n learnt u) = Closed c -> sat en c -> wanted).
  { intros new u c X Y. destruct (absurd_since new u) eqn:A; [|eapply IHfuel; eauto]. injection X as <-. exfalso. apply (absurd_sound _ _ Y).
    unfold absurd_since in A. destruct (disagree u) eqn:Di.
    - unfold absurd at 1. now rewrite (needed_true _ _ Di).
    - apply needed_true. unfold absurd. rewrite Di. destruct new; [discriminate|exact A]. }
  match type of E with match ?entered with _ => _ end = _ => destruct entered as [yes|] eqn:E1; [|discriminate] end.
  destruct (forallb (said_in all) yes) eqn:W1; [injection E as <-; eauto|].
  assert (M: forall g, In g (leaving_out all (filter (said_in yes) more)) -> In g more).
  { intros g G. unfold leaving_out in G. apply filter_In in G as [G _]. now apply filter_In in G as [G _]. }
  set (used := leaving_out all (filter (said_in yes) more)) in *. clearbody used.
  set (follow := fun u => forallb (said_in (consequences u library own cur q)) used) in *.
  set (old := both (leaving_out ((q,true)::used) yes) _) in *.
  assert (Yes: sat en old -> holds en q = true -> wanted).
  { intros Old Q. apply sat_both in Old as [K U]. apply (Enter _ _ _ E1). apply (sat_left_out en ((q,true)::used)); [|exact K].
    intros f [<-|I]; [unfold fact_holds; cbn [fst snd]; now rewrite Q|].
    assert (T: follow all = true).
    { unfold follow. apply forallb_forall. intros g G. apply existsb_exists. exists g. split; [exact (M _ G)|].
      unfold fact_eqb. now rewrite eqb_reflx,andb_true_r,query_eqb_refl. }
    apply needed_true in T. unfold follow in T at 1. rewrite forallb_forall in T. specialize (T _ I). apply said_in_true in T.
    assert (U': sat en (needed follow all)) by (destruct used; [destruct I|exact U]).
    pose proof (consequences_sat _ _ U' _ _ _ _ P _ Q) as Cs. rewrite sat_in in Cs. now apply Cs. }
  destruct (impossible all library own cur q) eqn:Im.
  { injection E as <-. apply sat_both in Sc as [Old N]. apply Yes; [exact Old|].
    eapply impossible_sound; [exact N|exact P|]. exact (needed_true (fun u => impossible u library own cur q) _ Im). }
  match type of E with match ?entered with _ => _ end = _ => destruct entered as [no|] eqn:E2; [|discriminate] end.
  destruct (forallb (said_in all) no) eqn:W2; injection E as <-; [eauto|]. apply sat_both in Sc as [Old N].
  destruct (holds en q) eqn:Q; [auto|]. apply (Enter _ _ _ E2). apply (sat_left_out en [(q,false)]); [|exact N].
  intros f [<-|[]]. unfold fact_holds. cbn [fst snd]. now rewrite Q.
Qed.
Lemma first_bad_sound en library own cur close (wanted:Prop) real :
  (forall who xs p, In p (offers library own who) -> matches en p xs -> allowed en cur who p xs ->
     real who xs = Good (answers en who xs) /\ kept en p xs (answers en who xs)) ->
  (forall w core, close w = Good core -> sat en core -> wanted) ->
  forall w, sat en w -> first_bad library own cur close w = None -> wanted.
Proof.
  intros P C w S E. unfold first_bad in E. destruct (absurd w) eqn:A; [exfalso; eapply absurd_sound; [exact S|exact A]|].
  destruct (explore _ _ _ _ _ _ _ _) as [core|] eqn:X; [|discriminate].
  destruct (forallb (said_in w) core) eqn:I; [|discriminate]. eapply explore_sound; [exact P|exact C|exact X|]. now apply (sat_within en w).
Qed.
Transparent confirms needed contradicts disagree consequences impossible decide first_to_know.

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
  | Listed f | Headed f | Everywhere _ f => open_b f q ys | Self => less_than (level q ys) (level p xs) end.
Lemma open_same who q q' ys : measure q = measure q' -> open_b who q ys = open_b who q' ys.
Proof. intros E. induction who; cbn [open_b]; auto. unfold level, measured. now rewrite E. Qed.
Lemma open_as_called who q ys : open_b who (as_called who q) ys = open_b who q ys.
Proof.
  assert (E: calls_self who = false -> forall a b, open_b who a ys = open_b who b ys).
  { induction who; cbn [calls_self open_b]; auto. discriminate. }
  unfold as_called. destruct (calls_self who); auto.
Qed.
Lemma open_lower who q q' ys ys' : Forall2 lowers (level q' ys') (level q ys) -> open_b who q ys = true -> open_b who q' ys' = true.
Proof. intros H. induction who; cbn [open_b]; auto. now apply less_than_lower. Qed.
Definition proper who ys := existsb (fun q => fits_b q ys && open_b who q ys) (offers library (promises r) who).

(* All calls for the items end, so some budget is enough for all of them. *)
Lemma all_answer_ends who n q ys : (forall v vs, In v vs -> fits_promise q (put n v ys) -> open_b who q (put n v ys) = true ->
    exists rows, (exists k, forall m, k <= m -> bounded m who (put n v ys) = Good rows) /\ keeps_promise q (put n v ys) rows) ->
  forall vs, (forall v, In v vs -> fits_promise q (put n v ys) /\ open_b who q (put n v ys) = true) ->
  exists b, (exists k, forall m, k <= m -> all_answer (bounded m who) n vs ys = Good b) /\
    if b then forall v, In v vs -> exists r0 rows, keeps_promise q (put n v ys) (r0::rows) else exists v, In v vs /\ keeps_promise q (put n v ys) [].
Proof.
  intros H vs; induction vs as [|v vs IH]; intros A.
  - exists true. split; [exists 0; reflexivity|]. intros v [].
  - destruct (A v (or_introl eq_refl)) as [F O]. destruct (H v [v] (or_introl eq_refl) F O) as (rows&(k&K)&P).
    destruct rows as [|r0 rows].
    + exists false. split; [|exists v; split; [now left|exact P]]. exists k. intros m M. cbn [all_answer]. now rewrite K.
    + destruct IH as (b&(k'&K')&B); [intros u U; apply A; now right|]. exists b. split.
      * exists (Nat.max k k'). intros m M. cbn [all_answer]. rewrite K by lia. cbn [bind]. apply K'. lia.
      * destruct b; [intros u [<-|U]; eauto|]. destruct B as (u&U&B). exists u. split; [now right|exact B].
Qed.
Lemma proper_ends who ys : proper who ys = true -> exists rows,
  (exists n, forall m, n <= m -> bounded m who ys = Good rows) /\
  forall q, In q (offers library (promises r) who) -> fits_promise q ys -> open_b who q ys = true -> keeps_promise q ys rows.
Proof.
  assert (one: forall q, In q (offers library (promises r) who) -> fits_promise q ys -> open_b who q ys = true ->
     exists rows, (exists n, forall m, n <= m -> bounded m who ys = Good rows) /\ keeps_promise q ys rows).
  { pose proof formed as Fo. specialize (Fo who). revert ys Fo. induction who as [|i|f IH|f IH|n f IH]; intros ys Fo q Q F O; cbn [offers open_b reach] in *.
    - now apply smaller_ends.
    - now apply earlier.
    - apply in_map_iff in Q as (q'&<-&Q). apply filter_In in Q as [Q R].
      rewrite (open_same f _ q') in O by reflexivity. destruct (IH ys (formed f) q' Q F O) as (rows&(n&N)&K). eexists. split.
      + exists n. intros m M. unfold listed. rewrite N by exact M. reflexivity.
      + apply listed_keeps; auto. apply (proj1 F).
    - apply in_map_iff in Q as (q'&<-&Q). rewrite (open_same f _ q') in O by reflexivity. destruct (IH ys (formed f) q' Q F O) as (rows&(n&N)&K). eexists. split.
      + exists n. intros m M. unfold headed. rewrite N by exact M. reflexivity.
      + now apply headed_keeps.
    - apply in_flat_map in Q as (q0&Q&E). pose proof (as_called_formed f _ (formed f _ Q)) as W.
      assert (IHc: forall v, fits_promise (as_called f q0) (put n v ys) -> open_b f (as_called f q0) (put n v ys) = true ->
        exists rows, (exists k, forall m, k <= m -> bounded m f (put n v ys) = Good rows) /\ keeps_promise (as_called f q0) (put n v ys) rows).
      { intros v A1 A2. destruct (IH (put n v ys) (formed f) q0 Q) as (rows&K&P).
        - unfold as_called in A1. destruct (calls_self f); exact A1.
        - now rewrite open_as_called in A2.
        - exists rows. split; [exact K|]. unfold as_called. destruct (calls_self f); exact P. }
      set (q' := as_called f q0) in *. destruct (everywhere_fits n q' q ys W E F) as (vs&N&A).
      destruct (all_answer_ends f n q' ys (fun v _ _ => IHc v) vs) as (b&(k&K)&B).
      { intros v V. destruct (A v V) as [A1 A2]. split; [exact A1|]. eapply open_lower; [exact A2|exact O]. }
      eexists. split.
      + exists k. intros m M. unfold everywhere. rewrite N,K by exact M. reflexivity.
      + apply (everywhere_keeps n q' q ys vs b W E (proj1 F) N B). }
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
  intros L H. pose proof (reach_more (run n (map body (r::rest))) (run m (map body (r::rest))) (fun i => run n (skipn i (map body rest))) (fun i => run m (skipn i (map body rest)))
    who (fun ys => run_more _ _ _ _ L) (fun i ys => run_more _ _ _ _ L) ys) as X.
  cbv beta in *. rewrite H in X. destruct X as (b&X&<-). exact X.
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
  intros E -> who. induction who as [|j|f IH|f IH|n f IH]; intros ys; cbn [seen_from reach].
  - now rewrite E.
  - f_equal. rewrite skipn_skipn. f_equal. lia.
  - unfold listed. now rewrite IH.
  - unfold headed. now rewrite IH.
  - unfold everywhere. destruct (nth n ys None) as [[z|vs|]|]; auto. f_equal. induction vs as [|v vs IHv]; [reflexivity|]. cbn [all_answer].
    rewrite IH. destruct (reach _ _ f _) as [[|]|]; auto.
Qed.
Lemma accepted_formed t q : well_formed (says_accepted t q) = true -> well_formed q = true.
Proof.
  unfold says_accepted. destruct (is_test q); auto. unfold well_formed. cbn [inputs needs measure gives]. rewrite forallb_app,!andb_true_iff. tauto.
Qed.
Lemma run_earlier_sound w i r' args srows : sat en w -> nth_error rest i = Some r' ->
  run_earlier rest (promises r) (measure p) w i r' args = Good srows ->
  exists rows, ends (skipn i (map body rest)) (map (option_map (eval en)) args) rows /\
    Forall2 (Forall2 (maybe (fun e v => eval en e = v))) srows rows.
Proof.
  intros Sw N E. unfold run_earlier in E. set (ys := map (option_map (eval en)) args).
  assert (R: outs (fun _ => True) (Forall2 (Forall2 (maybe (fun e v => eval en e = v))))
     (invoke (enact_sym w) (fun d t who => call_sym w library (promises r) (measure p) d t (seen_from i who)) Tuple (set_sym w)
        (body r') true args)
     (invoke enact_val (follow (fun who => by_promise (seen_from i who)) c) Tup set_val (body r') true ys)).
  { apply (invoke_related _ eq).
    - intros; now apply enact_related'.
    - intros d d' t who as_ ys' <- H.
      change (outs (fun _ => True) (Forall2 (Forall2 (maybe (fun e v => eval en e = v))))
        (call_sym w library (promises r) (measure p) d t (seen_from i who) as_) (follow by_promise (followed en) d t (seen_from i who) ys')).
      eapply call_related'; eauto.
    - intros es' vs' H. simpl. f_equal. clear - H. induction H; simpl; congruence.
    - intros; now apply set_related'.
    - reflexivity.
    - reflexivity.
    - subst ys. clear. induction args as [|[a|] args IH]; simpl; constructor; simpl; auto. }
  rewrite E in R. destruct R as (rows&I&R). exists rows. split; [|exact R]. clear E R srows.
  rewrite invoke_counted in I.
  destruct (tends_invoke (fun who => by_promise (seen_from i who)) (fun m who => bounded m (seen_from i who))
    (fun who ys rs H => ends_by (seen_from i who) ys rs H) _ _ _ _ I) as (n&N').
  exists (S n). intros m M. destruct m as [|m]; [lia|].
  specialize (N' m ltac:(lia)).
  assert (Sk: skipn i (map body rest) = body r'::skipn (S i) (map body rest)).
  { clear - N. revert i N. induction rest as [|r0 l IH]; intros [|i] N; try discriminate.
    - injection N as ->. reflexivity.
    - exact (IH i N). }
  rewrite Sk. apply (run_body m _ _ true).
  pose proof (invoke_pointwise (fun who => bounded m (seen_from i who))
    (reach (run m (body r'::skipn (S i) (map body rest))) (fun j => run m (skipn j (skipn (S i) (map body rest))))) (body r') true true ys) as X.
  match type of X with ?A -> _ => assert (A0: A) end.
  { intros who zs. rewrite (seen_reach m i r' _ Sk eq_refl who zs).
    destruct (reach _ _ who zs) as [rs|h]; [eexists; split; reflexivity|right; reflexivity]. }
  specialize (X A0). cbv beta in X,N'. rewrite N' in X. destruct X as (b&X&<-). exact X.
Qed.
Lemma try_type_sound w i r' es srows : sat en w -> nth_error rest i = Some r' -> takes r' (map (eval en) es) = true ->
  try_type rest (promises r) (measure p) w i r' es = Good srows ->
  accepts (length rest - S i) (map (eval en) es) = (0 <? length srows).
Proof.
  intros Sw N T E. destruct (run_earlier_sound _ _ _ _ _ Sw N E) as (rows&I&R).
  apply Forall2_length in R. unfold row in *. rewrite R. apply (agreed i r' _ rows N T).
  replace (map Some (map (eval en) es) ++ [None]) with (map (option_map (eval en)) (map Some es ++ [None])); [exact I|].
  rewrite map_app,!map_map. reflexivity.
Qed.
(* A call that is known to have an answer, or none, does what its body does. *)
Lemma unfold_call_sound w i args b t : sat en w -> holds en (Has (Earlier i) args First) = b ->
  unfold_call rest (promises r) (measure p) w i args b = Good t -> t = true.
Proof.
  intros Sw H U. unfold unfold_call in U. destruct (nth_error rest i) as [r'|] eqn:N; [|congruence].
  destruct (chosen _ _ _ _ _ _) as [q|] eqn:C; [|congruence].
  set (ys := map (option_map (eval en)) args) in *.
  assert (A: Forall2 (maybe (fun e v => eval en e = v)) args ys) by (subst ys; clear; induction args as [|[a|] args IH]; simpl; constructor; simpl; auto).
  destruct (chosen_sound _ _ Sw _ _ _ _ _ _ _ A C) as (I1&M&Al). destruct (P _ _ _ I1 M Al) as (Re&_).
  apply ends_by in Re as (n&Re). apply bind_good in U as (srows&E&U).
  destruct (run_earlier_sound _ _ _ _ _ Sw N E) as (rows&(k&K)&R). fold ys in K.
  assert (Eq_: answers en (Earlier i) ys = rows).
  { specialize (Re (Nat.max n k) ltac:(lia)). specialize (K (Nat.max n k) ltac:(lia)). cbn [reach] in Re. congruence. }
  cbn [holds position] in H. fold ys in H. rewrite Eq_ in H.
  destruct R as [|srow row' srows rows Rr R]; cbn [nth_error] in H; subst b; [congruence|].
  unfold same_answer in U.
  assert (F: forallb (fun _ => true) (filter (fun k => match nth k args None,built q k with None,None => true | _,_ => false end) (seq 0 (length args))) = t).
  { eapply every_good; [|exact U]. intros j u _ J. apply (holds_here_sound _ _ Sw) in J. rewrite <-J. unfold fact_holds. cbn [fst snd holds eval position].
    fold ys. rewrite Eq_. cbn [nth_error place]. change (Const 0) with (Const 0). change nowhere with (eval en (Const 0)) at 1.
    pose proof (filled_fill _ _ _ Rr) as Ff.
    assert (G: eval en (nth j (filled srow) (Const 0)) = nth j (fill row') nowhere) by (rewrite <-Ff; symmetry; exact (map_nth (eval en) (filled srow) (Const 0) j)).
    rewrite G,fill_nth. symmetry. apply eqb_true_iff. now apply val_eqb_true. }
  rewrite <-F. now apply forallb_forall.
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
Lemma unfold_sound w facts choice other found : sat en w -> forallb (fact_holds en) facts = true ->
  unfold_types rest (promises r) (measure p) w facts choice other = Good found -> other = Good found.
Proof.
  intros Sw; revert choice; induction facts as [|[q b] facts IH]; intros choice F U; [destruct choice; [discriminate|exact U]|].
  cbn [forallb] in F. apply andb_true_iff in F as [F1 F].
  specialize (fun choice => IH choice F). cbn [unfold_types] in U. cbv zeta in U.
  assert (Ask: forall q, (if is_choice q then unfold_types rest (promises r) (measure p) w facts (match choice with None => Some q | _ => choice end) other
    else Halt (Ask q)) = Good found -> other = Good found) by (intros q0; destruct (is_choice q0); [apply IH|discriminate]).
  destruct q; try (exact (IH _ U)).
  { destruct who; try (exact (IH _ U)). destruct j; try (exact (IH _ U)). destruct (unfold_call _ _ _ _ _ _ _) as [[|]|[]] eqn:E; try (exact (IH _ U)); try (exact (Ask _ U)).
    unfold fact_holds in F1. cbn [fst snd] in F1. apply eqb_prop in F1. now pose proof (unfold_call_sound _ _ _ _ _ Sw F1 E). }
  destruct (nth_error rest _) as [r'|] eqn:N; [|exact (IH _ U)].
  destruct ((_ <? _) && _) eqn:G; [|exact (IH _ U)]. apply andb_true_iff in G as [L G]. apply Nat.ltb_lt in L.
  apply (surely_takes_sound _ _ _ Sw) in G.
  2:{ intros q Q. apply (accepted_formed (length rest - S (length rest - S kind))). apply (formed (Earlier (length rest - S kind))). cbn [offers]. rewrite nth_library,N.
      unfold offered. destruct (is_type r') eqn:Ty; [|unfold surely_takes in G; now rewrite Ty in G]. apply in_or_app; right. now apply in_map. }
  destruct (try_type _ _ _ _ _ _ _) as [rows|[]] eqn:E; try (exact (IH _ U)); try (exact (Ask _ U)).
  destruct (Bool.eqb _ b) eqn:B; [exact (IH _ U)|]. exfalso. pose proof (try_type_sound _ _ _ _ _ Sw N G E) as A.
  replace (length rest - S (length rest - S kind)) with kind in A by lia.
  unfold fact_holds in F1. cbn [fst snd holds] in F1. change (kinds en) with accepts in F1. rewrite A in F1. congruence.
Qed.
Lemma absurd_items_sound w : sat en w -> absurd_items w = true -> False.
Proof.
  intros S A. refine (absurd_sound en _ (with_items_sat en _ _ _) A). now apply across_sat,across_sat.
Qed.
Lemma refutes_sound w fact : sat en w -> refutes rest (promises r) (measure p) w fact = true -> False.
Proof.
  intros S R. unfold refutes in R. apply andb_true_iff in R as [I U]. destruct (unfold_types _ _ _ _ _ _ _) as [found|] eqn:E; [|discriminate].
  apply unfold_sound in E; [discriminate|exact S|]. cbn [forallb]. rewrite andb_true_r.
  assert (I': In fact w \/ In fact (with_items (items_of w []) (across w)) \/ In fact (simplified w) \/
    In fact (with_items (items_of (simplified w) []) (across (simplified w)))).
  { repeat (apply orb_true_iff in I as [I|I]); apply said_in_true in I; auto. }
  revert I'. pose proof (simplified_sat en _ S) as S'. pose proof (with_items_sat en (items_of w []) _ (across_sat en _ S)) as A.
  pose proof (with_items_sat en (items_of (simplified w) []) _ (across_sat en _ S')) as A'. rewrite sat_in in *. intuition.
Qed.
Lemma with_types_sound n calls f w core : with_types rest (promises r) (measure p) n calls f w = Good core -> sat en core -> f core = Good tt.
Proof.
  intros H S. unfold with_types,next_world in H.
  assert (C: forall test, (if test (needed test w) then Good (needed test w) else stop TooDeep) = Good core -> test core = true).
  { intros test X. destruct (test (needed test w)) eqn:T; [|discriminate]. now injection X as <-. }
  destruct (f w) as [[]|[]]; try discriminate.
  - apply (C (fun u => is_good (f u))) in H. now destruct (f core) as [[]|].
  - exfalso. destruct (look_closer _ _ _ _ _ _ _) as [[| |fact]|]; [| | |discriminate].
    + exact (absurd_items_sound _ S (C _ H)).
    + exact (absurd_sound en _ (simplified_sat en _ S) (C _ H)).
    + exact (refutes_sound _ _ S (C (fun u => refutes rest (promises r) (measure p) u fact) H)).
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
    assert (T: exists w, sat (en c) w /\ judge library (promises r) (body r) p w = Good tt).
    { eapply (first_bad_sound (en c)); [exact (P c)| |exact Sat|exact checked]. intros w core W' Sc. exists core. split; [exact Sc|].
      exact (with_types_sound c (P c) _ _ _ _ _ W' Sc). }
    destruct T as (w&Sw&Jw).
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

Lemma approve_step r rest : approve_all rest = true -> approve_next r rest = true -> approve_all (r::rest) = true.
Proof. intros A N. cbn [approve_all]. apply andb_true_iff. now split. Qed.
Lemma approve_skip i code : approve_all code = true -> approve_all (skipn i code) = true.
Proof. revert i; induction code as [|r code IH]; intros [|i] H; auto. simpl in H. apply andb_true_iff in H as [H _]. now apply IH. Qed.
Lemma is_formed t p b : is_test p = true -> fact_over (fun k => nth k (inputs p) false) (Is t (map Arg (seq 0 (pred (length (inputs p))))),b) = true.
Proof.
  intros T. unfold is_test in T. apply andb_true_iff in T as [T _]. apply andb_true_iff in T as [R _].
  unfold fact_over. cbn [fst query_over]. apply forallb_forall. intros x X. apply in_map_iff in X as (k&<-&K). apply in_seq in K. cbn [over_places].
    unfold result_only in R. apply andb_true_iff in R as [_ R]. rewrite forallb_forall in R.
    assert (Ne: inputs p <> []) by (intros E; rewrite E in K; simpl in K; lia).
    assert (N: nth k (inputs p) false = nth k (removelast (inputs p)) false).
    { rewrite (last_split _ false Ne) at 1. apply app_nth1. rewrite removelast_length. lia. }
    rewrite N. apply R,nth_In. rewrite removelast_length. lia.
Qed.
Lemma type_formed t p : well_formed p = true -> forall q, In q (asking_promises t p) -> well_formed q = true.
Proof.
  unfold asking_promises. intros W q Q. destruct (is_test p) eqn:T; [|destruct Q]. pose proof (fun b => is_formed t p b T) as N.
  unfold well_formed in W. apply andb_true_iff in W as [W G]. apply andb_true_iff in W as [K0 M].
  destruct Q as [<-|[<-|[]]]; unfold well_formed; cbn [inputs needs gives measure]; rewrite forallb_app; cbn [forallb]; rewrite N,K0,M; [exact G|reflexivity].
Qed.
Lemma says_accepted_formed t p : well_formed p = true -> well_formed (says_accepted t p) = true.
Proof.
  intros W. unfold says_accepted. destruct (is_test p) eqn:T; [|exact W]. unfold well_formed in *. cbn [inputs needs measure gives].
  apply andb_true_iff in W as [-> G]. rewrite forallb_app,G. cbn [forallb andb]. rewrite andb_true_r. unfold fact_over. cbn [fst query_over].
  apply forallb_forall. intros e E. apply in_map_iff in E as (k&<-&K). apply in_seq in K. cbn [over_places]. apply Nat.ltb_lt. lia.
Qed.
Lemma always_offered t ps q : In q (flat_map (type_promises t) ps ++ map (says_accepted t) ps) ->
  In q (flat_map (asking_promises t) ps ++ map (says_accepted t) ps).
Proof.
  intros Q. apply in_app_or in Q as [Q|Q]; apply in_or_app; [|now right]. apply in_flat_map in Q as (p&P&Q). unfold type_promises in Q.
  destruct (may_reject p); [left; apply in_flat_map; eauto|]. destruct Q as [<-|[]]. right. now apply in_map.
Qed.
Lemma offered_formed t r : (forall q, In q (promises r) -> well_formed q = true) -> forall q, In q (offered t r) -> well_formed q = true.
Proof.
  intros H q Q. unfold offered in Q. destruct (is_type r); [|auto]. apply always_offered in Q. apply in_app_or in Q as [Q|Q].
  - apply in_flat_map in Q as (p&P&Q). eapply type_formed; eauto.
  - apply in_map_iff in Q as (p&<-&P). apply says_accepted_formed. auto.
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
  intros H. induction who as [|i|f IH|f IH|n f IH]; intros q Q; cbn [offers] in Q; [eapply approve_own; eauto| | | |].
  2:{ apply in_map_iff in Q as (q'&<-&Q). apply filter_In in Q as [Q R]. apply listed_formed; auto. }
  2:{ apply in_map_iff in Q as (q'&<-&Q). apply headed_formed; auto. }
  2:{ apply in_flat_map in Q as (q'&Q&E). eapply everywhere_formed; [|exact E]. apply as_called_formed. auto. }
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
Lemma accepted_what_runs r rest p ys rows : agrees (r::rest) accepts -> is_type r = true -> In p (promises r) -> well_formed p = true ->
  is_test p = true -> given (map Some ys ++ [None]) = inputs p -> true_of (map Some ys ++ [None]) (needs p) = true ->
  ends (map body (r::rest)) (map Some ys ++ [None]) rows ->
  forall inp b, firstn (length ys) inp = ys -> holds (Env inp (fun _ _ => []) (fun _ => 0) accepts) (Is (length rest) (map Arg (seq 0 (pred (length (inputs p)))))) = b ->
  b = (0 <? length rows).
Proof.
  intros A Ty P W T G Np E inp b Fi <-.
  assert (L: length (inputs p) = S (length ys)) by (rewrite <-G; unfold given; rewrite map_length,app_length,map_length; simpl; lia).
  cbn [holds kinds]. rewrite L. cbn [pred].
  replace (map _ _) with ys.
  - replace (length rest) with (length (r::rest) - S 0) by (simpl; lia). apply (A 0 r); [reflexivity| |exact E].
    unfold takes. rewrite Ty. cbn [andb]. apply existsb_exists. exists p. split; [exact P|]. unfold fits_test.
    rewrite T,L,Nat.eqb_refl. cbn [andb]. now rewrite <-(test_needs _ _ W T).
  - rewrite map_map. cbn [eval inputs_of]. apply (nth_ext _ _ nowhere nowhere); [now rewrite map_length,seq_length|]. intros k K.
    rewrite (nth_indep (map _ _) nowhere (nth 0 inp nowhere)) by (now rewrite map_length,seq_length).
    rewrite (map_nth (fun k => nth k inp nowhere)),seq_nth by exact K. cbn [plus]. rewrite <-Fi at 1. rewrite <-(firstn_skipn (length ys) inp) at 2.
    rewrite app_nth1; [reflexivity|]. rewrite Fi. exact K.
Qed.
Lemma offered_kept r rest : agrees (r::rest) accepts -> (forall p, In p (promises r) -> well_formed p = true) ->
  (forall p xs, In p (promises r) -> fits_promise p xs -> exists rows, ends (map body (r::rest)) xs rows /\ keeps_promise p xs rows) ->
  forall q xs, In q (offered (length rest) r) -> fits_promise q xs -> exists rows, ends (map body (r::rest)) xs rows /\ keeps_promise q xs rows.
Proof.
  intros A W H q xs Q F. unfold offered in Q. destruct (is_type r) eqn:Ty; [|auto]. apply always_offered in Q. apply in_app_or in Q as [Q|Q].
  - apply in_flat_map in Q as (p&P&Q). unfold asking_promises in Q. destruct (is_test p) eqn:T; [|destruct Q].
    pose proof T as T'. unfold is_test in T'. apply andb_true_iff in T' as [T' Ef]. apply andb_true_iff in T' as [R _].
    assert (G: given xs = inputs p) by (destruct F as [F _]; destruct Q as [<-|[<-|[]]]; exact F).
    rewrite <-G in R. destruct (result_only_split _ R) as (ys&->).
    assert (Np: true_of (map Some ys ++ [None]) (needs p) = true).
    { destruct F as [_ F]. unfold true_of in *. destruct Q as [<-|[<-|[]]]; cbn [needs] in F; rewrite forallb_app in F; now apply andb_true_iff in F as [F _]. }
    destruct (H p _ P (conj G Np)) as (rows&E&C&K). exists rows. split; [exact E|].
    assert (B: forall b, true_of (map Some ys ++ [None]) (needs p ++ [(Is (length rest) (map Arg (seq 0 (pred (length (inputs p))))),b)]) = true -> (0 <? length rows) = b).
    { intros b B. unfold true_of in B. rewrite forallb_app in B. apply andb_true_iff in B as [_ B]. cbn [forallb] in B. rewrite andb_true_r in B.
      unfold fact_holds in B. cbn [fst snd] in B. apply eqb_prop in B. symmetry. unfold reading in B.
      eapply (accepted_what_runs r rest p ys rows A Ty P (W _ P) T G Np E); [|exact B]. rewrite fill_args,firstn_app,Nat.sub_diag,firstn_all. apply app_nil_r. }
    destruct F as [_ F]. destruct Q as [<-|[<-|[]]]; cbn [needs] in F; apply B in F; unfold keeps_promise; cbn [eff gives].
    + split; [|exact K]. destruct (eff p); try discriminate; destruct rows as [|? [|? ?]]; simpl in *; auto; discriminate.
    + destruct rows; [split; [reflexivity|constructor]|discriminate].
  - apply in_map_iff in Q as (p&<-&P). unfold says_accepted in *. destruct (is_test p) eqn:T; [|auto]. destruct F as [G Np]. cbn [inputs needs] in G,Np.
    destruct (H p _ P (conj G Np)) as (rows&E&C&K). exists rows. split; [exact E|]. split; [exact C|]. cbn [gives].
    pose proof T as T'. unfold is_test in T'. apply andb_true_iff in T' as [T' _]. apply andb_true_iff in T' as [R _].
    rewrite <-G in R. destruct (result_only_split _ R) as (ys&->).
    apply Forall_forall. intros x X. rewrite Forall_forall in K. destruct (K _ X) as (Lx&Kx&Ex&Tx). repeat split; auto.
    unfold true_of in *. rewrite forallb_app,Tx. cbn [forallb andb]. rewrite andb_true_r. unfold fact_holds. cbn [fst snd].
    apply eqb_true_iff. rewrite (accepted_what_runs r rest p ys rows A Ty P (W _ P) T G Np E (fill x) _); [| |reflexivity].
    + destruct rows; [destruct X|reflexivity].
    + apply (nth_ext _ _ nowhere nowhere).
      * rewrite firstn_length. unfold fill. rewrite map_length,Lx,app_length,map_length. simpl. lia.
      * intros k K'. rewrite firstn_length in K'.
        assert (Kl: k < length ys) by lia. assert (Fx: length (firstn (length ys) (fill x)) = length ys).
        { rewrite firstn_length. unfold fill. rewrite map_length,Lx,app_length,map_length. simpl. lia. }
        transitivity (nth k (fill x) nowhere).
        { pose proof (app_nth1 (firstn (length ys) (fill x)) (skipn (length ys) (fill x)) nowhere) as Y. rewrite <-Y,firstn_skipn by lia. reflexivity. }
        rewrite fill_nth. erewrite (Ex k (nth k ys nowhere)); [reflexivity|]. rewrite app_nth1 by (rewrite map_length; exact Kl).
        rewrite (nth_indep _ None (Some nowhere)) by (rewrite map_length; exact Kl). now rewrite (map_nth Some).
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
