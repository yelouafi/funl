# Review of the checked core at 69a79c4

An independent check of [Core.v](Core.v) and [README.md](README.md). The
brief for the experiment allows departing from Verse on this branch, so
choices such as `Wrong` are read here as design decisions. They are judged
on whether the result is solid on its own terms.

Every Coq claim below was compiled against `Core.v`. The proofs that are
not in `Core.v` are in the appendix.

## Verified

- `Core.v` compiles under Coq 8.16.1 and 8.18.0. `coqchk -silent Core`
  passes. Both `Print Assumptions` report `Closed under the global context`.
  There is no `Admitted` and no axiom.
- The commit adds `Core.v`, `README.md` and one section of
  `docs/departures.md`. No demo source changed.
- The four rows of the README's first table, the `Or Input Self` paragraph,
  the `unused` example and "a caller can also establish the precondition by
  filtering first" (`Then FilterNum (AssertOne FilterNum)` is accepted at
  `Any` to `(Number, optional)`) all hold.
- No counterexample to `sound` or `more_fuel` was found.

## Findings

### 1. Counts are conditional on termination, and nothing checks termination

The lower bound binds only on `complete` traces, and `Self` is given the
declared spec. A declaration can therefore justify itself. All of these are
accepted:

```coq
accepts Number (Number, B 7 (Some 3)) Self = true           (* empty interval *)
accepts Number (Number, B 2 (Some 1)) (Then (AssertOne Self) Self) = true
accepts Number (Number, B 9 None) (Or Self Self) = true
accepts Number (Number, B 1 None) (Or Self (Lit (Num 3))) = true   (* 3 is never produced *)
accepts Number (Tuple, zero) Self = true
accepts Number (Number, single) (Cases (Number,single) Self (Then Self Inc)) = true
```

An accepted empty interval is a proof that the body never completes:

```coq
Lemma empty_never_completes dom rng l h body :
  h < l -> accepts dom (rng, B l (Some h)) body = true ->
  forall n x, has dom x -> ~ complete (run n body x).
```

The README says this only for `Self` at [1,1]. It holds for every lower
bound. "Exactly one" means "exactly one if the search finishes".

Smallest fix to try: allow `Self` only inside the predecessor arm of
`Cases`. Recursion is then structural, every accepted body completes at
enough depth, and lower bounds become unconditional. Productive infinite
searches such as `Or Input Self` fall outside that fragment and would keep
the present partial contract under a separate, named judgment.

### 2. A statically accepted `AssertOne` only delays answers

```coq
Definition inner := Or Input (Then Self (Fail Number)).
accepts Number (Number, single) (AssertOne inner) = true
run n (AssertOne inner) x = Cut          (* for every n *)
run (S n) inner x = Give x Cut           (* for every n *)
```

`check` waits for exhaustion, and `inner` never exhausts. The general
statement is proved (appendix), with `erase` removing every `AssertOne`:

```coq
Theorem erasure : accepts domain declared body = true ->
  forall n x, has domain x -> extendsTrace (run n body x) (run n (erase body) x).
Theorem erase_accepts : accepts domain declared body = true ->
  accepts domain declared (erase body) = true.
```

So an accepted assertion can be compiled away, and doing so can only fill a
`Cut`. This is worth stating as a result of the experiment. With the
structural recursion of finding 1 it should become an equality at
sufficient depth.

Erasure fails for rejected bodies, as it should:
`run 1 (AssertOne FilterNum) (Tup []) = Wrong`, erased it is `Done`.

### 3. `check` is asymmetric about exhaustion

- `check (Give 1 (Give 2 Cut)) = Wrong` without exhaustion.
- `check (Give 1 Cut) = Cut`.
- `run n (AssertOne (Or Input Self)) x = Cut` for every n, although the
  operand has infinitely many answers. A violation that exists only in the
  limit never faults.

The README's "the check needs exactly one answer and exhaustion" describes
passing only. "Inside [1,1]" also admits empty intervals:
`subcount (B 2 (Some 1)) single = true`.

### 4. `Wrong` is not always observable

- `first (Give v Wrong) = ret v`, so `One` hides a later fault:
  `run 1 (One (Or Input Inc)) (Tup []) = ret (Tup [])`, and
  `Give (Tup []) Wrong` without `One`.
- `run n (Or Self (Then (Lit (Tup [])) Inc)) x = Cut` for every n. A fault
  to the right of a left recursion never appears. The checker rejects this
  body, so `sound` is unaffected.
- `collect (Give (Tup [1]) Cut) = Wrong`, and `collect (Give 1 Cut) = Cut`.
  A shape fault fires through a `Cut`, a count does not.
- Safety is for inputs in the domain only:
  `accepts Number (Number,single) Inc = true`, `run 1 Inc (Tup []) = Wrong`.

The accurate reading of safety is "no fault is ever demanded on a domain
input". The README's "`Wrong` means a demanded operation violated its
precondition" should say what demand excludes.

### 5. Theorems stated more narrowly than the prose

- `more_fuel` relates depth n to n+1. "Increasing depth can only fill in a
  `Cut`" needs transitivity of `extendsTrace`, which is not in `Core.v`.
  Proved: `more_fuel_le : n <= m -> extendsTrace (run n body x) (run m body x)`.
- `map_exact` is stated at `run 1` and `count_exact` at `run (S n)`.
  "Terminates at sufficient depth" needs `more_fuel_le` and finality of
  complete traces. Proved:
  `count_all : S n <= m -> run m countUp (Num n) = ret (Num n)`.
- `Cases q z p` also requires a `Number` input, and `q` is not otherwise
  constrained: `Cases (Number, B 3 (Some 1)) Self Self` is accepted at that
  spec.
- "A decidable checker": `infer` is a total function. No completeness or
  principal spec is claimed, and neither holds.

### 6. Rejections that may surprise

- `times zero many = [0,∞]`, so `AssertOne (Or Input (Then (Fail Tuple) Each))`
  is rejected although it runs to `ret x`.
- `Then (Or Input (Fail Tuple)) Inc` is rejected and the same term with
  `Fail Number` is accepted. There is no bottom shape, so the annotation on
  `Fail` widens `join`.
- `One (Fail Number)` is not accepted at `zero`: `take1 zero = [0,1]`.
- `Then (Lit (Tup [5])) (AssertOne Each)` is rejected though it runs to
  `ret (Num 5)`. Tuple lengths are not tracked.
- `Each` on `Any` is rejected and there is no tuple filter to recover it.
- `All (Or Input Self)` has no accepting signature. `Self` is the whole
  body, so its range would have to be both `Number` and `Tuple`.

### 7. The claim about the Machine

"The Machine's check ahead of a fork can instead see a caller's failure
before a callee has yielded anything" agrees with `docs/departures.md` and
`failureAhead` in `src/machine.ts`. Two precisions: that check only runs
later work that cannot fork, call, search or use a reference, and it is
itself a funl departure from the rewriter. `Then Self (Fail Number)` being
`Cut` at every depth here matches the rewriter, not funl. This was read
from the docs and the code comment; the Machine was not run.

## The direction

- **What the proof is.** Traces are lazy lists with bottom (`Cut`),
  `extendsTrace` is the information order, `run` is the approximation chain
  and `sound` is fixpoint induction for a predicate that holds at bottom.
  That is partial correctness, which is why finding 1 arises.
- **Prior art.** The intervals are Mercury's determinism categories (det,
  semidet, multi, nondet, failure, with the empty interval as erroneous) and
  `One` is committed choice. Mercury also keeps termination as a separate
  analysis. funl's count ranges already use the same add and multiply rules;
  the new part is the proof.
- **Expressiveness.** One ground input and no variables, so `x + y` and any
  relation between two values cannot be written. Tuples are flat lists of
  naturals with enumerate, collect and literal only, so `append` is not
  expressible in any mode. One self-recursive definition, so no helper and
  no recursion under `All`. Nothing accepted here uses unification or
  backwards execution.
- **Where the proof stops transferring.** At the README's step 1. Once an
  answer carries bindings, "sequence multiplies counts" needs a proof that
  alternatives do not share bindings. Step 3 needs an observational
  equivalence; findings 3 and 4 show reordering changes observations
  wherever `Cut` or `Wrong` is involved, so it will hold only for the total,
  fault-free fragment, which again needs finding 1 fixed. Step 4
  reintroduces the suspension the model set aside.
- **Suggested order.** Fix termination (finding 1), add the erasure theorem
  (finding 2), then start modes.
- **Bridge to the demo.** Port `run` and `accepts` to TypeScript, generate
  small expressions, print them as funl and compare with the Machine using
  the oracles in `src/testing/`. Expected: the Coq trace is a prefix of the
  Machine's answers, and `Wrong` corresponds to a stuck check except where
  the rest of the branch fails. Findings 2 and 4 and the check ahead of a
  fork are where they should differ.

## Not checked

- The funl Machine and its tests were not run.
- Nothing was compared with the Verse papers directly, only with funl's
  account of the rewriter in `docs/`.
- No completeness statement for `infer` was attempted.

## Appendix: proofs

`Require Import Core.` after `coqc -Q . "" Core.v`. Both `Print Assumptions`
report `Closed under the global context` under 8.18.0.

```coq
Require Import Core.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
#[local] Hint Constructors extendsTrace : core.

Fixpoint erase e :=
  match e with
  | Or a b => Or (erase a) (erase b)
  | Then a b => Then (erase a) (erase b)
  | One a => One (erase a)
  | All a => All (erase a)
  | AssertOne a => erase a
  | Cases q z p => Cases q (erase z) (erase p)
  | other => other
  end.

Lemma ext_refl s : extendsTrace s s. Proof. induction s; auto. Qed.

Lemma first_mono s t : extendsTrace s t -> extendsTrace (first s) (first t).
Proof. intro H; destruct H; simpl; auto. unfold ret; auto. Qed.

Lemma bind_mono_safe t s s' k h :
  safe t s -> extendsTrace s s' -> (forall v, has t v -> extendsTrace (k v) (h v)) ->
  extendsTrace (bind s k) (bind s' h).
Proof.
  intros S H K. induction H; simpl in *; auto.
  destruct S. apply append_mono; auto.
Qed.

Lemma check_below t s s' : good t single s -> extendsTrace s s' -> extendsTrace (check s) s'.
Proof.
  intros [S [L U]] H. destruct H; simpl in *.
  - auto.
  - exfalso. specialize (L I). lia.
  - contradiction.
  - destruct S as [V S]. destruct H; simpl in *.
    + auto.
    + unfold ret; auto.
    + contradiction.
    + lia.
Qed.

Section E.
Variable domain : shape.
Variable declared : spec.
Variables f g : value -> trace.
Hypothesis fgood : forall x, has domain x -> good (fst declared) (snd declared) (f x).
Hypothesis fg : forall x, has domain x -> extendsTrace (f x) (g x).

Lemma erase_sem : forall e t0 u c x, infer domain declared e t0 = Some (u,c) -> has t0 x ->
  extendsTrace (eval f e x) (eval g (erase e) x).
Proof.
  induction e; intros t0 u c x I H; simpl in *; try apply ext_refl.
  - destruct (infer domain declared e1 t0) as [[v a]|] eqn:A; try discriminate.
    destruct (infer domain declared e2 t0) as [[w b]|] eqn:D; try discriminate.
    apply append_mono; eauto.
  - destruct (infer domain declared e1 t0) as [[v a]|] eqn:A; try discriminate.
    destruct (infer domain declared e2 v) as [[w b]|] eqn:D; try discriminate.
    apply (bind_mono_safe v); eauto.
    exact (proj1 (infer_sound domain declared f fgood _ _ _ _ _ A H)).
  - destruct (infer domain declared e t0) as [[v a]|] eqn:A; try discriminate.
    apply first_mono; eauto.
  - destruct (infer domain declared e t0) as [[v a]|] eqn:A; try discriminate.
    apply collect_mono; eauto.
  - destruct (infer domain declared e t0) as [[v a]|] eqn:A; try discriminate.
    destruct (subcount a single) eqn:S; try discriminate.
    apply (check_below v); eauto.
    apply (widen v v a single); [unfold fits; simpl; rewrite S; destruct v; reflexivity|].
    eapply infer_sound; eauto.
  - destruct (infer domain declared e1 Number) as [[v a]|] eqn:A; try discriminate.
    destruct (infer domain declared e2 Number) as [[w b]|] eqn:D; try discriminate.
    destruct (subtype t0 Number) eqn:T; simpl in I; try discriminate.
    pose proof (sub_has _ _ _ T H) as N.
    destruct x as [[|n]|]; try contradiction; eauto.
  - destruct (subtype t0 domain) eqn:T; try discriminate.
    apply fg. eapply sub_has; eauto.
Qed.
End E.

Theorem erasure domain declared body : accepts domain declared body = true ->
  forall n x, has domain x -> extendsTrace (run n body x) (run n (erase body) x).
Proof.
  intros A. induction n; intros x H; simpl; auto.
  unfold accepts in A.
  destruct (infer domain declared body domain) as [[u c]|] eqn:E; try discriminate.
  eapply erase_sem; eauto.
  intros y Y. apply (sound domain declared body); auto.
  unfold accepts. rewrite E. exact A.
Qed.
Print Assumptions erasure.

(* The extension is strict, and erasure fails for rejected bodies. *)
Example strict x : run 3 (erase (AssertOne (Or Input (Then Self (Fail Number))))) x = Give x Cut.
Proof. reflexivity. Qed.
Example rejected_not_erasable :
  run 1 (AssertOne FilterNum) (Tup []) = Wrong /\ run 1 (erase (AssertOne FilterNum)) (Tup []) = Done.
Proof. split; reflexivity. Qed.

(* Is the erased body still accepted at the same signature? subcount is monotone under the rules. *)
Lemma subcount_refl a : subcount a a = true.
Proof. unfold subcount. rewrite Nat.leb_refl. destruct (hi a); auto. apply Nat.leb_refl. Qed.
Lemma subcount_trans a b c : subcount a b = true -> subcount b c = true -> subcount a c = true.
Proof.
  unfold subcount. rewrite !andb_true_iff, !Nat.leb_le. intros [L U] [L' U']. split; [lia|].
  destruct (hi a), (hi b), (hi c); try discriminate; auto.
  apply Nat.leb_le in U, U'. apply Nat.leb_le. lia.
Qed.
Lemma plus_sub a a' b b' : subcount a' a = true -> subcount b' b = true -> subcount (plus a' b') (plus a b) = true.
Proof.
  unfold subcount, plus; simpl. rewrite !andb_true_iff, !Nat.leb_le. intros [L U] [L' U']. split; [lia|].
  destruct (hi a), (hi a'), (hi b), (hi b'); simpl; try discriminate; auto.
  apply Nat.leb_le in U, U'. apply Nat.leb_le. lia.
Qed.
Lemma times_sub a a' b b' : subcount a' a = true -> subcount b' b = true -> subcount (times a' b') (times a b) = true.
Proof.
  unfold subcount, times; simpl. rewrite !andb_true_iff, !Nat.leb_le. intros [L U] [L' U']. split; [apply Nat.mul_le_mono; assumption|].
  destruct (hi a), (hi a'), (hi b), (hi b'); simpl; try discriminate; auto.
  apply Nat.leb_le in U, U'. apply Nat.leb_le. apply Nat.mul_le_mono; assumption.
Qed.
Lemma take1_sub a a' : subcount a' a = true -> subcount (take1 a') (take1 a) = true.
Proof.
  unfold subcount, take1; cbn [lo hi]. rewrite !andb_true_iff, !Nat.leb_le. intros [L U]. split; [lia|reflexivity].
Qed.
Lemma fits_sub u a a' q : subcount a' a = true -> fits (u,a) q = true -> fits (u,a') q = true.
Proof.
  unfold fits; simpl. rewrite !andb_true_iff. intros S [T C]. split; auto. eapply subcount_trans; eauto.
Qed.

Lemma erase_infer domain declared : forall e t0 u c, infer domain declared e t0 = Some (u,c) ->
  exists c', infer domain declared (erase e) t0 = Some (u,c') /\ subcount c' c = true.
Proof.
  induction e; intros t0 u c I; simpl in *; try solve [eexists; split; [eassumption|apply subcount_refl]].
  - destruct (infer domain declared e1 t0) as [[v a]|] eqn:A; try discriminate.
    destruct (infer domain declared e2 t0) as [[w b]|] eqn:D; try discriminate.
    destruct (IHe1 _ _ _ A) as [a' [E1 S1]]. destruct (IHe2 _ _ _ D) as [b' [E2 S2]].
    rewrite E1, E2. inversion I; subst. eexists; split; [reflexivity|apply plus_sub; auto].
  - destruct (infer domain declared e1 t0) as [[v a]|] eqn:A; try discriminate.
    destruct (infer domain declared e2 v) as [[w b]|] eqn:D; try discriminate.
    destruct (IHe1 _ _ _ A) as [a' [E1 S1]]. destruct (IHe2 _ _ _ D) as [b' [E2 S2]].
    rewrite E1, E2. inversion I; subst. eexists; split; [reflexivity|apply times_sub; auto].
  - destruct (infer domain declared e t0) as [[v a]|] eqn:A; try discriminate.
    destruct (IHe _ _ _ A) as [a' [E1 S1]]. rewrite E1. inversion I; subst.
    eexists; split; [reflexivity|apply take1_sub; auto].
  - destruct (infer domain declared e t0) as [[v a]|] eqn:A; try discriminate.
    destruct (IHe _ _ _ A) as [a' [E1 S1]]. rewrite E1.
    destruct v; inversion I; subst. eexists; split; [reflexivity|apply subcount_refl].
  - destruct (infer domain declared e t0) as [[v a]|] eqn:A; try discriminate.
    destruct (subcount a single) eqn:S; inversion I; subst.
    destruct (IHe _ _ _ A) as [a' [E1 S1]]. exists a'. split; auto. eapply subcount_trans; eauto.
  - destruct (infer domain declared e1 Number) as [[v a]|] eqn:A; try discriminate.
    destruct (infer domain declared e2 Number) as [[w b]|] eqn:D; try discriminate.
    destruct (IHe1 _ _ _ A) as [a' [E1 S1]]. destruct (IHe2 _ _ _ D) as [b' [E2 S2]].
    rewrite E1, E2.
    destruct (subtype t0 Number && fits (v,a) q && fits (w,b) q) eqn:B0; inversion I; subst.
    rewrite !andb_true_iff in B0. destruct B0 as [[T F] G].
    rewrite T, (fits_sub _ _ _ _ S1 F), (fits_sub _ _ _ _ S2 G). simpl.
    eexists; split; [reflexivity|apply subcount_refl].
Qed.

Theorem erase_accepts domain declared body :
  accepts domain declared body = true -> accepts domain declared (erase body) = true.
Proof.
  unfold accepts. destruct (infer domain declared body domain) as [[u c]|] eqn:E; try discriminate.
  destruct (erase_infer _ _ _ _ _ _ E) as [c' [E' S]]. rewrite E'. intro F.
  destruct declared. eapply fits_sub; eauto.
Qed.
Print Assumptions erase_accepts.

(* Limit-violated assertion never faults *)
Example limit_never_wrong n x : run n (AssertOne (Or Input Self)) x = Cut.
Proof. revert x. induction n; intro x; simpl; auto. rewrite IHn. reflexivity. Qed.

(* Finding 1 *)
Lemma empty_never_completes dom rng l h body :
  h < l -> accepts dom (rng, B l (Some h)) body = true ->
  forall n x, has dom x -> ~ complete (run n body x).
Proof.
  intros L A n x H C. destruct (sound dom _ body A n x H) as [_ [Lo Hi]].
  simpl in *. specialize (Lo C). lia.
Qed.

(* Finding 5 *)
Lemma ext_trans a b c : extendsTrace a b -> extendsTrace b c -> extendsTrace a c.
Proof. intro H. revert c. induction H; intros c K; inversion K; subst; constructor; auto. Qed.
Theorem more_fuel_le body n m x : n <= m -> extendsTrace (run n body x) (run m body x).
Proof. induction 1; [apply ext_refl|]. eapply ext_trans; [eassumption|apply more_fuel]. Qed.
(* complete traces are final *)
Lemma complete_final s t : complete s -> extendsTrace s t -> s = t.
Proof. intros C H. induction H; simpl in *; try contradiction; auto. f_equal; auto. Qed.
Import Examples.
Lemma count_all n m : S n <= m -> run m countUp (Num n) = ret (Num n).
Proof. intro H. pose proof (more_fuel_le countUp (S n) m (Num n) H) as E.
  rewrite count_exact in E. symmetry. apply complete_final; [simpl; auto|exact E]. Qed.
```
