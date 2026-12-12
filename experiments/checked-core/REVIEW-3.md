# Third review, of the model at fb82d20

A check of the tuple step: `TupleCases`, `ConsVar`, fixed arguments,
[Tuples.v](Tuples.v), [ProgressErasure.v](ProgressErasure.v) and the README.
[REVIEW.md](REVIEW.md) and [REVIEW-2.md](REVIEW-2.md) cover the earlier models.

Every Coq claim below is an `Example`, `Lemma` or `Theorem` in the appendix,
compiled against the seven modules.

## Verified

- All seven modules compile under Coq 8.16.1 and 8.18.0. `coqchk -silent`
  passes on each. Every `Print Assumptions` reports
  `Closed under the global context`. There is no `Admitted` and no axiom.
- No counterexample to the new theorems was found. The README's theorem
  statements match the Coq.
- Shapes are unchanged. Tuples are still flat lists of naturals, and `has`,
  `join` and `subtype` are as before.
- The destructor behaves as described. The empty arm receives `Tup []`. The
  nonempty arm receives the tail with the head as local 0. A number input
  gives `Wrong`. The head shadows outer locals. Recursion on the tail of the
  tail is total, and `Self` in the empty arm is not.
- The `mixed`, `trap`, `total_erase`, `productive_erase` and `sum_above`
  claims match their theorems. The `trap` counterexample is right, and the
  per-call-site combination suggested in the second review is withdrawn.

## Findings

### 1. `forwardAppend` is a family of one-argument functions

`Self` still takes one value. The suffix lives in `fixed`, which `runIn`
supplies unchanged at every unfolding. No expression can call the definition
with a different fixed argument.

```coq
accepts Tuple oneTuple forwardAppend = false
run 1 forwardAppend (Tup []) = Wrong
```

Nothing with two changing arguments is expressible: zip, reverse with an
accumulator, or `append` as a helper on a computed suffix. This matters for
the next step, since `append(out,out,in)` has two outputs.

"A single definition can append two ground tuples of any finite lengths"
is true only with the suffix as an external parameter.

### 2. Forward append needed neither recursion nor `TupleCases`

```coq
Definition appendFlat := All (Or Each (Then (Var 0) Each)).
totalIn Tuple oneTuple [Tuple] appendFlat = true
Theorem appendFlat_exact xs ys n :
  runIn [Tup ys] (S n) appendFlat (Tup xs) = ret (Tup (xs ++ ys)).
```

It is exact at depth 1, where `forwardAppend` needs depth above the length.
`mapSucc` duplicates `incrementAll` and `enumerateTuple` duplicates `Each`.
`dropZeros` is probably also writable with `All (Then Each ...)`; that was
not compiled. Of the examples in `Tuples.v`, only `sumTuple` is certainly new.

What the destructor does add is recursion that depends on position:

```coq
Definition reverse := TupleCases oneTuple Input (All (Or (Then Self Each) (Var 0))).
Theorem reverse_exact xs : forall n, length xs < n ->
  run n reverse (Tup xs) = ret (Tup (rev xs)).
Definition swap2 :=
  TupleCases oneTuple Input (TupleCases oneTuple (ConsVar 0) (Then (ConsVar 1) (ConsVar 0))).
```

These are better showcases than `append`.

### 3. The count rule cannot say n+1

The prefixes of a tuple, half of backward append, are already expressible
and total. The checker can only give them [1,∞].

```coq
Definition prefixes :=
  TupleCases (Tuple, B 1 None) (Lit (Tup [])) (Or (Lit (Tup [])) (Then Self (ConsVar 0))).
total Tuple (Tuple, B 1 None) prefixes = true
total Tuple (Tuple, B 2 None) prefixes = false
total Tuple (Tuple, B 1 (Some 100)) prefixes = false
Theorem prefixes_count xs : forall n, length xs < n ->
  size (run n prefixes (Tup xs)) = S (length xs).
```

`suffixes` is likewise total. "The checker sees only the two shapes" is
true, and its cost is that every search producing tuples has an upper bound
of 1 or ∞.

### 4. An `Any` input cannot be destructured

There is still no tuple filter (first review, finding 6).

```coq
accepts Any (Number, many) (TupleCases (Number, many) (Fail Number) (Var 0)) = false
accepts Any (Number, many) (Or FilterNum Each) = false
```

So no single definition can recurse on both numbers and tuples
(`no_mixed_domain`).

### 5. `decreasing` has the same gaps on tuples as on numbers

- `twoDown` drops two elements and puts one back. It is accepted, not
  `productive`, and terminates: `twoDown_done` proves
  `length xs < n -> complete (run n twoDown (Tup xs))`.
- `TupleCases oneTuple Input (Then (One Input) Self)` is not total.
- A number `Cases` placed directly in the nonempty arm sees the tail and is
  rejected, so the head must be fed back through `Then (Var i)`.

### 6. Smaller points

- `bounded_depth` matches its theorem. On the guarded route the rank premise
  is unused and the bound is loose:
  `run 1 (One (Or Input Self)) (Num 100) = ret (Num 100)`.
- `productive_lower` and `bounded_productive_ends` have no fixed-argument
  form, although `soundIn`, `terminationIn` and `productivityIn` do.
  `productive_lowerIn` holds and is in the appendix.
- "The same rules check a recursive increment of each element, a filter
  that drops zeros, a sum and an ordered enumeration" reads as new
  capability. Only the sum is (finding 2).

## Towards backward append

- **What is missing is the answer.** A split is a pair of tuples, and
  `value` has no pair and no tuple of tuples.
- **Two ways to let a goal bind outputs.**
  1. Add a pair shape and keep single-value answers. Each mode is then its
     own function from inputs to an output tuple, as in Mercury. `bind`,
     `times_good` and the three analyses stay intact. It tests ordering and
     counts. It does not test that bindings stay separate between
     alternatives, which is trivial without a store.
  2. Make answers environments. `Then` threads the environment and `Or`
     restores it per alternative. This is the store-transforming semantics of
     the README's step 4 restricted to ground bindings, and the composition
     proofs must be redone.
- **Counts indexed by rank.** Getting n+1 statically needs bounds that depend
  on the input rank, for example `hi : nat -> option nat`, with `Self` at
  `Smaller` giving the bound at rank-1 and `Or` adding one. This reuses the
  rank that `decreasing` already tracks.
- **Suggested order.**
  1. Add a `Pair` value and shape with a constructor and two projections.
  2. Write `splits` as one definition returning (prefix, suffix).
  3. Prove the answers are exactly the n+1 splits in order, and that each
     re-appends to the input, with `forwardAppend_exact` as the specification.
  4. Add rank-indexed upper bounds.
  5. Add a store only when two goals must share a variable.
- **Demand analysis.** The trap shows the missing ingredient is what the
  caller consumes. A candidate is a demand transformer: given the demand an
  expression receives (0, 1, k or all), compute what it demands of each
  sub-search and of `Self`. `One` turns k into 1. `All` and `AssertOne` turn
  anything into all. `Then p q` demands all of `p` when `q` can fail, and at
  most k when `q` gives at least one answer per input. Productivity is then
  "`Self` is only demanded at a strictly smaller (demand, rank) pair". This
  is a proposal; none of it was formalised.

## Still open from the earlier reviews

- No tuple filter for `Any`.
- `source` tracks only a bare `Input` or `Var`.
- `One` cutting demand is not modelled.
- The annotation on `Fail` still widens joins.
- Lower bounds under plain `accepts` remain self-justifying. This is
  documented, which is reasonable.
- No differential test against the Machine has been tried.

## Not checked

- The funl Machine was not run.
- The proofs in `ProgressErasure.v` were checked by Coq and not read.
- The pair shape, rank-indexed bounds and the demand transformer are
  proposals.
- `dropZeros` through `All` was not compiled.

## Appendix: checks

After building the seven modules, `coqc -Q . "" Review3.v` on the following.

```coq
Require Import Core Erasure Termination Productivity Checks Tuples.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
Definition TM := (Tuple, many).

(* ---- README examples ---- *)
Example readme_append : runIn [Tup [7;8]] 3 forwardAppend (Tup [2;2]) = ret (Tup [2;2;7;8]).
Proof. reflexivity. Qed.
(* without the fixed argument the same body is rejected and faults *)
Example append_needs_fixed : accepts Tuple oneTuple forwardAppend = false /\ run 1 forwardAppend (Tup []) = Wrong.
Proof. split; reflexivity. Qed.

(* ---- destructor semantics ---- *)
Example arms : run 1 (TupleCases oneTuple Input Input) (Tup [1;2]) = ret (Tup [2])
  /\ run 1 (TupleCases oneTuple Input Input) (Tup []) = ret (Tup [])
  /\ run 1 (TupleCases (Number,single) (Lit (Num 0)) (Var 0)) (Tup [9;2]) = ret (Num 9)
  /\ run 1 (TupleCases oneTuple Input Input) (Num 3) = Wrong.
Proof. repeat split; reflexivity. Qed.
(* head shadows an outer local: outer moves to index 1 *)
Definition shadow := LetIn (Lit (Num 5)) (TupleCases (Number,single) (Var 0) (Then (Var 1) (AddVar 0))).
Example shadow_ok : accepts Tuple (Number,single) shadow = true
  /\ run 1 shadow (Tup [3]) = ret (Num 8) /\ run 1 shadow (Tup []) = ret (Num 5).
Proof. repeat split; reflexivity. Qed.
(* An Any input can never be destructured: there is no tuple filter *)
Example any_stuck : accepts Any (Number,many) (TupleCases (Number,many) (Fail Number) (Var 0)) = false
  /\ accepts Any (Number,many) (Or FilterNum Each) = false.
Proof. split; reflexivity. Qed.
(* number Cases inside the nonempty arm sees the tail, so the head must be re-fed *)
Example cases_on_tail : accepts Tuple (Number,single)
   (TupleCases (Number,single) (Lit (Num 0)) (Cases (Number,single) (Lit (Num 0)) Input)) = false.
Proof. reflexivity. Qed.
(* swap first two elements: needs two heads in scope *)
Definition swap2 := TupleCases oneTuple Input (TupleCases oneTuple (ConsVar 0) (Then (ConsVar 1) (ConsVar 0))).
Example swap2_ok : total Tuple oneTuple swap2 = true /\ run 1 swap2 (Tup [1;2;3]) = ret (Tup [2;1;3]).
Proof. split; reflexivity. Qed.

(* ---- decreasing: surprising accept / reject ---- *)
Example tail_tail : total Tuple oneTuple (TupleCases oneTuple Input (TupleCases oneTuple Input Self)) = true.
Proof. reflexivity. Qed.
(* drop two, put one back: terminates, rejected *)
Definition twoDown := TupleCases oneTuple Input (TupleCases oneTuple Input (Then (ConsVar 0) Self)).
Example twoDown_rejected : accepts Tuple oneTuple twoDown = true /\ productive Tuple oneTuple twoDown = false.
Proof. split; reflexivity. Qed.
Lemma append_done0 s : append s Done = s.
Proof. induction s; simpl; congruence. Qed.
Lemma twoDown_done xs : forall n, length xs < n -> complete (run n twoDown (Tup xs)).
Proof.
  unfold run. remember (length xs) as l. revert xs Heql.
  induction l as [l IH] using lt_wf_ind. intros xs E [|n] N; [lia|].
  destruct xs as [|a [|b xs]]; simpl; auto.
  rewrite append_done0.
  apply (IH (length (b :: xs))); subst; simpl in *; auto; lia.
Qed.
(* Self in the empty arm, and recursion on the fixed argument or on a head *)
Example empty_arm_self : total Tuple oneTuple (TupleCases oneTuple Self Input) = false.
Proof. reflexivity. Qed.
(* One Input / tail via a non-bare read *)
Example one_tail : total Tuple oneTuple (TupleCases oneTuple Input (Then (One Input) Self)) = false.
Proof. reflexivity. Qed.
(* a definition cannot recurse on both numbers and tuples: domain Any blocks both destructors *)
Example no_mixed_domain :
  accepts Any (Number,many) (Or (Then FilterNum (Cases (Number,many) (Fail Number) Self)) (Fail Number)) = true
  /\ total Any (Number,many) (Or (Then FilterNum (Cases (Number,many) (Fail Number) Self)) (Fail Number)) = false.
Proof. split; reflexivity. Qed.

(* ---- forward append needs neither recursion nor TupleCases ---- *)
Definition appendFlat := All (Or Each (Then (Var 0) Each)).
Example appendFlat_total : totalIn Tuple oneTuple [Tuple] appendFlat = true.
Proof. reflexivity. Qed.
Lemma collect_items zs : collect (items zs) = ret (Tup zs).
Proof. induction zs; simpl; auto. rewrite IHzs. reflexivity. Qed.
Lemma items_app xs ys : append (items xs) (items ys) = items (xs ++ ys).
Proof. induction xs; simpl; auto. rewrite IHxs. reflexivity. Qed.
Lemma append_done s : append s Done = s.
Proof. induction s; simpl; congruence. Qed.
Theorem appendFlat_exact xs ys n : runIn [Tup ys] (S n) appendFlat (Tup xs) = ret (Tup (xs ++ ys)).
Proof.
  simpl. rewrite append_done, items_app. apply collect_items.
Qed.

(* ---- reverse is expressible (snoc via All) ---- *)
Definition reverse := TupleCases oneTuple Input (All (Or (Then Self Each) (Var 0))).
Example reverse_total : total Tuple oneTuple reverse = true.
Proof. reflexivity. Qed.
Theorem reverse_exact xs : forall n, length xs < n -> run n reverse (Tup xs) = ret (Tup (rev xs)).
Proof.
  unfold run. induction xs as [|h xs IH]; intros [|n] N; simpl in N; try lia; [reflexivity|].
  change (collect (append (bind (runIn [] n reverse (Tup xs)) (evalIn (runIn [] n reverse) [Num h] Each)) (ret (Num h))) = ret (Tup (rev (h :: xs)))).
  rewrite (IH n ltac:(lia)).
  change (collect (append (append (items (rev xs)) Done) (ret (Num h))) = ret (Tup (rev xs ++ [h]))).
  rewrite append_done.
  change (ret (Num h)) with (items [h]). rewrite items_app. apply collect_items.
Qed.

(* ---- half of backward append: the n+1 prefixes; the count rule only says [1,inf] ---- *)
Definition prefixes :=
  TupleCases (Tuple, B 1 None) (Lit (Tup [])) (Or (Lit (Tup [])) (Then Self (ConsVar 0))).
Example prefixes_total : total Tuple (Tuple, B 1 None) prefixes = true.
Proof. reflexivity. Qed.
Example prefixes_no_better : total Tuple (Tuple, B 2 None) prefixes = false
  /\ total Tuple (Tuple, B 1 (Some 100)) prefixes = false.
Proof. split; reflexivity. Qed.
Example prefixes_run : run 3 prefixes (Tup [1;2]) =
  Give (Tup []) (Give (Tup [1]) (ret (Tup [1;2]))).
Proof. reflexivity. Qed.
Lemma bind_cons_size call env h s : safe Tuple s ->
  size (bind s (evalIn call (Num h :: env) (ConsVar 0))) = size s.
Proof. induction s; simpl; auto. intros [V S]. destruct v; simpl in *; try contradiction. rewrite IHs; auto. Qed.
Theorem prefixes_count xs : forall n, length xs < n -> size (run n prefixes (Tup xs)) = S (length xs).
Proof.
  induction xs as [|h xs IH]; intros [|n] N; simpl in N; try lia; [reflexivity|].
  change (S (size (bind (run n prefixes (Tup xs)) (evalIn (run n prefixes) [Num h] (ConsVar 0)))) = S (S (length xs))).
  rewrite bind_cons_size, (IH n ltac:(lia)); auto.
  assert (A : accepts Tuple (Tuple, B 1 None) prefixes = true) by reflexivity.
  exact (proj1 (sound Tuple _ prefixes A n (Tup xs) I)).
Qed.
(* suffixes likewise *)
Definition suffixes := Or Input (TupleCases TM (Fail Tuple) Self).
Example suffixes_total : total Tuple TM suffixes = true /\
  run 3 suffixes (Tup [1;2]) = Give (Tup [1;2]) (Give (Tup [2]) (ret (Tup []))).
Proof. split; reflexivity. Qed.

(* ---- bounded_depth is loose on the guarded route ---- *)
Example loose : run 1 (One (Or Input Self)) (Num 100) = ret (Num 100).
Proof. reflexivity. Qed.
(* productive_lower with fixed arguments is missing from the files; it holds *)
Theorem productive_lowerIn d t b ctx fixed body : Forall2 has ctx fixed ->
  productiveIn d (t,b) ctx body = true ->
  forall x, has d x -> exists n, lo b <= size (runIn fixed n body x).
Proof.
  intros V P x H. destruct (productivityIn _ _ _ _ _ V P x H (lo b)) as [n [C|K]]; exists n; auto.
  apply andb_true_iff in P as [A _]. destruct (soundIn _ _ _ _ _ V A n x H) as [_ [L _]]. exact (L C).
Qed.
```
