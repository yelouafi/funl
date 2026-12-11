# Second review, of the model at 915a71d

A check of the termination, productivity and variables step: [Core.v](Core.v),
[Erasure.v](Erasure.v), [Termination.v](Termination.v),
[Productivity.v](Productivity.v), [Checks.v](Checks.v) and the README.
[REVIEW.md](REVIEW.md) covers the earlier model.

Every Coq claim below is an `Example` or lemma in the appendix, compiled
against the five modules.

## Verified

- All five modules compile under Coq 8.16.1, and `Core.v` to `Checks.v`
  also under 8.18.0. `coqchk -silent` passes on each module. Every
  `Print Assumptions` reports `Closed under the global context`. There is no
  `Admitted` and no axiom.
- The three-judgment table, the five-row example table, `sumTo`, `doubles`,
  `delayed` and every bullet of "What the review changed" hold.
- No counterexample to `termination`, `total_erasure`, `total_count`,
  `productivity` or `bounded_productive_ends` was found.
- The theorems are not vacuous. The depth bound of `termination` is tight:
  `run 4 sumTo (Num 4) = Cut` and `run 5 sumTo (Num 4) = ret (Num 10)`.
  `complete \/ k <= size` for every k says the limit trace has no `Cut`,
  which is the right notion of productivity. `total` does not bound cost:
  `Cases NM (Lit 0) (Or Self Self)` is total with 1024 answers on 10.
- Variables behave as the README says: index order, shadowing in
  `decreasing`, a local saved before `Cases` being only no-larger (and that
  body does loop), rebinding through `LetIn (Var 0)`, answer order for a
  multi-answer right-hand side, and rejection of `AddVar` on a tuple local.

## Corrections to the first review

The author's three objections are right.

- Restricting `Self` to the predecessor arm is not enough. `reset` loops on 1.
- Recursion under `All` is possible, as `nested` shows. Only
  `All (Or Input Self)` itself has no accepting signature.
- In `AssertOne (Or Input Self)`, `Self` re-enters the assertion. It is a
  self-dependency, not an operand with infinitely many answers.

The point about erasure under `One` also stands: `delayed` never answers and
its erasure finishes at depth 1.

## Findings

### 1. Lower bounds under `accepts` are unchanged, and the stronger judgments repair them

`valid` removes inverted intervals only.

```coq
accepts Number (Number, B 9 None) (Or Self Self) = true
accepts Number (Number, B 7 (Some 7)) Self = true
accepts Number (Tuple, zero) Self = true
accepts Number (Number, B 7 (Some 3)) Self = false
```

The README says this, so it is not an overstatement. `total_count` gives the
lower bound outright. A corollary for `productive` is missing from the
files and worth adding:

```coq
Theorem productive_lower d t b body : productive d (t,b) body = true ->
  forall x, has d x -> exists n, lo b <= size (run n body x).
```

### 2. `total` can recurse only on numbers

`Smaller` arises only from `Cases` on a direct read of the input, and
`Cases` needs a `Number`. The tuple clause of `rank` is never used by an
accepted recursive body.

```coq
total Tuple (Number, many) (Then Each Self) = false
total Any (Number, optional)
  (LetIn FilterNum (Then (Var 0) (Cases N1 (Lit (Num 0)) Self))) = false
```

"The rank of a tuple is its length" reads as if recursion over tuples were
supported. The general statement (a total body on `Tuple` or `Any` has no
reachable `Self`) is argued from the definitions, not proved.

### 3. `decreasing` forgets size facts that plainly hold

Only a bare `Input` or `Var i` is a source. All of these are
`total ... = false` and terminate:

- `Cases q (Lit 0) (Then (One Input) Self)`
- `Cases q (Lit 0) (Then FilterNum Self)`
- `Cases q (Lit 0) (Cases q (Lit 0) (Then Inc Self))`, two predecessors and
  one increment
- `Cases NM (Lit 0) (LetIn (Or Input Input) (Then (Var 0) Self))`, a
  multi-answer right-hand side whose every answer is smaller
- `Then (Fail Number) Self`, an unreachable call

### 4. `guarded` rejects a map over the recursive stream

```coq
Definition mapRec := Or Input (Then Self Inc).
productive Number NM mapRec = false
Lemma mapRec_size n x : size (run n mapRec (Num x)) = n.
```

The guard must also be a single atom as the whole left arm. These are all
`productive ... = false`: `Or (Or Input Input) Self`, `Or (One Input) Self`,
`Or (Then Input Inc) Self`, `Or (LetIn Input (Var 0)) Self`.

### 5. Neither progress judgment models `One` cutting demand

```coq
Definition oneMap := One (Or Input (Then Self Inc)).
accepts Number N1 oneMap = true
productive Number N1 oneMap = false
Lemma oneMap_done n x : run (S n) oneMap x = ret x.
```

Likewise `productive Number N1 (erase delayed) = false` although it answers
at depth 1. `One (Or Input Self)` passes only because `Self` sits directly
in the `Or`.

### 6. `productive` is two tests joined by "or"

It is `accepts && (decreasing || guarded Before)`. A body that counts down
in one arm and streams in another is rejected:

```coq
Definition mixed := Or (Cases NM (Fail Number) Self) (Or Input (Then Inc Self)).
productive Number NM mixed = false
```

Its sizes at depths 1, 2, 3, 6, 8 on input 2 are 0, 0, 1, 2, 3. That it is
productive was observed, not proved. For any body with `Self` under the
left of `Then`, the right-hand side of `LetIn`, `All` or `AssertOne`,
`productive` reduces to `total`.

### 7. README wording

- "At the tighter signature [1,1], `bounded_productive_ends` proves
  termination." It proves `exists n, complete (run n body x)` with no depth
  bound, unlike `termination`, and for any finite upper bound.
- "Direct reads preserve the fact through a local or a `Then`." Direct
  means syntactically `Input` or `Var i` alone (finding 3).
- "Only input, a literal, a local read, increment or addition in the left
  arm count as immediate outputs." The left arm must be exactly one of
  those atoms (finding 4).
- "They do not combine a decreasing phase and a streaming phase" understates
  the gap. Findings 4 and 5 are missed too.
- "`sum_all` calculates the exact result for every natural number." At depth
  `S n` only. The extension to larger depths follows from `more_fuel_le` and
  `complete_final` but is not stated for `sumTo`, as `count_all` is for
  `countUp`.

## The direction

- **The split is principled.** Safe, bounded, productive and total are the
  usual ladder from partial correctness to termination, and the implications
  are proved (`total_productive`, `bounded_productive_ends`, `total_count`).
- **`decreasing`** is a one-argument size-change check with one edge and a
  three-point lattice. Giving every expression an answer origin (pass through
  `One` and `FilterNum`, join over `Or`) would cover finding 3.
- **`guarded`** is syntactic guardedness for corecursion, with its known
  weakness: nothing may be applied to the recursive call. Stating it as "the
  body maps `reaches k` to `reaches (S k)`", with a count-preserving fact for
  `Inc`, `AddVar` and `Var`, would admit `mapRec`.
- **Mixing the two** per call site (each `Self` is either at `Smaller` or
  after a guard), by lexicographic induction on (k, rank), looks sound and
  would accept `mixed`. Not attempted.
- **Before modes.** All three analyses assume a ground input and ground
  answers. Variables are immutable lets, and `Self` still takes one number.
  Nothing yet tests that bindings do not leak between alternatives, which is
  what the count rules depend on once there is a store.
- **Suggested next step.** Add a tuple destructor, a `Cases` on empty versus
  head and tail. It makes tuple rank live (finding 2) and is the first step
  towards `append` in both modes, the README's first open question.
  Sharpening the progress checks (findings 3 to 5) is cheaper but stays
  inside the ground fragment.

## Not checked

- The funl Machine was not run on the README's fork example.
- That `erase` preserves `total` and `productive` is unproved. It looks true.
- The proofs in `Erasure.v` were checked by Coq and not read line by line.
- The productivity of `mixed` and the soundness of the per-call-site
  combination are unproved.

## Appendix: checks

After building the five modules, `coqc -Q . "" Review2.v` on the following.

```coq
Require Import Core Erasure Termination Productivity Checks.
From Coq Require Import List Arith Lia Bool.
Import ListNotations. Import Examples.
Definition N1 := (Number, single).
Definition NM := (Number, many).
Definition q := N1.

(* Verified *)
Example tight : run 4 sumTo (Num 4) = Cut /\ run 5 sumTo (Num 4) = ret (Num 10).
Proof. split; reflexivity. Qed.
Definition expo := Cases NM (Lit (Num 0)) (Or Self Self).
Example expo_total : total Number NM expo = true /\ size (run 11 expo (Num 10)) = 1024.
Proof. split; reflexivity. Qed.
Example indices :
  run 1 (LetIn (Lit (Num 1)) (LetIn (Lit (Num 2)) (Then (Var 1) (AddVar 0)))) (Num 0)
  = ret (Num 3).
Proof. reflexivity. Qed.
Example shadowing :
  total Number N1 (Cases q (Lit (Num 0)) (LetIn Input (LetIn Inc (Then (Var 1) Self)))) = true /\
  total Number N1 (Cases q (Lit (Num 0)) (LetIn Input (LetIn Inc (Then (Var 0) Self)))) = false.
Proof. split; reflexivity. Qed.
Example rebinding :
  total Number N1 (Cases q (Lit (Num 0)) (LetIn Input (LetIn (Var 0) (Then (Var 0) Self)))) = true.
Proof. reflexivity. Qed.
Example rhs_order :
  run 1 (LetIn (Or (Lit (Num 1)) (Lit (Num 2))) (Or (Var 0) Input)) (Num 9)
  = Give (Num 1) (Give (Num 9) (Give (Num 2) (ret (Num 9)))).
Proof. reflexivity. Qed.

(* Finding 1 *)
Example lower1 : accepts Number (Number, B 9 None) (Or Self Self) = true.
Proof. reflexivity. Qed.
Example lower2 : accepts Number (Number, B 7 (Some 7)) Self = true.
Proof. reflexivity. Qed.
Example lower3 : accepts Number (Tuple, zero) Self = true.
Proof. reflexivity. Qed.
Example lower4 : accepts Number (Number, B 7 (Some 3)) Self = false.
Proof. reflexivity. Qed.
Theorem productive_lower d t b body : productive d (t,b) body = true ->
  forall x, has d x -> exists n, lo b <= size (run n body x).
Proof.
  intros P x H. destruct (productivity _ _ _ P x H (lo b)) as [n [C|K]]; exists n; auto.
  apply andb_true_iff in P as [A _]. destruct (sound _ _ _ A n x H) as [_ [L _]]. exact (L C).
Qed.

(* Finding 2 *)
Example tuple1 : total Tuple (Number, many) (Then Each Self) = false.
Proof. reflexivity. Qed.
Example tuple2 : total Any (Number, optional)
  (LetIn FilterNum (Then (Var 0) (Cases N1 (Lit (Num 0)) Self))) = false.
Proof. reflexivity. Qed.

(* Finding 3 *)
Example dec1 : total Number N1 (Cases q (Lit (Num 0)) (Then (One Input) Self)) = false.
Proof. reflexivity. Qed.
Example dec2 : total Number N1 (Cases q (Lit (Num 0)) (Then FilterNum Self)) = false.
Proof. reflexivity. Qed.
Example dec3 :
  total Number N1 (Cases q (Lit (Num 0)) (Cases q (Lit (Num 0)) (Then Inc Self))) = false.
Proof. reflexivity. Qed.
Example dec4 :
  total Number NM (Cases NM (Lit (Num 0)) (LetIn (Or Input Input) (Then (Var 0) Self))) = false.
Proof. reflexivity. Qed.
Example dec5 : total Number (Number, zero) (Then (Fail Number) Self) = false.
Proof. reflexivity. Qed.

(* Finding 4 *)
Definition mapRec := Or Input (Then Self Inc).
Example map_rejected : accepts Number NM mapRec = true /\ productive Number NM mapRec = false.
Proof. split; reflexivity. Qed.
Lemma bind_inc_size call s :
  safe Number s -> size (bind s (evalIn call [] Inc)) = size s.
Proof.
  induction s; simpl; auto. intros [V S]. destruct v; simpl in *; try contradiction.
  rewrite IHs; auto.
Qed.
Lemma mapRec_size n x : size (run n mapRec (Num x)) = n.
Proof.
  revert x. induction n; intro x; [reflexivity|].
  change (S (size (bind (run n mapRec (Num x)) (evalIn (run n mapRec) [] Inc))) = S n).
  f_equal.
  assert (A : accepts Number NM mapRec = true) by reflexivity.
  pose proof (proj1 (sound Number NM mapRec A n (Num x) I)) as Sf. simpl in Sf.
  rewrite bind_inc_size; auto.
Qed.
Example guards :
  productive Number NM (Or (Or Input Input) Self) = false /\
  productive Number NM (Or (One Input) Self) = false /\
  productive Number NM (Or (Then Input Inc) Self) = false /\
  productive Number NM (Or (LetIn Input (Var 0)) Self) = false.
Proof. repeat split. Qed.

(* Finding 5 *)
Definition oneMap := One (Or Input (Then Self Inc)).
Example one_rejected : accepts Number N1 oneMap = true /\ productive Number N1 oneMap = false.
Proof. split; reflexivity. Qed.
Lemma oneMap_done n x : run (S n) oneMap x = ret x.
Proof. reflexivity. Qed.
Example erased_delayed :
  productive Number N1 (erase delayed) = false /\ run 1 (erase delayed) (Num 0) = ret (Num 0).
Proof. split; reflexivity. Qed.

(* Finding 6 *)
Definition mixed := Or (Cases NM (Fail Number) Self) (Or Input (Then Inc Self)).
Example mixed_rejected : accepts Number NM mixed = true /\ productive Number NM mixed = false.
Proof. split; reflexivity. Qed.
Example mixed_sizes :
  map (fun n => size (run n mixed (Num 2))) [1;2;3;6;8] = [0;0;1;2;3].
Proof. reflexivity. Qed.
Example check_blocks : productive Number NM (Or Input (AssertOne Self)) = false.
Proof. reflexivity. Qed.
```
