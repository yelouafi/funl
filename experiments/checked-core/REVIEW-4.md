# Fourth review, of the model at 185773f

A check of the size step: [Sizes.v](Sizes.v), the rewritten
[Termination.v](Termination.v), [SizeChecks.v](SizeChecks.v),
[Splits.v](Splits.v) and the README. [REVIEW.md](REVIEW.md),
[REVIEW-2.md](REVIEW-2.md) and [REVIEW-3.md](REVIEW-3.md) cover the earlier
models.

Every Coq claim below is an `Example` or `Lemma` in the appendix, compiled
against the ten modules. Timings are from `Time Eval vm_compute` and are
not part of the appendix.

## Verified

- All ten modules compile under Coq 8.16.1 and 8.18.0. `coqchk -silent`
  passes on each. Every `Print Assumptions` reports
  `Closed under the global context`. There is no `Admitted` and no axiom.
- No counterexample to the new theorems was found. The README's theorem
  statements match the Coq.
- The fact table, `twoDown`, `evenLength`, `oneOrTwo` at [0,2],
  `grid_formula`, the three bullets on `step_local` and `index_unique`,
  `indexed_sound` and `indexed_exact`, the splits table, `reverse_exact`,
  `flat_exact` and `guarded_cap` hold as described.
- `Splits.v` is honest. `encode`, `decode`, `splits` and `readSplits` are
  Coq functions outside the language, and the program emits only flat
  tuples. `split_exact`, `decoded_splits`, `split_relation`, `split_order`
  and `split_count` hold for every input at every depth above the length.
- The statement and depth bound of `termination` are unchanged.
- No previously accepted program was found to be rejected now. This rests on
  the retained examples compiling and on the few in the appendix. It is not
  a systematic comparison of the old `decreasing` with `descends`.

## What the count theorem says

- **Inferred object.** `inferCounts d q ctx body : option (nat -> bounds)`.
  It is `Some f` exactly when `totalIn` holds, and `None` otherwise.
- **Computability.** The checker computes `f r` alone for each concrete r,
  iterating the recurrence `S r` times. A formula for every r, such as
  `prefix_formula`, is a separate proof by `index_unique` or induction.
- **Unique solution.** `index_unique`: any `g` with `g r = step a g r` for
  every r equals `indexCounts a` pointwise. It follows from `step_local`,
  which is syntactic and needs only `descends`.
- **Soundness.** `indexed_sound` is general. For every body with
  `inferCounts = Some f` and every well-shaped list of fixed arguments it
  gives safety, shape and the upper bound `f (rank x)` at every depth, the
  lower bound on completion, and completion above `rank x`.
- **Index.** The rank of the input only. Numbers and tuples share it, so a
  `Cases` predecessor is an exact step of one. Fixed arguments, literals and
  the answers of `Self` and `All` are `Untracked`.
- **Where it gives up.** Every non-total body, including every stream:
  `inferCounts Number (Number,many) [] fromHere = None`.

## Corrections to the third review

The author's four corrections are right.

- A search producing tuples can have a finite upper bound above one.
  `Or Input Input` is exactly two.
- `no_mixed_domain` was one example. That body is now total at domain `Any`
  (`now_total`), so the general claim was false.
- Reading any smaller call as rank-1 is unsound. `evenLength` shows it.
- Splits are expressible through the flat encoding.

## Findings

### 1. The curve cannot rescue an interval rejection or discharge an assertion

```coq
Definition zeroEach := TupleCases (Number, B 1 None) (Or (Lit (Num 7)) Each) (Var 0).
Lemma gate_curve r : curveOf [] zeroEach r = single.
inferCounts Tuple N1 [] zeroEach = None
accepts Tuple N1 zeroEach = false
accepts Tuple (Number, B 1 None) (AssertOne zeroEach) = false
```

The size pass knows that `Each` on the empty tuple yields nothing. The
interval pass does not, and it alone decides. A declaration still cannot
state n+1. The README's "Investigate how indexed counts can discharge
assertions" concedes this.

### 2. The two contracts are never intersected

```coq
curveOf [] FilterNum 5 = optional        (* declared, and true: exactly one *)
```

The README admits this case. No theorem states the meet of the interval
and the curve, though `total_count` and `indexed_sound` give it together.

### 3. Only sizes relative to the one changing input exist

```coq
curveOf [] (Then (Lit (Tup [1;2])) Each) 0 = many      (* actual: 2 *)
curveOf [Tuple] (Then (Var 0) Each) r = many
curveOf [Tuple] (LetIn Each (Then (Var 1) Each)) 3 = B 0 None
```

A count indexed by a second quantity, such as a fixed argument's length or
a product n·m, is [0,∞]. The answers of `Self` are `Untracked`, so there is
no output-size fact. "reverse preserves length" cannot be stated, and
neither can |prefix| + |suffix| = n for splits.

### 4. Size facts are still lost in terminating programs

Each of these is accepted and not total:

- `TupleCases q Input (Then (Or Input (Fail Tuple)) Self)`. An alternative
  with no answers is `Untracked`, and `merge` with `Untracked` is
  `Untracked`.
- `TupleCases oneTuple Input (Then (All Each) Self)`. `All` forgets length.
- `Then Inc (Cases N1 Input (Cases N1 Input Self))`. There is no negative
  gap. The same steps in the other order are total.
- `Cases N1 Input (LetIn (Lit (Num 0)) (Then (AddVar 0) Self))`.
- `Then (Fail Number) Self`, an unreachable call.

### 5. Evaluating the curve is exponential in the number of call sites

For `Cases (Number,many) (Fail Number) (Or Self Self)`, with exact gaps and
every count zero, `vm_compute` took 0.012 s at rank 14, 0.185 s at 18 and
2.98 s at 22. `iterateCounts` unfolds again without sharing. Recurrences
with one call are fast: `prefixIndex 600` took 0.03 s.

"Querying a large rank can be costly because `through` may revisit smaller
ranks" names only one of the two causes.

### 6. No program in the language can consume a split

Decoding needs a second definition, and there is one.

### 7. README wording

- "It needs no input values, sample lengths or recursion budget." True for
  the caller. Internally `indexCounts` iterates `S r` times.
- "Both contracts apply, and each can be more precise on different
  expressions." It omits that the indexed one exists only when the interval
  one passes, and never informs `AssertOne`.
- "Choice keeps an exact gap when both alternatives agree" omits that an
  alternative with no answers, or any untracked one, destroys the fact.
- "`Each` gives exactly r answers on a tuple of known rank r." Known means
  known relative to the input. A literal's rank is not known.
- "The size pass can recover the rank of some tuples." It recovers offsets
  from the input rank only.

## The direction

- **It is a known design.** Gaps are a one-parameter size-change analysis
  with non-negative weights. The count pass follows the number-of-solutions
  analysis for logic programs: derive argument-size relations, then a
  recurrence on solution counts, then solve it separately. That line of work
  also has what is missing here, size relations for outputs and several size
  variables. This comparison is from memory and was not checked against the
  papers.
- **Weight.** `Sizes.v` replaced the old `decreasing` check, and one pass
  now gives termination and counts with one soundness lemma. The cost is two
  unrelated count systems, the interval and the curve. That duplication is
  the thing to remove.
- **Readiness for products and modes.** Partial. The pass is independent of
  typing and will port. It has one index and no output sizes, and nothing yet
  exercises isolation of bindings between alternatives. For splits the
  interesting fact relates two outputs, which a gap per value cannot hold.
- **Suggested order, cheapest first.**
  1. Add a `Pair` value and shape. Port `splitBody` without the encoding and
     prove it equal to the encoded one under `decode`, with `split_exact` as
     the oracle. A program can then re-append its own splits.
  2. Add a declared output gap to the signature, checked like the interval,
     so the answers of `Self` are no longer `Untracked`. Length preservation
     and the split length equation become expressible.
  3. Let `AssertOne` and the top-level fit consult the curve when it exists
     (finding 1). This is the first place the new machinery would change what
     is accepted.
  4. Compute `indexCounts` bottom-up (finding 5).

  A store and modes come after 1 and 2.

## Still open from the earlier reviews

- No tuple filter for an `Any` input.
- `productive` does not model `One` cutting demand or a map over a recursive
  stream. There is no demand analysis.
- The annotation on `Fail` widens joins, and now also erases size facts.
- Lower bounds under plain `accepts` are self-justifying. This is documented.
- One definition and one changing argument.
- No differential test against the Machine.

## Not checked

- The funl Machine was not run.
- `Erasure.v` and `ProgressErasure.v` were checked by Coq and not re-read.
- The four proposed experiments are not formalised.

## Appendix: checks

After building the ten modules, `coqc -Q . "" Review4.v` on the following.

```coq
Require Import Core Erasure Termination Productivity Checks Tuples SizeChecks Splits.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
Definition N1 := (Number, single). Definition TM := (Tuple, many).
Definition curveOf ctx b := indexCounts (compileSizes ctx b).

(* ---- 1. the curve is gated by the interval check and cannot rescue it ---- *)
Definition zeroEach := TupleCases (Number, B 1 None) (Or (Lit (Num 7)) Each) (Var 0).
Example gate_rejects : inferCounts Tuple N1 [] zeroEach = None /\ accepts Tuple N1 zeroEach = false.
Proof. split; reflexivity. Qed.
Lemma gate_curve r : curveOf [] zeroEach r = single.
Proof. destruct r; reflexivity. Qed.
Example gate_run : run 1 zeroEach (Tup []) = ret (Num 7) /\ run 1 zeroEach (Tup [4;5]) = ret (Num 4).
Proof. split; reflexivity. Qed.
(* nor can the curve discharge an assertion *)
Example assert_ignores_curve :
  accepts Tuple (Number, B 1 None) zeroEach = true /\
  accepts Tuple (Number, B 1 None) (AssertOne zeroEach) = false.
Proof. split; reflexivity. Qed.

(* ---- 2. the curve can be worse than the declaration ---- *)
Example filter_curve : inferCounts Number N1 [] FilterNum = Some (curveOf [] FilterNum)
  /\ curveOf [] FilterNum 5 = optional.
Proof. split; reflexivity. Qed.
(* absolute ranks are invisible: a literal tuple, a fixed argument *)
Example lit_loose : curveOf [] (Then (Lit (Tup [1;2])) Each) 0 = many
  /\ run 1 (Then (Lit (Tup [1;2])) Each) (Tup []) = Give (Num 1) (ret (Num 2)).
Proof. split; reflexivity. Qed.
Example fixed_loose r : curveOf [Tuple] (Then (Var 0) Each) r = many.
Proof. reflexivity. Qed.
Example product_loose : curveOf [Tuple] (LetIn Each (Then (Var 1) Each)) 3 = B 0 None.
Proof. reflexivity. Qed.

(* ---- 3. size facts: surprising rejections ---- *)
(* an alternative with no answers erases the fact *)
Example fail_poisons :
  total Tuple (Tuple,B 0 (Some 1)) (TupleCases (Tuple,B 0 (Some 1)) Input (Then (Or Input (Fail Tuple)) Self)) = false
  /\ accepts Tuple (Tuple,B 0 (Some 1)) (TupleCases (Tuple,B 0 (Some 1)) Input (Then (Or Input (Fail Tuple)) Self)) = true.
Proof. split; reflexivity. Qed.
(* All forgets length: copy the tail, then recurse *)
Example all_forgets :
  total Tuple oneTuple (TupleCases oneTuple Input (Then (All Each) Self)) = false
  /\ accepts Tuple oneTuple (TupleCases oneTuple Input (Then (All Each) Self)) = true.
Proof. split; reflexivity. Qed.
(* no negative gap: one up then two down *)
Example up_first :
  total Number N1 (Then Inc (Cases N1 Input (Cases N1 Input Self))) = false
  /\ total Number N1 (Cases N1 Input (Cases N1 Input (Then Inc Self))) = true.
Proof. split; reflexivity. Qed.
(* adding a literal zero *)
Example add_zero :
  total Number N1 (Cases N1 Input (LetIn (Lit (Num 0)) (Then (AddVar 0) Self))) = false.
Proof. reflexivity. Qed.
(* unreachable Self *)
Example dead_self : total Number (Number,zero) (Then (Fail Number) Self) = false.
Proof. reflexivity. Qed.

(* ---- 4. changes against earlier rounds (now accepted) ---- *)
Example now_total :
  total Number N1 (Cases N1 (Lit (Num 0)) (Then FilterNum Self)) = true
  /\ total Number N1 (Cases N1 (Lit (Num 0)) (Then (One Input) Self)) = true
  /\ total Any (Number,many) (Then FilterNum (Cases (Number,many) (Fail Number) Self)) = true
  /\ total Number N1 (One (Or Input Self)) = false.
Proof. repeat split; reflexivity. Qed.

(* ---- 5. recurrences on numbers, exponential and fib-like ---- *)
Definition expo := Cases (Number,many) (Lit (Num 0)) (Or Self Self).
Lemma expo_formula r : curveOf [] expo r = exactly (2 ^ r).
Proof.
  apply (index_unique [] expo eq_refl (fun n => exactly (2 ^ n))).
  intros [|n]; [reflexivity|].
  cbn. rewrite Nat.sub_0_r. unfold plus, exactly, lift2; cbn. f_equal; [|f_equal]; lia.
Qed.
Definition countdown := Cases (Number,many) (Lit (Num 0)) (Or Input Self).
Example countdown_curve : curveOf [] countdown 6 = exactly 7.
Proof. reflexivity. Qed.
(* streams get nothing *)
Example stream_none : inferCounts Number (Number,many) [] fromHere = None.
Proof. reflexivity. Qed.
```
