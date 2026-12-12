# Sixth review, of the model at 719279f

A check of the branch-sensitive step in `20114eb` and of
[REVIEW-5-RESPONSE.md](REVIEW-5-RESPONSE.md): [Branching.v](Branching.v),
[BranchCompatibility.v](BranchCompatibility.v),
[BranchChecks.v](BranchChecks.v), the changed
[Termination.v](Termination.v) and the README. [REVIEW.md](REVIEW.md) to
[REVIEW-5.md](REVIEW-5.md) cover the earlier models.

Every Coq claim below is an `Example`, `Lemma` or `Theorem` in the appendix,
compiled against the sixteen modules. Timings are from
`Time Eval vm_compute` under Coq 8.18.0 and are not part of the appendix.

## Verified

- All sixteen modules and the response's appendix compile under Coq 8.16.1
  and 8.18.0. `coqchk -silent` passes on each. Every `Print Assumptions`
  reports `Closed under the global context`. There is no `Admitted` and no
  axiom.
- The appendix of REVIEW-5 still compiles against this commit.
- No counterexample to `countAt_sound` was found, and no arm judged
  impossible that can run. The `Untracked`, `AtLeast`, local and
  fixed-argument cases and the number-versus-tuple rank question were read
  against `live`, `localGap` and the proofs. No value other than the one
  tested inherits the empty fact, because `Then` resets the flag.
- `countAt_sound`, `countAt_erase`, `countAt_through`, `countAt_consistent`
  and the conservativity theorems state what the response says. The
  regression table (`tight`, `inside`, `fixed_inside`, `base0`,
  `loopAboveZero`, `typeFault`, `badBase`) and the `indirect` limitation
  match their theorems.
- The conservativity theorems are stated for all bodies and contexts.
  `total_every_row` covers every old row without the shortcut.
  `checkedCount_preserved` gives a new success with an equal or tighter
  interval. `certified_preserved` and `total_allRanks` follow.
- Termination is unchanged. `totalIn` is still `acceptsIn && descends` over
  every arm, and `termination` has the same statement and depth bound.
- The response's correction to REVIEW-5, finding 4, is right. [1,0] fits
  [1,1] and does not fit [2,2]. "Fits anything" was too strong.
- Cost is close to linear in the rank for small counts. At rank 1000,
  `countAt` took 0.02 s on `recursiveSeven`, 0.02 s on `hinted`, 0.11 s on
  `splitBody` and 0.03 s on `noAnswers`.

## Exact statements

- `countAt d q ctx body r : option bounds` is computable. It builds a table
  of checked rows for the ranks below r, then checks rank r against it.
  `Some b` means every rank through r passed and b is the inferred interval
  at r.
- b always lies within the declaration:
  `within : countAt d q ctx body r = Some b -> subcount b (snd q) = true`.
  The declaration is a bound to meet and still narrows `Self` call sites.
  It is no longer intersected into the report.
- `AllRanks` is a `Prop`: every rank has a successful query. It needs a
  proof, now usually by `curve_induction`.
- `countAt_sound` needs well-shaped fixed arguments and an input of rank
  exactly r. It gives the declared contract and the reported interval at
  every depth, and completion above r.
- `countAt_erase` goes one way. If the original succeeds with b, the erased
  body succeeds with the same b.
- `curve_induction` takes a candidate curve `expected` and a proof of
  `checkRank ... r expected = Some (expected r)` for an arbitrary r. It
  concludes `countAt ... r = Some (expected r)` for every r.
- `reachable_consistent` assumes an actual input and environment satisfying
  the gaps, the empty fact, the shapes, descent on live paths and valid
  recursive assumptions.

## Findings

### 1. An arm that is dead at every rank is never inspected

```coq
Definition garbage :=
  TupleCases N1 (TupleCases N1 (Lit (Num 7))
    (Then (Var 99) (Cases (Tuple, B 5 (Some 2)) (Then Inc Self) Each))) (Var 0).
Theorem garbage_all r : countAt Tuple N1 [] garbage r = Some single.
accepts Tuple N1 garbage = false
wellFormed garbage = false
descends (compileSizes [] garbage) = false
```

The inner successor arm holds an unbound variable, an inverted annotation,
a type error and a non-decreasing `Self`. The body is certified at every
rank. This is sound, since the arm cannot run, and a comment in
`Branching.v` says a dead arm need not typecheck.

The top-level judgment no longer implies that the whole body is well-scoped
or well-shaped. A finite `countAt ... r` likewise says nothing about arms
that first become live above r, as `typeFault` and `loopAboveZero` show.
The README says "a reachable type error still rejects the program" and does
not say that ill-scoped code in a permanently dead arm is accepted.

### 2. Precision depends on how an identity is written

With a fixed tuple, `q0 e` is the query at rank 0 for
`Then (Var 0) (TupleCases loose (AssertOne (Or (Lit (Num 7)) e)) (Var 0))`.

| `e`                                     | `q0 e`        |
| --------------------------------------- | ------------- |
| `Each`                                  | `Some single` |
| `LetIn Input Each`                      | `Some single` |
| `One Each`                              | `Some single` |
| `Or (Fail Number) Each`                 | `Some single` |
| `TupleCases (Number,many) Each (Var 0)` | `Some single` |
| `Then Input Each`                       | `None`        |
| `Then (One Input) Each`                 | `None`        |
| `LetIn Input (Then (Var 0) Each)`       | `None`        |
| `Then (All Each) Each`                  | `None`        |

The empty fact is a flag on the current input, not a gap on the value. It
survives everything except a change of input or a read through a local.
When the tuple is the changing input the gap carries it:
`indirect_direct r : countAt Tuple N1 [] indirect r = Some single`. Copying
through `All` loses it there too (`via_all`).

### 3. A true declaration tighter than the inferred interval is rejected

```coq
Definition known0 :=
  Then (Lit (Num 0)) (Cases (Number,optional) (Lit (Num 1)) (Fail Number)).
countAt Number N1 [] known0 0 = None
countAt Number (Number,optional) [] known0 0 = Some optional
run 1 known0 (Num 5) = ret (Num 1)
```

A literal has no gap, so both arms count as possible. `oneOrTwo` at rank 2
is still [0,2] against a true count of 1. This is not a regression. The
earlier checkers rejected both, and the conservativity theorems rule out a
case that was provable before and is not now.

### 4. Counts are unary naturals

For `oneOrTwo` the inferred upper bound doubles with each rank:
`countAt ... oneOrTwo 12 = Some (B 0 (Some 2048))`. `countAt` took 0.004 s
at rank 16, 0.07 s at 20 and 1.3 s at 24. A run at rank 50 was killed for
lack of memory. The table is linear; the cost is in the unary numeral.

### 5. Erasure is one-directional, as it must be

```coq
countAt Number (Number,zero) [] (erase (AssertOne (Fail Number))) 0 = Some zero
countAt Number (Number,zero) [] (AssertOne (Fail Number)) 0 = None
```

The response says so. The README row "Removing all assertions preserves the
exact reported interval and universal verification" does not.

### 6. Wording

- Response: "Termination.v and the count checker share the same test for
  which case arms can run." They share the definition `onPath`. The
  termination judgment `total` does not use it and still demands descent in
  every arm.
- Response: "Here is the entire proof". True for constant curves.
  `even_count` needed a three-way split and a rewrite, and the candidate
  curve is supplied by hand each time. The response concedes this.
- Response: "The caller receives the inferred interval." True, and always
  within the declaration. The inferred interval can still be looser than
  the truth (finding 3).

## The direction

- **Four layers.** The experiment now holds `accepts`, the raw curve, the
  refined `row`/`verifyThrough`/`Certified`, and `countAt`/`AllRanks`. Two
  judgments suffice: `accepts` with `productive` for streams, and
  `countAt`/`AllRanks` for terminating definitions. `total_allRanks` and
  `checkedCount_preserved` prove the others are subsumed. `Refinement.v`,
  `RefinementChecks.v` and the older interface can be deleted, with the raw
  curve kept as an internal lemma for `path_analysis`. The conservativity
  proofs have done their job.
- **`curve_induction`** turns the universal level into guess and check,
  which is the right form. For curves that are constant, or change only at
  case boundaries, the check is a finite computation. A checker could try
  the declared interval as the constant candidate and decide `AllRanks` for
  that class with no proof from the user. This was not formalised.
- **The empty-arm flag is a patch.** Finding 2 shows the need underneath.
  Facts about a value, such as rank zero or an exact rank, should attach to
  the value's gap and travel through locals and identities, with a small
  absolute-rank component beside the relative gap. That would give literals
  a rank and cover finding 3.
- **Dead arms.** Run the ordinary scope and shape check on the whole body
  once, independent of rank, and keep branch sensitivity for counts and
  descent. That restores "accepted implies well-scoped" at no cost to the
  examples.
- **Next step.** The language has not changed since the model at `fb82d20`.
  The last three steps repaired the count checker on programs with one
  changing argument, and further precision there has diminishing returns.
  The pair shape, with `splits` returning a real pair and a consumer written
  in the language, is the first change that would test the stated question
  of bidirectional information flow.

## Still open from the earlier reviews

- No tuple filter for an `Any` input.
- `productive` does not model `One` cutting demand or a map over a recursive
  stream.
- Size facts are lost at joins with `Fail` and through `All`.
- Literal, fixed-argument and output sizes are untracked.
- One definition, one changing argument, no pair shape.
- Lower bounds under plain `accepts` are self-justifying, by design.
- There is no automatic procedure for all ranks.
- No differential test against the Machine.

## Not checked

- The funl Machine was not run.
- The proofs in `BranchCompatibility.v` were checked by Coq. Only their
  statements were read.
- The proposals under "The direction" are not formalised.

## Appendix: checks

After building the sixteen modules, `coqc -Q . "" Review6.v` on the
following.

```coq
Require Import Core Erasure Termination Productivity Checks Tuples SizeChecks Splits
  Refinement RefinementChecks Branching BranchCompatibility BranchChecks.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
Definition N1 := oneNumber.

(* ---- 1. an arm that is dead at every rank is never looked at ---- *)
Definition garbage :=
  TupleCases N1 (TupleCases N1 (Lit (Num 7))
    (Then (Var 99) (Cases (Tuple, B 5 (Some 2)) (Then Inc Self) Each))) (Var 0).
Theorem garbage_all r : countAt Tuple N1 [] garbage r = Some single.
Proof. apply (curve_induction _ _ _ _ (fun _ => single)). intros [|n]; reflexivity. Qed.
Example garbage_old :
  accepts Tuple N1 garbage = false /\ wellFormed garbage = false /\
  descends (compileSizes [] garbage) = false /\ inferCounts Tuple N1 [] garbage = None.
Proof. repeat split; reflexivity. Qed.

(* ---- 2. erasure is one-directional ---- *)
Example erase_one_way :
  countAt Number (Number,zero) [] (erase (AssertOne (Fail Number))) 0 = Some zero /\
  countAt Number (Number,zero) [] (AssertOne (Fail Number)) 0 = None /\
  countAt Number oneNumber [] (AssertOne (Fail Number)) 0 = None.
Proof. repeat split; reflexivity. Qed.
(* streams: no count, before or after erasure *)
Example stream_none : countAt Number (Number,many) [] fromHere 0 = None
  /\ productive Number (Number,many) (erase fromHere) = true.
Proof. split; reflexivity. Qed.

(* ---- 3. a true, tighter declaration than the inferred interval is rejected ---- *)
Definition known0 := Then (Lit (Num 0)) (Cases (Number,optional) (Lit (Num 1)) (Fail Number)).
Example tighter_rejected :
  countAt Number N1 [] known0 0 = None /\
  countAt Number (Number,optional) [] known0 0 = Some optional /\
  accepts Number N1 known0 = false /\ run 1 known0 (Num 5) = ret (Num 1).
Proof. repeat split; reflexivity. Qed.
Example either_still_loose :
  countAt Tuple (Tuple,many) [] oneOrTwo 2 = Some (B 0 (Some 2)) /\
  run 3 oneOrTwo (Tup [1;2]) = ret (Tup []).
Proof. split; reflexivity. Qed.

(* ---- 4. identity-like rewrites of Each in the empty arm, fixed tuple ---- *)
Definition armWith e := Then (Var 0) (TupleCases loose (AssertOne (Or (Lit (Num 7)) e)) (Var 0)).
Definition q0 e := countAt Number N1 [Tuple] (armWith e) 0.
Example rewrites :
  q0 Each = Some single /\
  q0 (LetIn Input Each) = Some single /\
  q0 (One Each) = Some single /\
  q0 (Or (Fail Number) Each) = Some single /\
  q0 (TupleCases (Number,many) Each (Var 0)) = Some single /\
  q0 (Then Input Each) = None /\
  q0 (Then (One Input) Each) = None /\
  q0 (LetIn Input (Then (Var 0) Each)) = None /\
  q0 (Then (All Each) Each) = None.
Proof. repeat split; reflexivity. Qed.
(* with the tuple as the changing input the gap survives the identity *)
Definition indirect := TupleCases loose
  (AssertOne (Or (Lit (Num 7)) (Then Input Each))) (Var 0).
Theorem indirect_direct r : countAt Tuple N1 [] indirect r = Some single.
Proof. apply (curve_induction _ _ _ _ (fun _ => single)). intros [|n]; reflexivity. Qed.
Example via_all : countAt Tuple N1 []
  (TupleCases loose (AssertOne (Or (Lit (Num 7)) (Then (All Each) Each))) (Var 0)) 0 = None.
Proof. reflexivity. Qed.

(* ---- 5. curve_induction on other bodies ---- *)
Theorem even_count r : countAt Tuple (Tuple,optional) [] evenLength r =
  Some (if Nat.even r then single else zero).
Proof.
  apply (curve_induction _ _ _ _ (fun n => if Nat.even n then single else zero)).
  intros [|[|n]]; try reflexivity. cbn. rewrite Nat.sub_0_r. destruct (Nat.even n); reflexivity.
Qed.
Theorem sum_count r : countAt Number N1 [] sumTo r = Some single.
Proof. apply (curve_induction _ _ _ _ (fun _ => single)). intros [|n]; reflexivity. Qed.
Theorem reverse_count r : countAt Tuple oneTuple [] reverseBody r = Some single.
Proof. apply (curve_induction _ _ _ _ (fun _ => single)). intros [|n]; reflexivity. Qed.
Theorem dropZeros_count r : countAt Tuple oneTuple [] dropZeros r = Some single.
Proof. apply (curve_induction _ _ _ _ (fun _ => single)). intros [|n]; reflexivity. Qed.

(* ---- 6. the result always lies within the declaration ---- *)
Lemma within d q ctx body r b : countAt d q ctx body r = Some b -> subcount b (snd q) = true.
Proof.
  unfold countAt, checkRank. destruct (build d q ctx body r); try discriminate.
  destruct (_ && valid q); try discriminate.
  destruct (inspect _ _ _ _ _ _ _ _ _ _) as [[u a]|]; try discriminate.
  destruct (fits (u,a) q) eqn:F; try discriminate. intro E. inversion E; subst.
  unfold fits in F. apply andb_true_iff in F. destruct q; tauto.
Qed.
```
