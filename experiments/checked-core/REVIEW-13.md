# Thirteenth review, of the model at 325d090

A check of [REVIEW-12-RESPONSE.md](REVIEW-12-RESPONSE.md), of the new
modules [ContractPaths.v](ContractPaths.v),
[ContractCheck.v](ContractCheck.v), [ContractLaws.v](ContractLaws.v) and
[Review12Checks.v](Review12Checks.v), and of the changes to five earlier
modules. The language is still held fixed. The question is unchanged: is
the core sound, and do expressions that run identically get the same
verdict? [REVIEW.md](REVIEW.md) to [REVIEW-12.md](REVIEW-12.md) cover the
earlier models.

Every Coq claim below that is not already in the model is a `Lemma`,
`Theorem` or `Example` in the appendix, compiled against the forty-three
model modules. In the appendix `s` and `V` are the abbreviations of the
model's check files for the optional contract and for `verify` at key 0.

## Verified

- The forty-three modules and the appendices of REVIEW-8, REVIEW-9,
  REVIEW-10 and REVIEW-12 compile under Coq 8.16.1. `coqchk -silent` passes
  on each. All 339 `Print Assumptions` report `Closed under the global
  context`: 313 in the modules and 26 in the appendices. There is no
  `Admitted` and no axiom.
- The appendix of REVIEW-12 compiles unchanged. It asserts results of
  `decideOpen`, and `decideOpen` is unchanged. The appendix of REVIEW-11
  fails as it did at the last commit, for the reason given in REVIEW-12.
- The modules also compile under Coq 8.18.0. The appendix below was
  compiled under 8.18.0 only.

## What holds

- **The contract parameter exists.** `checkContract q e` takes any output
  shape and count interval of the core, for a numeric input with no fixed
  arguments. This was the largest gap named in REVIEW-12.
- **The guarantee is one theorem.** `contract_guarantees q e` proves a
  record of eleven fields for every contract and body. Each field is as
  strong as the response says.

  | Field                          | Content                                                                                       |
  | ------------------------------ | --------------------------------------------------------------------------------------------- |
  | `definite_exact`               | A definite answer is `true` exactly when the open obligation holds.                           |
  | `every_depth`                  | Proved gives the contract at every unfolding depth.                                           |
  | `replayable`, `evidence_valid` | Refuted exactly when `explainContract` returns a test, and every returned test fails.         |
  | `runs_consistent`              | Equal open runs, both definite, any second suite: the same answer.                            |
  | `verify_consistent`            | Agreement with `verify` when both are definite.                                               |
  | `contextual_laws`              | Each of the thirteen equations of `law`, in any context, gives the same result.               |
  | `unknown_exact`                | `None` exactly when the sweep is inconclusive, some world is not approved, and no test fails. |
  | `covered_exact`                | On a covered body, "not approved" becomes "fails".                                            |
  | `refutation_invariant`         | Equal open runs: a refutation transfers. There is no coverage hypothesis.                     |
  | `independent_decided`          | A body that demands no call is decided, exactly.                                              |

- **The laws cover the whole procedure.** `checkContract` runs a sweep,
  then the symbolic plan, then the tests. `contextual_laws` is about the
  result of all three. The thirteen equations are the units of `Then` and
  `Or`, `LetIn a (Var 0)`, `Then (Fail t) a`, both associativities,
  distribution over a choice of producers, `One (One a)`, `One (Or a a)`,
  `AssertOne (AssertOne a)` and `One (AssertOne a)`.
- **No unsoundness was found.** Probes on counts and on later answers
  match the evaluator (`count_probes`). One refutation was replayed by
  hand (`all_faults`). The reader never treats an unseen tail as
  exhaustion. With a cap it stops after the cap, which a legal call cannot
  exceed. Without a cap it leaves a hole.
- **An accepted body is never refuted** (`accepted_never_refuted`, not in
  the model).
- **The three call-free gaps of REVIEW-12 are closed**, and so are
  `firstElement` and `hidden`. `syntactic_gate` shows why the response
  did not gate the sweep on the absence of `Self`. That is the right
  call: a syntactic gate would have been one more recogniser.

### The author's question

The response asks whether keys by position bring a new incoherence: "Can
two bodies with identical open runs disagree on approval solely because
one reads a later answer through a repeated call, even when the argument
keys already agree and both plans are covered?"

None was found. A question is keyed by position and normalised argument,
and an answer is remembered along the path, so a repeated call sees the
same reply at every position. `positions_shared` is a body that takes the
first numeric answer twice, and reaches position 1 when position 0 is a
tuple. It is proved and covered. `slots_are_distinct` concerns position 0
against position 1 of one reply, which may differ. This is an argument
from the code and from examples. It is not a theorem.

## Findings

### 1. `Self` is unknown under an unbounded contract

```coq
checkContract (Number, many)     Self = None
checkContract (Number, B 1 None) Self = None
checkContract (Any, many)        Self = None
```

The same holds for `Or Self Self`, `Or Input Self`, `Then Self Input` and
`Or Self (Fail Number)` under these three contracts, and for
`Then Self Inc` and `Then Self Self` under `(Number, many)`. `accepts`
passes every one (`unbounded_regression`).

The response states the cause. The reader exposes `minimum + 1` positions
of a reply and leaves a hole after them. A hole in the output is unknown.
So no body that passes a whole unbounded reply through can be proved.
With a cap the same bodies are decided (`bounded_ok`).

This is the finding that matters most. `(Number, many)` is the contract
of an ordinary search, and `Self` is the simplest body there is. A
checker that returns unknown here cannot be the entry point, and
`accepts` cannot be retired.

### 2. A congruence for the thirteen laws, not for equal runs

`atThree bad` and `atThree Input` are the parity bodies of the last
response. They have equal open runs and equal stopped runs. Both are
proved, by the sweep. Put each in front of a call:

```coq
afterwards e := Then e Self

checkContract s (afterwards (atThree bad))   = None
checkContract s (afterwards (atThree Input)) = Some true
```

Both bodies are covered, and `verify` proves the first
(`stage_boundary`).

The sweep knows that `2x` is never 3. The plan does not. A context that
demands a call makes the sweep inconclusive, the plan takes over, and
the fact is lost. This is the structure that REVIEW-10 described: two
methods joined in sequence. It is now confined to pairs outside the
thirteen laws, because each stage is separately invariant under a
relation that the laws satisfy.

So "coherent" has a precise meaning for this checker. The thirteen laws
hold in every context, and equal open runs never give opposite definite
answers. Equal open runs can still give proved against unknown.

### 3. No inclusion over `accepts`

The response claims agreement on definite answers and no inclusion.
Finding 1 shows that inclusion fails for unbounded contracts. For capped
contracts no accepted body was found that `checkContract` leaves unknown,
and there is no theorem.

### 4. The two pairs of REVIEW-12 remain

`A` against `A'` and `E` against `E'` are still unknown against proved
(`scope_limits`, in the model). The response records them.

### 5. Cost

Measured here with `vm_compute` under Coq 8.18.0, single runs.

| Body and contract                                  | Time    |
| -------------------------------------------------- | ------- |
| 100 nested cases alone (the sweep decides)         | 0.005 s |
| 100 nested cases, then `Self`                      | 2.4 s   |
| 200 nested cases, then `Self`                      | 24 s    |
| Chain of 9 calls on returned numbers               | 6.9 s   |
| `Then Self Inc`, exactly 8 answers                 | 0.001 s |
| `Then Self FilterNum`, any shape, up to 10         | 0.14 s  |
| `One (Then Self (Then Inc Self))`, up to 3 answers | 0.06 s  |
| The same, up to 4                                  | 1.0 s   |
| The same, up to 5                                  | 21 s    |

The last three rows are new. Two calls where the second depends on the
first grow by a factor of about twenty for each unit of the cap. Each
position of the first reply is a new argument with its own positions.
`accepts` answers the same question at a cap of 6 at once.

## Where the core stands

### Guaranteed, for a numeric input and no fixed arguments

1. A definite answer is exact, and proved means safe at every depth.
2. A refutation comes with a test that fails.
3. Bodies with equal open runs never get opposite definite answers, and
   a refutation transfers between them.
4. Thirteen laws preserve all three verdicts in every context.
5. A body that demands no call is always decided.

### The sources of unknown

1. A tuple step that the plan cannot see through.
2. A reply longer than `minimum + 1` answers, which includes bare `Self`
   under an unbounded contract (finding 1).
3. Call arguments that are equal only because of an earlier test (the
   pairs of REVIEW-12).
4. Arithmetic that the plan lacks, once a call is demanded (finding 2).
5. A suite that misses a real counterexample.

### Outside the entry point

Tuple inputs, fixed arguments, progress and termination, and exact
counts.

### Judgment

For contracts with a cap, this is a defensible core: sound, with a
stated and proved meaning of coherence, and with unknown traced to named
sources. For unbounded contracts it is not yet that, because of finding 1.

### Steps, in order

1. **For the foundation: the unbounded tail.** The reader needs an
   element that stands for "any further answers of the contract's shape",
   which an unbounded output contract can absorb. `Self` under `many`
   should then be proved. This is a proposal and is not built.
2. **For the foundation: the relation to `accepts`.** Either an inclusion
   theorem, or the entry point "`accepts`, then `checkContract`" with a
   theorem about what that keeps. REVIEW-10 and finding 2 show the risk
   of the second form: a sequence of methods is invariant only under what
   every stage respects. `accepts` is not invariant under the thirteen
   laws: it rejects `merged` and accepts `separate` at `oneNumber`, which
   are the two sides of the distribution law (REVIEW-8). So the first form
   is the safe one.
3. **For precision, and optional.** Sources 3 and 4. Both are facts of
   arithmetic that the plan does not carry. They can be documented and
   left.

The cost in finding 5 needs a decision too. A cap of 5 on two dependent
calls is not a large program.

## Still open from the earlier reviews

- Progress has several partial judgments and no single one.
- Counts: the `via` leak and the fallback on `doublingU` remain.
- Size facts are lost through `All`. Fixed-argument and output sizes are
  untracked.
- Lower bounds under plain `accepts` are self-justifying, by design.
- The checkers disagree on dead code.
- No differential test against the Machine.

## Not checked

- The funl Machine was not run.
- That no body's verdict can depend on a later position across repeated
  calls. See "The author's question".
- That `accepts Number q e = true` implies
  `checkContract q e = Some true` for every capped `q`.
- The growth rate of the cost in the cap. Three points were measured.
- The timings are single runs on one machine.

## Appendix: checks

After building the forty-three modules, `coqc -Q . "" Review13.v` on the
following.

```coq
Require Import Core Relational Review8Checks Symbolic Safety Review9Checks CallPaths SharedWorlds
  PathLaws Review10Checks Feasibility Review11Checks ContractPaths ContractCheck ContractLaws Review12Checks.
From Coq Require Import List Arith Bool Lia NArith.
Import ListNotations.

(* ---- 1. The pipeline is a congruence for the 13 laws, not for equal
   open runs. The sweep's extra arithmetic does not survive a context
   that demands a call. ---- *)
Definition afterwards := fun e => Then e Self.
Theorem stage_boundary :
  allRunsEqual s (atThree bad) (atThree Input) /\
  (forall n, prefix (atThree bad) n = prefix (atThree Input) n) /\
  context afterwards /\
  checkContract s (atThree bad) = Some true /\ checkContract s (atThree Input) = Some true /\
  checkContract s (afterwards (atThree bad)) = None /\
  checkContract s (afterwards (atThree Input)) = Some true /\
  coveredFor s (afterwards (atThree bad)) = true /\
  V (afterwards (atThree bad)) = Some true.
Proof.
  assert (R : forall call n, evalIn call [] (atThree bad) (Num n) = evalIn call [] (atThree Input) (Num n)).
  { intros call n. cbn [atThree twiceInput evalIn addLocal nth_error ret bind append].
    destruct (n+n) as [|[|[|[|k]]]] eqn:Q; try reflexivity; lia. }
  split; [intros call n _; apply R|]. split; [intro n; apply R|].
  split; [unfold afterwards; repeat constructor|]. vm_compute. repeat split.
Qed.

(* ---- 4/5. Unbounded contracts: any body that passes a whole reply
   through is unknown, although the interval checker accepts it. ---- *)
Definition unbounded := [(Number,many); (Number, B 1 None); (Any,many)].
Definition passThrough := [Self; Or Self Self; Or Input Self; Then Self Input; Or Self (Fail Number)].
Example unbounded_regression :
  forallb (fun q => forallb (fun e =>
    match checkContract q e with None => accepts Number q e | _ => false end) passThrough) unbounded = true /\
  checkContract (Number,many) (Then Self Inc) = None /\ accepts Number (Number,many) (Then Self Inc) = true /\
  checkContract (Number,many) (Then Self Self) = None /\ accepts Number (Number,many) (Then Self Self) = true /\
  coveredFor (Number,many) Self = false.
Proof. vm_compute. repeat split. Qed.
(* With a finite cap the same bodies are decided. *)
Example bounded_ok :
  checkContract (Number,single) Self = Some true /\ checkContract (Number,optional) Self = Some true /\
  checkContract (Number, B 2 (Some 2)) Self = Some true /\
  checkContract (Number,single) (Or Self Self) = Some false /\
  checkContract (Number, B 0 (Some 3)) Self = Some true.
Proof. vm_compute. repeat split. Qed.
(* An accepted body is never refuted (not in the files). *)
Theorem accepted_never_refuted q e :
  accepts Number q e = true -> checkContract q e <> Some false.
Proof.
  intros A H.
  pose proof (agrees_verify q (examplesFor q) 0 e false true H
    (verify_includes 0 Number q [] e A)). discriminate.
Qed.

(* ---- 2. Soundness probes on counts and later answers. ---- *)
Example count_probes :
  checkContract (Number, B 2 (Some 2)) (Then Self Self) = Some false /\
  checkContract (Number, B 0 (Some 4)) (Then Self Self) = Some false /\
  checkContract (Number, single) (Then Self Self) = Some true /\
  checkContract (Tuple, single) (All Self) = Some false /\
  checkContract (Number, B 1 None) (One (Or Self (Lit (Num 0)))) = Some true /\
  checkContract (Number, B 1 None) (One Self) = Some true /\
  checkContract (Number, B 2 None) (One Self) = Some false /\
  checkContract (Number, B 3 (Some 3)) (Or (One Self) (Or (One Self) (One Self))) = Some true /\
  checkContract (Any, B 0 (Some 2)) (LetIn (All Self) (Then Self Inc)) = Some false.
Proof. vm_compute. repeat split. Qed.
(* The last refutation is genuine: All faults on a tuple answer. *)
Example all_faults :
  let call := fun _ : value => ret (Tup []) in
  legalFor (Any, B 0 (Some 2)) call /\
  evalIn call [] (LetIn (All Self) (Then Self Inc)) (Num 0) = Wrong.
Proof.
  split; [|reflexivity]. intros x _. unfold meets, good, counted; simpl. intuition lia.
Qed.

(* ---- 3. Positions: (argument, position) is shared across repeats. ---- *)
Definition firstNumber := One (Then Self FilterNum).
Example positions_shared :
  checkContract (Any, B 0 (Some 2)) (LetIn firstNumber (Then firstNumber Inc)) = Some true /\
  coveredFor (Any, B 0 (Some 2)) (LetIn firstNumber (Then firstNumber Inc)) = true.
Proof. vm_compute. repeat split. Qed.

Print Assumptions stage_boundary.
Print Assumptions accepted_never_refuted.
```
