# Twelfth review, of the model at ecb5a76

A check of [REVIEW-11-RESPONSE.md](REVIEW-11-RESPONSE.md), of the new
modules [LinearKeys.v](LinearKeys.v), [Feasibility.v](Feasibility.v) and
[Review11Checks.v](Review11Checks.v), and of the changes to
[CallPaths.v](CallPaths.v) and [SharedWorlds.v](SharedWorlds.v). The
language is still held fixed. The question is unchanged: is the core
sound, and do expressions that run identically get the same verdict?
[REVIEW.md](REVIEW.md) to [REVIEW-11.md](REVIEW-11.md) cover the earlier
models.

Every Coq claim below that is not already in the model is a `Lemma`,
`Theorem` or `Example` in the appendix, compiled against the thirty-nine
model modules. In the appendix `V e` is the abbreviation of
`Review11Checks.v` for `verify` at key 0 with the optional contract.

## Verified

- The thirty-nine modules and the appendices of REVIEW-8, REVIEW-9 and
  REVIEW-10 compile under Coq 8.16.1. `coqchk -silent` passes on each. All
  289 `Print Assumptions` report `Closed under the global context`: 269 in
  the modules and 20 in the appendices. There is no `Admitted` and no
  axiom.
- The modules also compile under Coq 8.18.0. The appendix below was
  compiled under 8.18.0 only.
- **The appendix of REVIEW-11 no longer compiles, as intended.** It
  asserted `None` for bodies that are now proved. `r11_flips` records the
  change: seven `None` results of REVIEW-11 and the response's `sumGuard`
  are now `Some true`, the two bodies with an opaque step are still `None`,
  and `bad` is still `Some false`. No definite result was lost.

## What holds

- **The normalisation is sound.** The refined plan in a world `w` is the
  raw plan in the world `restrict w` (`view_refine`). A concrete world is
  left unchanged (`concrete_fixed`). So no world that an input and a
  function can produce is removed, and `decision_open` has no new
  hypothesis. A key with a negative constant is read back with truncated
  predecessors, and `normalize_correct` proves that the reading denotes the
  right number.
- **No verdict is lost.** `preserves_decisions`: a definite verdict of the
  raw plan is the verdict of the refined plan, for any suite.
- **The laws are theorems about the checker that runs.** `same` is still
  stated on the raw compilation, and `decision_same` is proved again for
  the refined program. `laws_for_decideOpen` instantiates it: the right
  unit, the unit of `Or` and `LetIn e (Var 0)` preserve `decideOpen` in
  any context.
- **Unknown has a stated cause.** `covered_unknown` is an equivalence for
  any suite: on a covered body the result is `None` exactly when some
  possible path fails and no trial of the suite fails. `feasibility_gap`
  and `missed_trial` split that into the two cases.
- **The theorems of REVIEW-11 are in the model**, proved for the refined
  program: `covered_same_witness`, `covered_refutation_coherent`,
  `suites_agree`. On covered bodies with equal open runs the only possible
  disagreement is still `Some true` against `None`.
- **More unifies than the response lists.** `f(x)` and `f(0)` in the zero
  arm, `f(p + 1)` and `f(x)` in the positive arm, a returned number tested
  for zero and then used as a key, a repeated case on one returned number,
  and `2x = 1` (`unified`).

## Findings

### 1. The author's question: yes

The response asks: "Can a small example force inconsistent answers across
several calls even when each arithmetic test in isolation is feasible?"

Take the arm where `x = 1`. Let `y = f(x)`, keep it if it is a number, and
take the arm where `y = 1`. Then call `f` again and increment the answer.

```coq
E  := ... (Then (Var 0) (Then Self Inc))    (* call on y *)
E' := ... (Then (Var 1) (Then Self Inc))    (* call on x *)

decideOpen E  = None
decideOpen E' = Some true
```

On this path `y` and `x` are both 1. The call on `x` was already seen to
return a number. The checker still lets the call on `y` return a tuple.
Each test is feasible, and so is the path. Both bodies are covered and
their open runs are equal (`calls_disagree_on_equal_numbers`).

A simpler form has the same cause. In the arm where `x = 1`, a call on
`x` and a call on the literal 1 are different keys
(`known_one_not_constant`).

### 2. A learned equation is not used

After the arm `x = 1`, the test `2x - 2 = 0` may be answered "no". The
body calls nothing, it is covered, and `verify` proves it
(`fact_not_propagated`).

Findings 1 and 2 share a cause. The fact "this atom is zero" is
substituted into later keys. The fact "this sum equals this constant" is
kept as one answered question and is not substituted.

### 3. Divisibility beyond parity

The response gives `2x = 3` as the limit of the arithmetic. `3x = 4` is
treated as possible in the same way. `verify` proves the body
(`divisibility`).

### 4. The feasibility theorems are a specification

`feasibleSafe` quantifies over every trial. No function computes it.
`feasible_exact` shows that on covered bodies it is equivalent to the open
contract, and `feasible_coherent` follows. These theorems state the target
exactly. They decide nothing, and the response says that deciding
feasibility remains open.

### 5. `no_fallback` is narrower than its gloss

The theorem quantifies over every selector `d` that approves what `verify`
approves on covered bodies and returns `None` when both checkers do. It
concludes that `d` is not invariant under the right unit. The witness is
`parityCross`.

The second hypothesis excludes any selector that reasons beyond the two
checkers. So the theorem shows that a choice between the two, made once
per body, is not coherent. It does not bear on a checker that uses the
reasoning of `verify` inside the plan. The response's sentence "A unified
checker would have to recover additional proofs or give up some of those
approvals" is true, and the first option is open.

### 6. Call-free bodies are already decided by finitely many inputs

`call_free_decided` (not in the model): for every contract `q` and every
body `e` that demands no call, `sweep q e` is definite and is `true`
exactly when the obligation holds.

`sweep` runs one input per class up to the budget of
[Symbolic.v](Symbolic.v). The parity body has budget 4 and the body for
`3x = 4` has budget 5. Both pass `sweep`, and so does the body of finding 2. `decideOpen` returns `None` for all three (`representatives_suffice`).

So a complete method for the arithmetic of this language exists in the
model. It is in the other checker.

### 7. Cost

Measured here with `vm_compute` under Coq 8.18.0, single runs. "Raw" is
the plan before normalisation, on the same commit.

| Body                                  | Raw    | Normalised |
| ------------------------------------- | ------ | ---------- |
| 100 nested cases on the input         |        | 1.7 s      |
| 200 nested cases on the input         | 0.32 s | 23 s       |
| Chain of 9 calls on returned numbers  | 1.9 s  | 6.1 s      |
| 10 distinct literal keys under `One`  |        | 2.4 s      |
| Sum of 200 copies of `x`, then a case |        | 0.009 s    |

The numbers of leaves are unchanged. The nested cases are the new cost.
The likely reason is that each predecessor normalises its key again from
the start. That reason was not confirmed.

## The direction

### The guarantee that is true today

For a numeric input, no fixed arguments, and the contract "at most one
answer of either kind":

1. **Proved** means that every legal implementation of the calls makes the
   body meet the contract, and so the closed definition is safe at every
   depth (`decision_open`, `decision_closed`).
2. **Refuted** comes with a legal call and an input that violate the
   contract (`replay`).
3. Two definite answers never disagree, between suites or with `verify`
   (`suites_agree`, `agrees_with_verify`).
4. The units, associativity, distribution over a choice of producers, the
   laws of `One` and `AssertOne`, and `LetIn e (Var 0)` preserve the
   verdict in any context (`verdict_in_context`).
5. On a covered body, **unknown** means exactly that a path consistent
   with the checker's arithmetic fails and no trial of the suite fails
   (`covered_unknown`).
6. On covered bodies, equal open runs never give proved against refuted,
   and a refutation transfers (`covered_refutation_coherent`).

Items 4 to 6 are a coherence guarantee of the kind the project set out to
find. Findings 1 to 3 are instances of item 5.

### What is missing before it is one theorem about one entry point

- **A contract parameter.** `decideOpen` checks one contract. The count
  contracts that the project began with cannot be stated to it. This is
  the largest gap between the coherent checker and the goal.
- **One statement.** Items 1 to 6 as a single theorem about that entry
  point, with the scope written in it.
- **The relation to `verify`.** Either a proof that the entry point
  subsumes `accepts` on covered bodies, or a sentence that `verify`
  remains for the interfaces not covered.

### On more arithmetic

Adding parity, then divisibility, then a linear solver, one at a time,
would repeat the pattern of the early rounds. Finding 6 shows the
alternative. The language has increment, addition and predecessor, and for
such bodies finitely many representative inputs decide everything. Two
choices follow.

- **Use the representatives inside the plan.** A possible path whose
  arithmetic answers are given by no representative input is infeasible.
  This is complete on call-free bodies by finding 6. With calls, each
  returned number is one more unknown natural, and two keys in the open
  class may or may not be equal. A bounded-model argument may cover that.
  It is not proved, and finding 1 is the test case.
- **Stop at laws and a named source of unknown.** Items 4 to 6 hold now.
  The remaining cases of proved against unknown are documented instances
  of one stated cause.

The second choice is an honest place to stop for the arithmetic. The
contract parameter is needed in either case.

These are proposals. None is formalised here.

## Still open from the earlier reviews

- Tuple inspection is opaque to `decideOpen` (`opaque_collision`,
  `firstElement`, `hidden`), and there is no tuple filter for an `Any`
  input.
- Other domains and fixed arguments are outside `decideOpen`.
- Progress has several partial judgments and no single one.
- Counts: the `via` leak and the fallback on `doublingU` remain.
- Size facts are lost through `All`. Fixed-argument and output sizes are
  untracked.
- Lower bounds under plain `accepts` are self-justifying, by design.
- The checkers disagree on dead code.
- No differential test against the Machine.

## Not checked

- The funl Machine was not run.
- That the representatives extend to bodies with calls.
- That every remaining pair of covered bodies with equal runs and
  verdicts `Some true` and `None` is an unsubstituted equation or a
  divisibility fact.
- That no body changes coverage under the refinement. None was found.
- The cause and the growth rate of the cost of nested cases. Two points
  were measured.
- The timings are single runs on one machine.

## Appendix: checks

After building the thirty-nine modules, `coqc -Q . "" Review12.v` on the
following.

```coq
Require Import Core Relational Review8Checks Symbolic Safety Review9Checks CallPaths SharedWorlds
  PathLaws Review10Checks Feasibility Review11Checks.
From Coq Require Import List Arith Bool Lia NArith.
Import ListNotations.

Definition N := Fail Number.
Definition s := signature.

(* ---- 0. REVIEW-11 items against this commit: what flipped. ---- *)
Example r11_flips :
  decideOpen e1 = Some true /\ decideOpen e2 = Some true /\
  decideOpen (gk Inc plusOneB) = Some true /\ decideOpen (gk plusTwoA plusTwoB) = Some true /\
  decideOpen (gk twiceInput rebuiltSum) = Some true /\
  decideOpen (gk (Then Inc (Then Self FilterNum)) (Then plusOneB (Then Self FilterNum))) = Some true /\
  decideOpen sumGuard = Some true /\
  (* unchanged *)
  decideOpen firstElement = None /\ decideOpen hidden = None /\ decideOpen bad = Some false.
Proof. vm_compute. repeat split. Qed.

(* ---- 1c. The contextual laws are theorems about the checker run. ---- *)
Theorem laws_for_decideOpen c e : context c ->
  decideOpen (c (Then e Input)) = decideOpen (c e) /\
  decideOpen (c (Or e (Fail Number))) = decideOpen (c e) /\
  decideOpen (c (LetIn e (Var 0))) = decideOpen (c e).
Proof.
  intro C. destruct (path_units e Number) as [_ [R [O [_ [Lt _]]]]].
  split; [|split]; apply verdict_in_context; assumption.
Qed.

(* ---- 3b. Next gaps on covered bodies, each with equal open runs. ---- *)
Definition oneArm body := LetIn Input (Cases s N (Cases s body N)).

(* (i) In the arm x = 1, a call on x and a call on the literal 1. *)
Definition A  := oneArm (LetIn (Then (Var 0) (Then Self FilterNum)) (Then (Lit (Num 1)) (Then Self Inc))).
Definition A' := oneArm (LetIn (Then (Var 0) (Then Self FilterNum)) (Then (Var 1) (Then Self Inc))).
Theorem known_one_not_constant :
  sameOpenRuns A A' /\ covered A = true /\ covered A' = true /\
  decideOpen A = None /\ decideOpen A' = Some true /\ V A = None.
Proof.
  split; [|vm_compute; repeat split].
  intros call n L. destruct n as [|[|n]]; reflexivity.
Qed.

(* (ii) The fact x = 1 does not reach a later test on 2x - 2. *)
Definition T1 last :=
  oneArm (Then (Var 0) (Then twiceInput (Cases s bad (Cases s bad (Cases s Input last))))).
Theorem fact_not_propagated :
  sameOpenRuns (T1 bad) (T1 Input) /\ covered (T1 bad) = true /\ callFree (T1 bad) = true /\
  decideOpen (T1 bad) = None /\ decideOpen (T1 Input) = Some true /\ V (T1 bad) = Some true.
Proof.
  split; [|vm_compute; repeat split].
  intros call n L. destruct n as [|[|n]]; reflexivity.
Qed.

(* (iii) The author's question. x = 1, y = f(x) is a number and y = 1.
   Each test is feasible and so is the path. A call on y is then a call
   on x, already seen to return a number; the abstract world may still
   answer it with a tuple. *)
Definition yArm inner :=
  Then (Var 0) (Then Self (Then FilterNum (LetIn Input (Cases s N (Cases s inner N))))).
Definition E  := oneArm (yArm (Then (Var 0) (Then Self Inc))).
Definition E' := oneArm (yArm (Then (Var 1) (Then Self Inc))).
Theorem calls_disagree_on_equal_numbers :
  sameOpenRuns E E' /\ covered E = true /\ covered E' = true /\
  decideOpen E = None /\ decideOpen E' = Some true /\ V E = None.
Proof.
  split; [|vm_compute; repeat split].
  intros call n L. pose proof (L (Num 1) I) as M.
  destruct n as [|[|n]]; try reflexivity.
  unfold E, E', oneArm, yArm, s, N. simpl.
  destruct (call (Num 1)) as [| | |[[|[|m]]|xs] [| | |v r]] eqn:C; simpl; rewrite ?C; try reflexivity;
    exfalso; unfold meets, signature, good, counted, optional in M; simpl in M; lia.
Qed.

(* (iv) Divisibility beyond parity: 3x = 4. *)
Definition triple := LetIn Input (Then twiceInput (AddVar 0)).
Definition atFour a :=
  Then triple (Cases s Input (Cases s Input (Cases s Input (Cases s Input (Cases s a Input))))).
Theorem divisibility :
  sameOpenRuns (atFour bad) (atFour Input) /\ covered (atFour bad) = true /\
  decideOpen (atFour bad) = None /\ decideOpen (atFour Input) = Some true /\ V (atFour bad) = Some true.
Proof.
  split; [|vm_compute; repeat split].
  intros call n L. cbn [atFour triple twiceInput evalIn addLocal nth_error ret bind append].
  destruct (n+n+n) as [|[|[|[|[|k]]]]] eqn:Q; try reflexivity; lia.
Qed.

(* What does unify. *)
Definition Z := LetIn Input (Cases s (LetIn (Then (Var 0) (Then Self FilterNum)) (Then (Lit (Num 0)) (Then Self Inc))) N).
Definition P := LetIn Input (Cases s N (LetIn (Then (Var 0) (Then Self FilterNum)) (Then Inc (Then Self Inc)))).
Definition Y0 := Then Self (Then FilterNum (LetIn Input
  (Cases s (LetIn (Then (Lit (Num 0)) (Then Self FilterNum)) (Then (Var 1) (Then Self Inc))) N))).
Definition Y2 := LetIn Input (LetIn (Then Self FilterNum) (Then (Var 0)
  (Cases s (Then (Var 1) (Then Self (Then FilterNum (Cases s Input bad)))) Input))).
Example unified :
  decideOpen Z = Some true /\ decideOpen P = Some true /\ decideOpen Y0 = Some true /\
  decideOpen Y2 = Some true /\ decideOpen (Then twiceInput (Cases s Input (Cases s bad Input))) = Some true.
Proof. vm_compute. repeat split. Qed.

(* ---- 4. Call-free bodies are decided exactly by finitely many
   concrete inputs (the Symbolic.v budget), where the symbolic worlds
   are not: parity, divisibility and the propagated fact all fall. ---- *)
Theorem call_free_decided q e : callFree e = true ->
  exists b, sweep q e = Some b /\ (b = true <-> obligation q e).
Proof.
  intro F. destruct (sweep q e) as [b|] eqn:E.
  - exists b. split; [reflexivity|]. pose proof (sweep_evidence q e) as H. rewrite E in H.
    destruct b; [tauto|]. split; [discriminate|].
    intro U. exfalso. exact (counter_fails _ _ H U).
  - destruct (sweep_unknown _ _ E) as [n [_ T]].
    pose proof (free_finished e F [] (Num n)) as G. apply terminal_spec in G.
    unfold prefix in T. congruence.
Qed.
Example representatives_suffice :
  callFree (atThree bad) = true /\ budget (atThree bad) = 4 /\ sweep s (atThree bad) = Some true /\
  callFree (atFour bad) = true /\ budget (atFour bad) = 5 /\ sweep s (atFour bad) = Some true /\
  sweep s (T1 bad) = Some true /\
  decideOpen (atThree bad) = None /\ decideOpen (atFour bad) = None /\ decideOpen (T1 bad) = None.
Proof. vm_compute. repeat split. Qed.

Print Assumptions laws_for_decideOpen.
Print Assumptions known_one_not_constant.
Print Assumptions fact_not_propagated.
Print Assumptions calls_disagree_on_equal_numbers.
Print Assumptions divisibility.
Print Assumptions call_free_decided.
```
