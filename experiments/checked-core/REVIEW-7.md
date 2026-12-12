# Seventh review, of the model at 405c2cc

A check of [REVIEW-6-RESPONSE.md](REVIEW-6-RESPONSE.md) and
[Review6Checks.v](Review6Checks.v), and a first measurement of one
criterion: **expressions that run identically should get the same
verdict**. The language is held fixed on purpose. The aim is a core that
is sound and coherently precise before anything is added.
[REVIEW.md](REVIEW.md) to [REVIEW-6.md](REVIEW-6.md) cover the earlier
models.

Every Coq claim below is a `Lemma`, `Theorem` or `Example` in the appendix,
compiled against the sixteen model modules.

## Verified

- The sixteen modules and `Review6Checks.v` compile under Coq 8.16.1 and
  8.18.0. `coqchk -silent` passes on each. Every `Print Assumptions` reports
  `Closed under the global context`. There is no `Admitted` and no axiom.
- The appendix of REVIEW-6 still compiles against this commit.
- The commit changes no definition of the model. Its claims match their
  theorems: `scope_and_counts` (an unbound variable in an arm that never
  runs passes every count query), `once_run` and `once_report` (one answer
  at every rank, reported upper bound 2^r), `either_report`,
  `declared_guess_fails`, `exact_curve` and `constant_candidate`.

## The criterion

Six rounds found confusing rejections one example at a time. This round
states the target so that it can be proved or refuted.

1. Fix a list of laws that the evaluator satisfies.
2. For each law, prove that both sides run identically at every depth.
3. For each judgment, prove that both sides get the same verdict, or record
   the counterexample as a known limit.

The first part is done here for ten laws. Each holds for every
interpretation of `Self`, every environment and every input.

| Law                                                  | Theorem               |
| ---------------------------------------------------- | --------------------- |
| `Then Input e` runs as `e`                           | `then_left_unit`      |
| `Then e Input` runs as `e`                           | `then_right_unit`     |
| `Then (Then a b) c` runs as `Then a (Then b c)`      | `then_assoc`          |
| `Or e (Fail t)` runs as `e`                          | `or_right_unit`       |
| `Or (Fail t) e` runs as `e`                          | `or_left_unit`        |
| `Or (Or a b) c` runs as `Or a (Or b c)`              | `or_assoc`            |
| `Then (Or a b) c` runs as `Or (Then a c) (Then b c)` | `then_distributes`    |
| `One (One e)` runs as `One e`                        | `one_idempotent`      |
| `LetIn e (Var 0)` runs as `e`                        | `let_var`             |
| `LetIn Input (Then (Var 0) Self)` runs as `Self`     | `let_input_then_self` |

The last law is stated for `Self` because the body of a `LetIn` sees
shifted indices. The general form needs a substitution, which the model
does not define. Congruence, that equal parts give equal wholes, is not
proved. It is evident from the compositional evaluator.

## Measurement

Each site is one place in a program. The spellings at a site run
identically, by the laws above or by a checked run on sample inputs.

| Site                                             | Judgments                                   | Spellings | Differ |
| ------------------------------------------------ | ------------------------------------------- | --------: | -----: |
| A. The recursive call of a structural definition | `accepts`, `total`, `productive`, `countAt` |        16 |      1 |
| B. The body of a stream after its guard          | `accepts`, `productive`                     |         8 |      1 |
| G. The guard of a stream                         | `accepts`, `productive`                     |         8 |      7 |
| C. Filter a number, then emit it twice           | `accepts`, `countAt`                        |         9 |      0 |

The measurement is a sample. It refutes coherence where a row differs and
proves nothing where a row agrees.

### A. Descent is coherent, except through `Fail`

`siteA X` is `Cases N1 (Lit (Num 0)) X`. Fifteen spellings of `Self` get
the verdict of `Self` under all four judgments (`siteA_coherent`). The
exception is

```coq
verdictA (Then (Or Input (Fail Number)) Self) = (true, false, false, None)
```

`Fail` has an untracked size and `merge` with untracked is untracked, so
`or_right_unit` is not respected by `total`, `productive` or `countAt`.

### B. A step after the recursive call breaks productivity

```coq
verdictB (Then (Then Inc Self) Input) = (true, false)
```

`then_right_unit` is not respected by `productive`. `guarded` requires the
left operand of `Then` to be free of `Self`.

### G. Only a bare atom is a guard

`guards_same` proves that eight expressions return exactly the input on
every number. Only `Input` makes `Or G Self` productive:

```coq
map verdictG guards =
  [(true,true); (true,false); (true,false); (true,false);
   (true,false); (true,false); (true,false); (true,false)]
```

The seven rejected guards are `Then Input Input`, `One Input`,
`LetIn Input (Var 0)`, `Or Input (Fail Number)`, `Or (Fail Number) Input`,
`FilterNum` and `AssertOne Input`. All eight definitions produce the same
stream (`siteG_runs`). This is the least coherent part of the checker. It
was first reported in REVIEW-2, finding 4, and the response to REVIEW-6
does not mention it.

### C. Counts are coherent on this sample

Nine spellings are accepted at exactly two, and `countAt` reports [2,2]
for each (`siteC_coherent`). They include both sides of `then_distributes`.

### D. Widening a declaration can cause rejection under `accepts`

```coq
accepts Number N1 countdown0 = true
accepts Number (Number, optional) countdown0 = false
accepts Number NM countdown0 = false
countAt Number NM [] countdown0 3 = Some single
```

`countdown0` is `Cases N1 (Lit (Num 0)) Self`. Under `accepts`, `Self` is
given the declared interval, which no longer fits the inner annotation
[1,1] once the declaration is wider. A weaker and true declaration is
rejected. `countAt` uses the checked count at smaller ranks and accepts all
three. For terminating definitions `countAt` is the more coherent judgment.

## On the proposed direction

The response proposes four steps. They are sound choices. What they lack
is a target, and they leave out the part of the checker that fails the
criterion most.

1. **Simplify the interface.** Agreed, and first. Four overlapping count
   checks are hard to reason about, and site D shows that `accepts` is the
   weaker judgment for terminating definitions.
2. **A whole-body scope and shape check.** Agreed. It restores "accepted
   means well-formed everywhere" while counts and descent stay sensitive to
   reachability.
3. **Rank facts that travel with values.** Agreed, measured against the law
   list. Otherwise it is another patch like the empty-arm flag. Two smaller
   gaps belong with it.
   - A "no answers" element for sizes and for shapes, the unit of `merge`
     and of `join`. It makes `Fail` stop erasing a size fact (site A) and
     stop widening a shape (REVIEW, finding 6).
   - A size for literals. It removes the exponential bound of `once` at its
     source.
4. **Binary numerals.** Last. They make imprecise bounds cheap to store and
   leave them imprecise.

Two additions.

- **Make the guard semantic.** "The left arm emits" should mean that the
  arm terminates and its lower count is at least one. The count analysis
  already computes both. This should make all eight guards of site G pass,
  and it replaces the syntactic `emits`.
- **Aim for a decidable check over all ranks.** The strongest judgment,
  `AllRanks`, needs a proof by hand for each program. `constant_candidate`
  shows the candidate is known when the count is constant. What is missing
  is a proof that finitely many ranks suffice. That is not obviously true
  when `Each` is involved, since its count grows with the input. It is a
  question to investigate, not a claim.

Suggested order: simplify, then turn the law table into invariance theorems
for `countAt` and `productive`, fixing or recording each failure, then the
whole-body check, then values that carry rank facts.

## Still open from the earlier reviews

- No tuple filter for an `Any` input.
- `productive` does not model `One` cutting demand or a map over a recursive
  stream.
- Size facts are lost through `All`.
- Fixed-argument and output sizes are untracked.
- Lower bounds under plain `accepts` are self-justifying, by design.
- No differential test against the Machine.

## Not checked

- The funl Machine was not run.
- No law is proved to preserve a verdict in general. The site tables are
  samples.
- No independent adversarial pass was run on this commit, since it changes
  no definition. The laws and site tables are the reviewer's own and were
  checked only by Coq.
- The two additions under "On the proposed direction" are not formalised.

## Appendix: checks

After building the sixteen modules, `coqc -Q . "" Review7.v` on the
following.

```coq
Require Import Core Erasure Termination Productivity Checks Tuples SizeChecks Splits
  Refinement RefinementChecks Branching BranchCompatibility BranchChecks.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
Definition N1 := oneNumber.
Definition NM := (Number, many).

(* ---- Laws of the evaluator, for every call, environment and input ---- *)
Lemma append_done s : append s Done = s.
Proof. induction s; simpl; congruence. Qed.
Lemma append_assoc s t u : append (append s t) u = append s (append t u).
Proof. induction s; simpl; congruence. Qed.
Lemma bind_ret s : bind s (fun v => ret v) = s.
Proof. induction s; simpl; congruence. Qed.
Lemma bind_ext s k h : (forall v, k v = h v) -> bind s k = bind s h.
Proof. intro E. induction s; simpl; congruence. Qed.
Lemma bind_append s t k : bind (append s t) k = append (bind s k) (bind t k).
Proof. induction s; simpl; try reflexivity. now rewrite IHs, append_assoc. Qed.
Lemma bind_assoc s k h : bind (bind s k) h = bind s (fun v => bind (k v) h).
Proof. induction s; simpl; try reflexivity. now rewrite bind_append, IHs. Qed.

Section Laws.
Variable call : value -> trace.
Variable env : list value.
Variable x : value.
Notation ev := (evalIn call env).

Theorem then_left_unit e : ev (Then Input e) x = ev e x.
Proof. simpl. apply append_done. Qed.
Theorem then_right_unit e : ev (Then e Input) x = ev e x.
Proof. simpl. apply bind_ret. Qed.
Theorem then_assoc a b c : ev (Then (Then a b) c) x = ev (Then a (Then b c)) x.
Proof. simpl. apply bind_assoc. Qed.
Theorem or_right_unit t e : ev (Or e (Fail t)) x = ev e x.
Proof. simpl. apply append_done. Qed.
Theorem or_left_unit t e : ev (Or (Fail t) e) x = ev e x.
Proof. reflexivity. Qed.
Theorem or_assoc a b c : ev (Or (Or a b) c) x = ev (Or a (Or b c)) x.
Proof. simpl. apply append_assoc. Qed.
Theorem then_distributes a b c : ev (Then (Or a b) c) x = ev (Or (Then a c) (Then b c)) x.
Proof. simpl. apply bind_append. Qed.
Theorem one_idempotent e : ev (One (One e)) x = ev (One e) x.
Proof. simpl. destruct (ev e x); reflexivity. Qed.
Theorem let_var e : ev (LetIn e (Var 0)) x = ev e x.
Proof. simpl. rewrite (bind_ext _ _ (fun v => ret v)); [apply bind_ret|reflexivity]. Qed.
(* The body of a LetIn sees shifted indices, so this is stated for Self. *)
Theorem let_input_then_self : ev (LetIn Input (Then (Var 0) Self)) x = ev Self x.
Proof. simpl. now rewrite !append_done. Qed.
End Laws.

(* Spellings of "emit the input" on a number. *)
Definition guards :=
  [Input; Then Input Input; One Input; LetIn Input (Var 0); Or Input (Fail Number);
   Or (Fail Number) Input; FilterNum; AssertOne Input].
Theorem guards_same call env n : forall g, In g guards ->
  evalIn call env g (Num n) = ret (Num n).
Proof. intros g H. repeat (destruct H as [<-|H]; [reflexivity|]). destruct H. Qed.

(* ---- Site A: the recursive call of a structural definition ---- *)
Definition siteA X := Cases N1 (Lit (Num 0)) X.
Definition verdictA X :=
  (accepts Number N1 (siteA X), total Number N1 (siteA X),
   productive Number N1 (siteA X), countAt Number N1 [] (siteA X) 3).
Definition callsA :=
  [Self; Then Input Self; Then Self Input; Then (Then Input Input) Self;
   Then Input (Then Input Self); LetIn Input (Then (Var 0) Self); LetIn Self (Var 0);
   Or Self (Fail Number); Or (Fail Number) Self; One Self; AssertOne Self;
   Then FilterNum Self; Then Self FilterNum; LetIn Input Self; Then (One Input) Self].
Example siteA_same_runs :
  forallb (fun X => forallb (fun i =>
    match run 6 (siteA X) (Num i), run 6 (siteA Self) (Num i) with
    | Give (Num a) Done, Give (Num b) Done => a =? b
    | _, _ => false end) [0;1;2;3;4]) (Then (Or Input (Fail Number)) Self :: callsA) = true.
Proof. reflexivity. Qed.
Example siteA_coherent :
  forallb (fun X => match verdictA X with
    | (true, true, true, Some b) => subcount b single && subcount single b
    | _ => false end) callsA = true.
Proof. reflexivity. Qed.
Example siteA_exception :
  verdictA (Then (Or Input (Fail Number)) Self) = (true, false, false, None).
Proof. reflexivity. Qed.

(* ---- Site B: the body of a stream after its guard ---- *)
Definition siteB X := Or Input X.
Definition verdictB X := (accepts Number NM (siteB X), productive Number NM (siteB X)).
Definition bodiesB :=
  [Then Inc Self; Then Input (Then Inc Self); Then (Then Input Inc) Self;
   LetIn Inc (Then (Var 0) Self); Or (Then Inc Self) (Fail Number);
   Or (Fail Number) (Then Inc Self); One (Then Inc Self)].
Example siteB_coherent : forallb (fun X => match verdictB X with (true,true) => true | _ => false end) bodiesB = true.
Proof. reflexivity. Qed.
Example siteB_exception : verdictB (Then (Then Inc Self) Input) = (true, false).
Proof. reflexivity. Qed.

(* ---- Site G: the guard of a stream ---- *)
Definition verdictG G := (accepts Number NM (Or G Self), productive Number NM (Or G Self)).
Example siteG : map verdictG guards =
  [(true,true); (true,false); (true,false); (true,false); (true,false);
   (true,false); (true,false); (true,false)].
Proof. reflexivity. Qed.
Example siteG_runs : forallb (fun G =>
    match run 3 (Or G Self) (Num 4) with
    | Give (Num 4) (Give (Num 4) (Give (Num 4) Cut)) => true | _ => false end) guards = true.
Proof. reflexivity. Qed.

(* ---- Site C: counts ---- *)
Definition two := (Number, B 2 (Some 2)).
Definition twice :=
  [Then FilterNum (Or Input Input); Or (Then FilterNum Input) (Then FilterNum Input);
   Then (Or Input Input) FilterNum; Or FilterNum FilterNum; Or Input Input;
   LetIn FilterNum (Or (Var 0) (Var 0)); Then (Or Input Input) Input;
   Or (Or Input (Fail Number)) Input; Then Input (Or Input Input)].
Example siteC_coherent : forallb (fun e => accepts Number two e &&
    match countAt Number two [] e 3 with
    | Some b => subcount b (exactly 2) && subcount (exactly 2) b | None => false end) twice = true.
Proof. reflexivity. Qed.

(* ---- Site D: widening a declaration ---- *)
Definition countdown0 := siteA Self.
Example widening_accepts :
  accepts Number N1 countdown0 = true /\
  accepts Number (Number, optional) countdown0 = false /\
  accepts Number NM countdown0 = false.
Proof. repeat split; reflexivity. Qed.
Example widening_countAt :
  countAt Number N1 [] countdown0 3 = Some single /\
  countAt Number (Number, optional) [] countdown0 3 = Some single /\
  countAt Number NM [] countdown0 3 = Some single.
Proof. repeat split; reflexivity. Qed.
Print Assumptions then_assoc.
Print Assumptions guards_same.
```
