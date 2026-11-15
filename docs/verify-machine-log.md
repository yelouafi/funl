# Verify as a mode of the Machine: the review log

What each review round of the machine mode found, and how it was fixed.
The specification is [verify-machine.md](verify-machine.md): the design,
the decisions, what "proved" claims, the code as built. Section names in
quotes ("Two oracles", "Decision", "An example for every finding") are
sections of the specification. An entry names files and constants as they
were when it was written; the sixth round moved some (its "Restructured").

## Stage 1 review findings, as fixed

- S1, a tuple skolem equal to itself: `unifySkolem` splits on integer,
  function, reference; a tuple of unknown length is unmodelled. Tests:
  "does not match a tuple of unknown length with itself" (five forms) and
  "splits an unknown value equated with itself on what it is".
- S2, a skolem index that is not an integer: `selectBySkolem` returns to
  the general choice. Test: "indexes by a value that is not an integer as
  the machine does".
- Replay: see "Two oracles". Tests: the "replay draws witnesses" group; the
  helper `checked` asserts the list of unreplayed worlds.
- The program's status under verify: see "A verification never changes the
  program". Test: "never changes what the program itself does".
- Mutations: the function check in self-equality (the S1 tests);
  `failureAhead` sharing the world ("checks ahead of a fork on a world of
  its own"); `ownWorld` sharing ("peeks the step it then takes", "gives each
  alternative of a parameter's match a world of its own"); the discharge of
  an unsat copy, which is not dead code: the solver draws less from
  disequalities when asked than when a comparison is assumed ("discharges a
  copy whose assumption only assuming it shows cannot hold").
- Precision: `0 - x` and `x - y` carry bounds ("arithmetic keeps the
  bounds" group).

## Stage 2, second review round: findings as fixed

- **R1, a callee with a function-typed parameter** (wrong "proved"). `g :=
  (h: type{(:int)<succeeds> => :int}, n: int)<succeeds>: int => h[n]` was
  taken by declaration whatever was passed for `h`: `g(((y: any) => (y | y)), x)`,
  `g(5, x)`, `g((7, 8, 9), x)`, an untyped parameter passed on, a parameter
  of a weaker type passed on. All were proved; all break on the machine.
  The domain hypothesis was established by nothing for a function type,
  whose match wraps and checks nothing. Now it is open whenever the
  callee's matches may make a contract, and the call is inlined: the
  wrapper is then around a known function, or around the caller's own typed
  parameter, and is run. And a wrapper around an unknown is taken by its
  type only where the verified function's own parameter made it: `(h, x:
  int) => g(h, x)` reaches `h[n]` on a value nothing is assumed of, and is
  unknown. A recursive function with a function-typed parameter is unknown
  at its recursive call (it was proved by passing the wrapper on; see the
  open questions). Both oracles missed it: replay skips a world that relies
  on a declaration, and the grid called the caller inapplicable, since a
  callee's function type counted as the caller's. Now the caller relies on
  nothing (replay runs every world), and only a function's own parameter
  type restricts its grid. Tests: "runs a callee with a function-typed
  parameter on …", "assumes a function type only of the verified
  function's own parameter", "holds a caller with no function-typed
  parameter to the grid", "does not take a recursive call whose parameter
  has a function type".
- **R2, the kind of step** (wrong "proved"; decided: schedule like the
  call, and say nothing of a world where that step waits). `g :=
  (n)<fails>: int => { (fail | fail) }` and `f := (x)<decides> => { r :=
  all{ x > 0 }; r[0]; g[x] }`: on `()` the body's choice waits behind
  `r[0]` for good and the run is stuck; the opaque call failed at once, so
  the world failed and `f` was proved. The `opaque` step now needs what a
  choice needs (`choiceAllowed`). The body it stands for may also not fork at
  all, and then the run does not wait where the world does: with `g :=
  (n)<fails>: int => fail` the same `f[()]` fails. So a stuck world with
  such a step waiting is unknown, not "stuck", whatever else waits
  (`stuckBy`); here `f` is unknown in both cases. That also fixes a replay
  mismatch that was there before (a callee's parameter match waiting for
  good, as `nat` on a tuple: the world was reported stuck, the run fails).
  Consequence for the verdicts: "proved" never rests on an opaque step
  running earlier than its body could, and "stuck" never rests on one
  waiting longer than its body would. The grid holds "proved" to it: a run
  stuck in the checked body is a violation, a run stuck in the parameter's
  matches is not (`stuckInBody`). Tests: "makes a call taken by declaration
  wait where its body may wait to fork", "lets later work fail a world
  where a call taken by declaration waits", "says nothing of a world where a call
  waits on its parameter's matches for good", "counts a run stuck in the
  checked body against a proved function, not one stuck in the matches".
- **R3, findings on an unreliable callee.** `relative` only turned
  "proved" into unknown, so a finding from a world that took an open
  result for a known value was kept (`r := g[x]; ((r = 1) | (r = 2))` with `g`
  returning an unknown: "may fail", where the run has two results). It is
  now per world: a world that relies on a callee whose results may hold
  unknowns, or of which nothing is reported (its verdict is unknown, or no
  closure was made), contributes nothing but the reason, whether it passed,
  failed or was discharged. A function's own recursive calls stay taken by
  induction when its verdict is unknown for another reason. Test: "keeps no
  finding either that rests on a callee whose results hold unknowns".
- **R4, facts that come after a computation.** See "Bounds on arithmetic"
  above. Tests: "draws the bounds again when facts about the operands come
  later", "discharges a world whose later facts contradict what was
  computed".
- **Mutations.** Dropping a sign guard of "times at least 1" and swapping
  the ends of the `-` bound survived; "gives a product and a difference the
  right end of each bound" kills each (checked by planting them).
- **Round 3.** No wrong "proved". A: `g := (n: int)<succeeds>: (r => { n >
  0; r }) => n` is violated, and `f := (x: int)<succeeds> => { one{ g[x] |
  1 }; x <= 0 }` took `g[x]` by its declaration, so the world `x <= 0` was
  discharged by `g`'s range and the one left made the finding "this
  function fails"; `f[0]` gives a result. "fails" and "succeeds" (the only
  definite wordings) now need every callee relied on to be proved; since
  round 4 that includes the function itself where it calls itself (A′
  below; round 3 had exempted it). Test:
  "claims that every call fails or succeeds only where no world is relative
  to a broken callee". B, mutations killed: the lower bound of `+` and the
  upper corner of a product ("gives a product and a difference the right
  end of each bound"), a contract reached through a type's captures or
  through the argument ("finds a contract a parameter's match reaches
  …"; the second is reachable, with a type passed as a parameter), and a
  contradicting re-derived bound ignored ("discharges a copy whose
  assumption contradicts a bound only drawing it again shows").
- **Structure.** The reviewer's root cause: a proof step whose hypotheses
  nothing established. See "The hypotheses of a declaration". The
  verify-only reading of the machine's state moved to
  `src/verify.worlds.ts`, and calls taken by declaration to
  `src/declaration.ts`; `machine.ts` and `evaluator.ts` are each some 250
  lines shorter and hold no reporting.

## Fourth review round: findings as fixed

No wrong "proved" was found. What was:

- **A′, the self exemption** (a false definite claim). `f := (n:
  int)<succeeds>: (r => { n > 0; r }) => if (n < -3) then { 5 } else {
  one{ f[n - 1] | 1 }; n <= 1 }` was "this function fails", and `f[1]`
  gives a result. The world of `-3 <= n <= 1` is discharged at `f[n - 1]`
  by f's own range, which f does not keep (it returns 5 below -3), and
  round 3 had exempted a function's own recursive calls from "relative to
  a broken callee". The induction that lets a function take its own
  declaration is of a proved function. Now the function counts among its
  callees, with its verdict of the round before (`relative` repeats until
  the verdicts are stable): one with a finding is not proved, so none of
  its findings is definite once a world relied on its own declaration.
  Consequence: `f := (n: int)<succeeds> => if (n = 0) then { fail } else {
  f(n - 1) }` reads "may fail", where it read "fails". Test: "claims no
  more of a recursive function that breaks its own declaration (A′)".
- **C, findings on paths no argument takes** (decided: search, then say
  so). See "An example for every finding" below. Tests: "searches the
  grid for an example where the path condition gives none, and never
  proves without one (C)", "marks a finding no argument was found for,
  and words it as a may".
- **D, a declared function made only inside another function.** Its
  report is unknown, "The run made no closure of this function", and the
  combined verdict fell back to the analysis with that reason, which reads
  as a failure of the run. But the analysis does not verify such a
  function either: neither verifier has a verdict of its own for it, and
  the function around it does not depend on what it declares, since its
  calls are run. `verdicts` now says which case it is, in a few words:
  "made only inside another function; not verified on its own", or "…;
  checked by analysis" where the analysis's own pass made the function
  outside any verification (an unknown call may have called its maker),
  and "never made by the program's run; …" for one outside any function.
  A run its budget cut says "budget" instead (`Made.cut`). The row reads
  "not checked", has no step button (there is no verification to step),
  and no "via analysis" unless the analysis has a verdict. Test: "says who
  checked a function the run makes no closure of, and keeps it apart from
  a failure".
- **Mutations killed**, each checked by planting it: the upper bound of a
  sum taken from the operand's lower bound (two rows of "bounds a sum or a
  product no further than its operands allow"); `reachesUnknown` not
  looking inside a tuple ("runs the body when a tuple in the argument
  holds an unknown"); a skolem that is not a function matching a function
  ("fails an unknown value that is not a function against a function, as
  an integer does"); two skolems of which one is an integer matching
  ("fails two unknown values of which only one is an integer"); a range
  with several results taking the first ("gives up on a range with several
  results: it does not take the first").
- **The stuck claim.** The soundness statement said "does not get stuck"
  and the induction was written for finished runs only. The induction now
  covers every run that ends, stuck ones included, and says what it takes
  from the audit of skolem steps ("Why taking a recursive call by its own
  declaration is not circular"). The claim stands as stated.

## Fifth review round: findings as fixed

The review found no wrong machine "proved" in fuzzing, and ordinary runs
identical to main. What it found:

- **F1, a wrong example.** A witness drawn from a path condition was shown
  as the finding's example, but a path condition says which arguments take
  the world's path only as far as every step of the world is the run's:
  where the world took a call by a declaration the callee breaks, the
  argument runs another way (`f[(0, (0, 0))]` shown for "may error", and
  stuck when run). Now a world that relies on a callee draws no witness,
  every witness is run before it is shown, and otherwise the grid is
  searched: "An example for every finding". Test: "shows no example that
  a run on the machine does not show (F1)".
- **F2, "proved" by fallback meant less.** Where the mode said unknown and
  the analysis had no finding, the row read "proved", though the analysis
  does not check what that word claims (`(x: tuple)<decides> => { x = x; 1 }`
  waits for good on the machine). The shown verdict is now `unrefuted`:
  "Decision". Test: "keeps proved for the machine mode: a fallback with no
  finding is unrefuted (F2)".
- **F3, a proved function contradicted through a late-bound capture.** The
  open question of stage 2: `exists c { g := (u: int)<succeeds> => (1, c);
  f := (x: int)<succeeds> => { r := g[x]; ((r = (1, 2)) | (r = (1, 3))); 1 };
  f[0] }` proved both, and the run has two answers. The machine now
  records each declared function the program's own run calls while
  something it captures, directly or through a captured function, is still
  unknown (`Machine.calledEarly`), and its report is unknown with
  `EARLY_CALL_REASON`; none of its worlds is read. Here `g` is unrefuted
  and `f` violated via analysis. The test is on calls, not on where the
  closure is made, so recursion and mutual recursion are untouched; it is
  conservative (a call inside a search, where the unknown is rigid, counts
  too). Tests: "records a call made while a capture is unknown, and only a
  call made (F3)", "proves nothing of a function the run calls before what
  it captures is known (F3)".
- **F4, five surviving mutations**, each now killed by a test: a heap
  effect the analysis finds broken counts against a function the mode
  proved; a check's note is dropped only inside a function the mode
  decided; a proof that rests on a callee that may get stuck says so;
  `complete` is false only when a budget left a function with no finding
  and no proof; no count is read from a check that did not finish
  counting.

## Sixth review round: findings as fixed

A fresh adversarial review of the whole mode. Ordinary runs and `infer()`
are as on main (`infer`'s `Diagnostic` gained a field, `effect`; no message
or verdict of it changed).

- **A, a verdict read from a cut run** (wrong "proved"). `c := (1 | 0)`,
  a loop long enough to use up the run's steps, then `f := (x:
  int)<succeeds> => { c > 0; x }; all{f[1]}`: the run was cut after the
  first alternative had made a closure of `f` that keeps its effect, and
  before the second made the one that breaks it; `f` read proved, with
  `complete` true. The same cut hid an early call (F3): `g` read proved
  because `f[0]` came after it. `Made.cut` was consulted only for a
  function with no verification at all. Now a cut run proves nothing, and
  one place says so (`report` in `src/verify.ts`, before it reads a world):
  every function is unknown with the reason `run-cut`, no finding of the
  mode is read, `VerifyReport.cut` is set and `Verdicts.complete` is false.
  The rule is for all functions, not for some: with a branch still running,
  no function's closures are known to be all made, no early call is known
  not to come, and no stuck world is known to stay stuck; callees are
  covered by the same rule, being functions. What the rule covers, each
  formerly its own reading of the cut run: the closures per program branch
  (`Machine.verifications`), the early calls (`Machine.calledEarly`), the
  worlds still running, and `relies` through `relative`. The example
  search and the oracles do not read the verifying run: they make runs of
  their own. Tests: "reads nothing from a run its step budget cut: no
  proof, and not complete (A)", "proves nothing of a function the run would
  call early after the cut (A)", "reads no finding from a cut run either,
  though the verification ended (A)".
- **B, a miscount that is not a call's** (false "violated"). `nat := (n =>
  { n >= 0; n }); g := (x: nat)<decides> => ((int[x]; 1) | (tuple[x]; (1 |
  2)))` read "may give several results, e.g. g[()]", but on a tuple the run
  is stuck in `nat`. "Stuck in the parameter's matches is not a call" was
  asked of stuck worlds only; here the check finishes miscounting while the
  match still waits, and the world is an error. Now an error world whose
  error is the check's (`WorldOutcome.errorIn`) is read by what the work
  beside the check does (`matchesWait`): waiting for good, it is a note, as
  a stuck one; waiting on what the program may bind (a type that reads a
  capture), the verdict is unknown, `match-pending`; an error inside the
  matches is a broken check, as in a run. A concrete run is read the same
  way (`shownBy`, and `errorBesideMatches` for the grid oracle): the
  checked form has a check the run does not, so it errors where the run is
  stuck. Tests: "does not take a check that ends while a parameter's match
  waits for a call (B)", "is unknown where the match that waits may still
  run (B)".
- **C, a crash in the example search.** `f := (x)<decides> => ((1 | 2) |
  f[(x, x)]); 0` threw `RangeError: Invalid string length` after gigabytes
  of heap: each call doubles its argument, and every step that handles it
  prints it. `boundedRun` (`src/verify.examples.ts`) bounds a concrete run
  by steps, by what a step prints and, for a search, by a deadline, and
  catches what the machine throws; the search catches again. Such a run
  shows nothing: "(no example found)". The grid and replay oracles had the
  same hazard and run through `boundedRun` too. Tests: "never throws or
  runs away looking for an example (C)", "bounds a concrete run by what its
  steps print, in the search and in both oracles (C)".
- **D, an example outside the function type.** `f := (h: type{(:int)
  <succeeds> => :int}, n: int)<succeeds> => { h = h; 1 }` showed "may get
  stuck, e.g. f[(0, 0)]". Whether a function is run on the grid was read
  from `relies`, which has the type only once a world called `h`. It is
  now read from the parameter's matches (`mayTakeFunctionType`). Test:
  "shows no example outside a parameter's function type (D)".
- **E, names the source does not write.** `?c#2`, `f($1) gave no result`
  and `$3[n] fails` (or `'u1[n] fails`) reached messages and path
  conditions. `readerText` words what is shown ("What a finding shows"),
  and a call's result is named without a callee the source does not name.
  A function inside a tuple bound to `p` was labelled `p`, by a regular
  expression over the text before it; a row is now named by the definition
  that binds the function term, and otherwise `function at line N`. Tests:
  "shows no name the source does not write (E)", "names a function by the
  definition that binds it, and no other by that name (E)".
- **Surviving mutations**, each now killed by the test named after it:
  M3, `unknown` dropped from the "every call" claim ("claims that every
  call fails only where every world was read"); M4, `relative` not
  repeated ("carries an unknown callee through every caller that relies on
  it"); M7, a range discharged where only some wait is for good
  ("discharges a result its range waits on only where every wait is for
  good"); M9, the sign guard on a product's lower bound ("bounds a product
  from below only by the signs it knows"); M11, the callee's captures in
  the step hypothesis ("runs a callee that captures an unknown instead of
  taking its declaration"); M14, a verdict relative to the function itself
  ("does not call a recursive function's verdict relative to itself");
  M15, the nesting limit taken for a broken check ("does not take the
  machine's nesting limit for a broken check").
- **M10 was equivalent**: the fold of a difference the facts fix (`x - y`
  under `x = y`) in `computedInteger`. Without it the result is a skolem
  bounded between 0 and 0, and every use reads a skolem through
  `resolveSkolem`, which gives the integer. The fold is removed. (Past
  the solver's cap of symbols the bounds are dropped and the result is
  then only an integer, where the fold knew it: less is known, soundly.)

### Restructured

No behaviour changed by these.

- Kinds are data, and text is made where it is shown. A reason for no
  verdict is an `Unknown` (`run-cut`, `no-closure`, `early-call`,
  `unverified-callee`, `open-callee-results`, `open-argument-result`,
  `match-pending`, `abandoned` with its cause, `declaration-waits`),
  worded by `unknownText`; `isBudget` reads the kind, where
  `isBudgetReason` tested a "Budget:" prefix, and the machine says why it
  abandoned a world (`Branch.abandonedFor`). A finding carries its
  `Problem`, which `claimText` words; "relative to g, which may fail" no
  longer parses a message. The analysis says which declared effect a
  diagnostic on a function term is about (`Diagnostic.effect`), where a
  message prefix was tested. Copies of a verification are compared world
  by world, not by `JSON.stringify`.
- `report` in `src/verify.ts` is steps with names: `readWorlds`,
  `mayClaimEvery`, `evidenceIn`, `finding`, `verdictOf`.
- The oracles are `src/testing/replay.oracle.ts` and
  `src/testing/grid.oracle.ts`; nothing in the product imports them. The
  grid's own copy of the checked call is gone: it uses `checkedCallOf`.
- The machine's state types are `src/machine.state.ts`, which
  `src/verify.worlds.ts` reads; it no longer imports `src/machine.ts`,
  which imports it.
- This log was split from the specification.

## Confirmation round

The review of the sixth round's fixes confirmed A to E and found no verdict
regression, and these.

- **1, a precision lost to B.** `f := (x: nat)<succeeds> => (1 | 2); nat :=
  (n => { n >= 0; n })`, the type defined after the function, read unknown
  (`match-pending`) where the mode had a finding with `f[0]`: the world was
  read as it stood when the check ended, with the match still waiting for
  `nat`. The sixth round read an error world by what its matches were
  doing; now the machine does not end the world there. In a verification,
  the error of the function's own check waits while other work of the
  world is not done (`src/machine.ts`, where a search's result is taken),
  so the match runs once the program binds the type, and the world then
  ends with the error, a call. Where the match never finishes the world
  stays stuck in it, which was already not a call. `matchesWait` and
  `match-pending` are gone; `WorldOutcome.checkHeld` says the check ended
  and is held. Test: "reads the matches once the program has bound what
  they wait on (B, confirmation 1)".
- **2, two surviving mutations.** `errorIn` always "check": `f := (x:
  bad)<succeeds> => 1; bad := (n => { check<succeeds>{ n > 0 }; n })`
  counts one result before the match breaks, and must stay violated. Test:
  "takes a check that breaks inside the parameter's matches for an error of
  a call (confirmation 2)". `shownBy` without the skip of an error beside
  the matches: the skip is needed, since a concrete run is of the checked
  form, whose check errors where the run is stuck. Test: "reads no count
  from a checked run that errors while a match waits (confirmation 2)".
- **3, a clock in the example search.** The 3 s deadline made an example,
  and so a wording, depend on the host's load. It is gone: a run is bounded
  by steps and by what a step prints, and the runs of one function by
  `SEARCH_STEPS`. Test: "finds its examples by counting steps, never by a
  clock (confirmation 3)". Measured on the catalog, the guide's snippets
  and the worlds figure (148 programs): the slowest `verdicts()` is 1.8 s,
  `infiniteAll`, all of it the program's own run to the page's budget, as
  before the sixth round; no verdict, example or message of any of them
  changed.
- **4, a note that said "may get stuck"** of an argument on which the run
  fails or errors (`f := (x: nat)<decides>: int => k(5, x)` on `()`). A
  world whose check is held is noted as "The parameter's matches do not
  finish on some arguments, which are then not calls: …". Test: "does not
  take a check that ends while a parameter's match waits for a call (B)".
- **5, "Outer variable an intermediate value can be checked…".** Reads "A
  value from outside this search that is not known yet can be checked…"
  (`readerText`). Test: "names nothing the source does not write in a wait
  on an outer value (confirmation 5)".
- **6, the cost of A** is stated in the specification ("A cut run proves
  nothing") and kept: no cheap sound way was seen to tell which functions
  a still-running branch cannot affect.

## A stuck type is blamed as a stuck callee

Decided by the user after the guide's Part III was written: a world stuck
in the parameter's matches was a note, which left `f` proved while `f[(1,
2)]` is stuck in `nat := (n => { n >= 0; n })`, a departure from the
authors. Now the type is treated as the callee it is.

- **The rule.** A type with no declaration, or no range, is run inline: the
  world is the function's, "may get stuck", with the culprit in the type.
  A type that declares effect and range is taken by its declaration: it is
  verified and blamed itself, and the function is proved relative to it
  (`readWorlds`, `stuckBy` in `src/verify.ts`). Tests: "blames the function
  for a parameter type that gets stuck, as for a callee it runs inline",
  "takes a parameter type that declares effect and range by its
  declaration: the type answers for itself".
- **`stuckBy` asks for a declared step first.** With the matches asked
  first, `other := (n => { n >= 0; n }); nat := (n: other)<decides>: int =>
  n; f := (x: nat)<succeeds> => 1` would read "may get stuck", where the
  run of `f[()]` fails. Test: "says nothing of a world where a declared
  type waits on its own parameter's matches".
- **The held check.** A world stuck in the matches with its check held
  (round six, B) is read by what a run does, which has no check. Results
  counted: each waits on the matches, the run is stuck, a finding (`g :=
  (x: nat)<decides> => ((int[x]; 1) | (tuple[x]; (1 | 2)))` was proved
  with a note while `g[()]` is stuck; it is stuck now, and still not
  "several results"). A check broken inside the body: the run errors, a
  "may error" finding with that run as its example (`g := (x:
  nat)<decides> => { tuple[x]; pos(0) }` was proved with a note while
  `g[()]` errors). No result: the run fails, and since no match rejected
  the argument it is a call with no result, "may fail" under `<succeeds>`
  (`g := (x: nat)<succeeds> => { int[x]; 1 }` was proved with a note; the
  authors reject `f(x:any where x >= 0)<closed> := { isInt$[x]; 1 }`).
  The note "… which are then not calls" is gone: only a match that fails
  makes "not a call", and no departure for stuck types is left
  (`heldRun`).
- **Examples and oracles.** A concrete run stuck in the matches now shows
  "stuck" (`stuckInMatches` in `src/verify.examples.ts`), so the finding
  has its example (`f[()]`), and the grid counts such a run against a
  proved function. A checked run whose own check errors beside the
  matches shows "stuck" where the body counted results
  (`stuckBehindCheck`), and its count of none otherwise; any other error
  is the run's. Replay reads a held check the same way.
- **The table.** The shared `nat` asks for an integer, as the authors'
  prelude `nat` does, so the rows keep testing facts from domains; the
  fifteen rows that use it were measured again with the authors' tester,
  with the same verdicts. Two rows are new: nat-loose (stuck; the authors
  reject) and nat-declared (pass; the authors reject the type itself). 68
  rows; the counts are in the specification.
- **Other verdicts.** Over the catalog, the guide's snippets and the worlds
  figure, one verdict changed: the guide's `verifyTypeStuck`, from proved
  with a note to "may get stuck" with `f[()]`. A type the program never
  binds (`exists t { f := (x: t)<fails> => 1; 0 }`) now reads stuck, as
  every run of it is.
- **Review of the above, 1: a check an error aborts.** `f := (x:
  nat)<decides> => { tuple[x]; (check<succeeds>{ fail } | 1) }` read "may
  get stuck (no example found)", while `f[()]` errors: the broken check
  ends the function's check with its second alternative still to run, and
  `checkHeld` asked that every alternative had ended. A check with a
  broken alternative is held too, and read as the run's error: "may
  error", with `f[()]`. Test: "takes a check that an error
  aborts, with alternatives still to run, for a held one (stuck type,
  review 1)".
- **Review, 2: a stuck example from a run that errors.** With `nat := (n
  => { (n >= 0; n) | check<succeeds>{ fail } })`, `f[()]` was the example
  of "may get stuck", though the run errors in the type's other
  alternative. `shownBy` now reads where a run's error comes from
  (`errorFrom`): from the parameter's matches it is the run's own, and the
  run shows a broken check, never a stuck call; only the function's own
  check, which a run does not have, leaves a stuck branch standing. Replay
  holds a world of a choosing match to how its call ends (an error; stuck,
  or an error in another alternative), still not to a count. Test: "shows
  no stuck example from a run that errors in the parameter's matches
  (stuck type, review 2)".

## Review round 2 of the above: the check is verify's, the ending is the run's

Four findings of an outside review, each with a repro, all on the same
ground: the verification puts the function's `check<fx>` where a call has
none, and what that check does to a run was read as what the function
does. Tests: "the check is verify's, the ending is the run's" in
`src/verify.machine.test.ts`, and "says a proof is relative to a broken
callee of its callee" in `src/verdicts.test.ts`.

- **1. A stuck world no call has.** `t := (n: int) => exists y { y >= 0; y
  }; f := (x: t)<succeeds> => { x = 0; 1 }` read "may get stuck" with
  `f[0]`, while `all{f[0]}` is `(1,)`: the body binds the type's fresh `y`
  in a call, and may not from inside the check's search. Fixed
  conservatively: such a world is recognised (`bindsAcrossCheck` in
  `src/verify.worlds.ts`: a branch of the function's own check waits with
  a "rigid" blocker on a variable the world's store does not hold as a
  proxy, so one the matches made) and read as unknown, reason
  `binds-across-check`; replay does not hold it to a run. The faithful
  alternative, letting the check bind what the matches made, was not
  taken: it is a new rule of the machine, unsound for a check with two
  alternatives that bind the unknown differently, and the authors' own
  answer on this program is not measured. A search inside the body that
  binds it is stuck in a call too, and stays a finding.
- **2. The check changed how an example ends.** With `t := (n => { (n >=
  0; n) | check<succeeds>{ fail } })`, `f := (x: t)<fails> => 1` showed
  `f[()]` as a stuck call (every call errors in the type; the checked
  form's own check errors first), and `=> fail` under `<succeeds>` showed
  `f[-1]` as an error (every call ends with no result). Now how a call
  ends is read from a plain run of `all{ f[argument] }` (`endingOf`,
  `shownOn` in `src/verify.examples.ts`); the checked form is run only
  where that run ends with results, for the count per alternative, and a
  count is shown only if the plain run has that many results. The grid
  oracle reads the ending the same way, and keeps the checked run to say
  where a stuck call is stuck and to count. Both runs are charged to the
  function's 100,000 steps.
- **3. A count hid an error.** `t := (n => (0 | 1)); f := (x:
  t)<succeeds> => if (x = 0) then { 1 } else { check<succeeds>{ fail } }`
  read "may error (no example found)" though every call errors: the count
  of the first alternative was returned before the second was looked at.
  The plain run's error now comes first, by 2.
- **4. "Relative to" stopped at the first callee.** With `t` stuck and `u`
  proved relative to `t`, `f := (x: u)<succeeds> => 1` was proved with
  nothing said, while `f[()]` is stuck; and a function whose callee's
  callee breaks its declaration could say "this function fails" of a call
  that returns. Both now read through the callees (`restsOn` in
  `src/verify.ts`, each function visited once, so recursion ends): the row
  says "relative to t (through u), which may get stuck", naming the broken
  function and the direct callee that leads to it, and "every call" is
  said only where nothing down the chain is violated, stuck or unknown.
  `FunctionReport.reliedOn` stays the direct callees.
- **A changed expectation.** In "counts a stuck run against a proved
  function…", `runsOver` on `f := (x: nat)<succeeds> => (1 | 2)` with
  `()` gave `finished: 1`, the checked run having ended with its check's
  error. The call is stuck, and `finished` counts runs that ended: 0. The
  violation and its wording are the same.
- **Decided after the round: the run is the ground truth for an error
  beside a failing body.** With the `t` of 2 and `f := (x: t)<decides> =>
  fail`, the world of the type's second alternative ends with the type's
  error, and read "may error (no example found)", violated, while every
  call ends with no result: the body's `fail` ends the branch first. The
  world itself cannot say which a run reaches first (its body runs inside
  the check and had not started), so it is not read as the call with no
  result either: it is unknown, reason `error-beside-body`
  (`errorBesideBody` in `src/verify.worlds.ts`), unless the body is a
  value as written or had already given a result, where the error is the
  call's. Replay does not hold such a world to a run, and has no mismatch.
  `f` under `<decides>` is unknown; under `<succeeds>`, "may fail" with
  `f[0]`. No existing expectation changed. Test: "does not read an error
  of the matches that a failing body forestalls as the call's".
- **Left open** (in the specification's open questions): a capture the
  program never binds, and a body that binds it.

## Review round 3: findings as fixed

No function falsely proved. Tests: the last two of "the check is verify's,
the ending is the run's" in `src/verify.machine.test.ts`.

- **1. A search of the program's own was taken for the call.** With a
  top-level `one{ check<succeeds>{ fail } }` after `f`, the run errors
  before `all{f[0]}` starts, and `callBranches` read the last recorded
  search: `f[0]` confirmed a broken check inside `f`, and the grid counted
  the error against a proved function. The injected `all` now carries a
  mark (`CALL_SOURCE`) and only its branches are read; a run that never
  started it shows nothing.
- **2. An example of the wrong broken check.** Every "may error" finding
  was confirmed by any run that errors. A broken example now says where
  its check is written (`Shown.at`, from the plain run), and a finding
  takes it only if one of its worlds broke that check; the other stays
  "(no example found)".
- **3. The specification** said an error inside the matches is the call's
  "whatever the body counted meanwhile"; it now carries the
  `error-beside-body` exception.

## Review round 4: findings as fixed

One cause again: a reading that trusted the checked form where only the
call says. Tests: the last three of "the check is verify's, the ending is
the run's" in `src/verify.machine.test.ts`.

- **1. A body error that is the verification's alone.** `t := (n => { (n
  > = 0; n) | fail }); f := (x: t)<decides> => { check<succeeds>{ fail };
  > fail }` read violated, "may error (no example found)", while every call
  > ends with no result: before the type's fork a call tries the work after
  > it (`failureAhead`), finds the body's final `fail`, and fails without
  > forking; the verification's body is behind its check, which is not
  > tried ahead. Not only the held world: the integer world, whose matches
  > are done, breaks the same check. Fixed conservatively (`behindFork`): a
  > "may error" that only worlds past a choice of the matches show needs a
  > call that breaks the check, and is otherwise unknown, reason
  > `behind-fork`. With `…; 1`for the body the calls do error, and the
  > finding stands with`f[0]`. Replay holds such a world to an error or to
  > no result. Carrying the try-ahead across the check was not taken (the
  > machine would run a search's body before the search starts).
  > Looked for in the same class and left as they are: a count (a body with
  > results has nothing to fail ahead, and one with none gives the call none
  > either way) and a stuck world (`{ () + 1; fail }` fails inside the check
  > too: proved, and the call has no result).
- **2. An example of the wrong stuck place.** As for broken checks in
  round 3: a stuck example says where its work waits (`Shown.at`, from the
  plain run's `Ending.at`), and a finding takes it only if one of its
  worlds waits there.
- **3. The grid took a checked-only error for a violation.** After a call
  that ends with results, the grid now takes from the checked run only a
  count the effect does not allow (and any result at all under `<fails>`);
  another error of the checked run is listed in `Grid.unestablished`,
  present only when there is one.
- No existing expectation changed.

## Review round 5: findings as fixed

Tests: the last two of "the check is verify's, the ending is the run's" in
`src/verify.machine.test.ts`.

- **1. A false "proved": the held-back binding was read only from a stuck
  branch.** `t := (n: int) => exists y { check<succeeds>{ y >= 0 }; y }; f
  := (x: t)<decides> => { x = -1; fail }` read proved: the body cannot
  bind `y` inside the check, fails, and the world ends as `<decides>`
  allows, while every call binds `y` and breaks the type's check. And with
  `y >= 0` bare and `check<succeeds>{ fail }` for the body's end, "may
  error" where every call has no result. The machine now keeps the wait
  (`Branch.rigidWaits`, set where a "rigid" blocker is recorded, carried
  by forks and copies; the check's branches stay in the world after they
  end, so nothing is lost with a pruned one), and `bindsAcrossCheck` asks
  it of every branch of the function's check, whatever its status: a
  variable of the world's own that the world never bound. Such a world is
  unknown before anything else is read of it (a discharged or abandoned
  one keeps its own reading). A variable the matches do bind is left out,
  so a body that reads its parameter before the match is done is as
  before.
- **2. The first count hid the others.** With `t := ((n: any) => (0 | 1))`, `f :=
  (x: t)<decides> => if (x = 0) then { 1 } else { (1 | 2) }` had "several
  results (no example found)" and the grid listed the real violation as
  unestablished: `shownBy` returned the first alternative's count. The
  example search and the grid now take every alternative's count
  (`countsBy`, `shownOn` gives all a call shows), each still held to the
  plain run's total.
- **Other verdicts.** No row of the table changed (its machine column is
  asserted), and over the catalog, the guide's snippets and the worlds
  figure (152 programs, 62 declared functions, the product's limits) no
  function has the reasons `binds-across-check`, `behind-fork` or
  `error-beside-body`. No existing expectation changed.

## Review round 6: a held world that fails or errors is not read

- **1. Another false "proved", and a decision.** `t := (n => if (n >= 0)
  then { (1 | 2) } else { 0 }); f := (x: t)<decides> => (fail | fail)` read
  proved while `f[()]` is stuck: the pending `if` of the type may make a
  choice, which holds the body's choice back in a call; inside the check
  the body forks, fails twice, and the world was a call with no result.
  Decided by the user, instead of another patch: where the check ended
  while a match never finishes, only results that wait on the match are
  read ("may get stuck"); no result and a broken check are unknown, reason
  `held-ending` (`heldEnding` replaces `heldRun`; `WorldOutcome.failedIn`
  tells a world its `check<decides>` or `<fails>` failed at once from one
  a match rejected). Replay claims nothing of such a world. The reasons
  `binds-across-check`, `behind-fork` and `error-beside-body` are kept:
  each also covers worlds whose matches are done, or that errored in the
  matches.
- **2. A rejection confirmed "may fail".** With a type that makes an
  unknown and a body that binds it so that the match rejects, `f[0]` was
  the example of a call with no result: the plain run's none was a
  rejection, and the checked run counted none with the match still
  waiting. `countsBy` now takes a count only from an alternative whose
  matches were done; the grid no longer counts it either.
- **Verdicts that changed** (all in `src/verify.machine.test.ts`, each
  marked "since review round 6"; with `nat := ((n: any) => { n >= 0; n })`):
  - `g := (x: nat)<decides> => { tuple[x]; pos(0) }`: violated, "may
    error" with `g[()]` → unknown (`g[()]` does error; the grid still
    reports it).
  - `g := (x: nat)<succeeds> => { int[x]; 1 }`: violated, "may fail" with
    `g[()]` → unknown, and the grid has no violation for `g[()]`.
  - the same under `<decides>`: proved → unknown.
  - `f := (x: nat)<decides> => { tuple[x]; (check<succeeds>{ fail } | 1)
    }`: violated, "may error" with `f[()]` → unknown.
  - `other := ((n: any) => { n >= 0; n }); nat := (n: other)<decides>: int => n`:
    `nat` is unknown, so `f := (x: nat)<succeeds> => 1`, unknown before
    (`declaration-waits`), also lists `unverified-callee`.
  - `runsOver` for `f := (x: nat)<succeeds> => fail` on `()`: one
    violation → none.
  - my round 2 and 4 tests list `held-ending` beside their reasons.
    No row of the table changed, and no function of the catalog, the guide's
    snippets or the worlds figure has any of the four reasons.
- **Kept, against the letter of the decision:** on the grid a call that
  errors is still a violation, matches unfinished or not. The grid holds
  only proved functions to runs, and a proved function whose call errors
  is wrong whatever the verification could read.

## Review round 7: findings as fixed

- **1. An example ran another closure.** `callAtEnd` put the lambda itself
  at the program's end, where a later `exists k` shadowed a capture: `k :=
  1; f := (x: (n => if (n = k) then { () + 1 } else { n }))<succeeds> =>
  1; exists k { k = 0; f[0] }` confirmed "may get stuck" with `f[0]`,
  which returns (it is `f[1]` that is stuck). Fixed the robust way, for
  the plain and the checked run and so for the grid: the closure is made
  right after the function's definition, bound to a name no source can
  write (`'called`), and the end calls that name. Declining confirmation
  on a shadowed free variable was the alternative; the alias needs no
  analysis of scopes, and also covers the function's own name being
  shadowed. Test: "calls the function's own closure for an example,
  whatever is shadowed where the call is put (round 7, 1)".
- **2. The specification** still listed the count of no result on an
  argument the matches never finish on among the grid's violations; it now
  says that only an alternative whose matches passed supplies a count.

## Review round 8: findings as fixed

- **1. A false "proved": the copy with the evidence was merged away.** A
  fork copies its branch's verifications, and `verificationsIn` reported a
  copy once where another had the same ids, statuses, counts and
  assumptions. With a capture bound by two branches (`k = (0 | 1)`), the
  copy for `k = 1` had `bindsAcrossCheck` and the copy for `k = 0` did
  not; both ended "failed", the first one seen was kept, and `f` read
  proved while the program errors. `foundTheSame` now compares the whole
  outcome of every world (as text, the function terms relied on by
  identity), so a field the reading rests on cannot be left out, a later
  one included. Looked at for the same fault: nothing else drops or merges
  worlds or copies (forks replace a branch by its children, which copy
  `rigidWaits`; finished searches stay on their branch; `readWorlds`
  merges only equal unknown reasons, `evidenceIn` only groups worlds of
  one finding).
- **2. The example's call replaced the last expression.** `exists c { f :=
  …c…; c = 0 }` confirmed "may get stuck" with `f[0]`, which returns once
  `c = 0` has run. The last expression is now kept and run before the
  call. Where it has no result the call takes its place, as before (the
  one existing expectation that needs it: "this function fails" with
  `f[0]` in a program ending in `f[1]`). The grid's programs end in `0`.
- Tests: the last two of "the check is verify's, the ending is the run's".
  No existing expectation changed.

## Review round 9: the fallback of round 8 is removed

Round 8 put the call in place of a last expression with no result, on the
ground that nothing it binds outlives it. Wrong: `finish := (u => { c = 0;
all{f[0]}; fail }); finish[0]` binds `c` before it fails, and the call
made without it confirmed "may get stuck" with `f[0]`, which returns
there. Decided: no fallback. The last expression is always kept, and where
it leaves no branch to call in, the finding is unconfirmed. One existing
test changed its program, not its assertion: "marks a finding no argument
was found for…" in `src/verdicts.test.ts` ended in `f[1]`, a call with no
result, and now ends in `0`, so "this function fails" still has `f[0]`.
Test: the end of "runs the program's last expression before an example's
call (round 8, 2)".
