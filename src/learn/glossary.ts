/**
 * Terms the guide leans on, for the reader who knows the lambda calculus and
 * type systems but not logic programming or program analysis. `also` says
 * what the term means in funl in particular.
 */
export interface Entry {
  readonly term: string;
  readonly means: string;
  readonly also?: string;
}

export const glossary = {
  logicVariable: {
    term: "logic variable",
    means:
      "A variable that stands for one value we don't know yet. It's never assigned: equations constrain it until a single value fits, and from then on it is that value everywhere.",
    also: "In funl, `exists x { … }` makes one. The machine calls it a cell. In this guide an unbound one shows as `?` in the bindings of a branch, and as a dashed chip with its name elsewhere.",
  },
  unification: {
    term: "unification",
    means:
      "Solving `a = b` by finding what the unknowns on both sides must be: an unknown takes the other side, tuples are solved item by item, and two different integers have no solution.",
    also: "In funl every value moves by unification, including the result of a function reaching its caller.",
  },
  occursCheck: {
    term: "occurs check",
    means:
      "Refusing to bind an unknown to a term containing itself, as in `x = (x,)`, since no finite value satisfies it. Essential Verse has none: `x = (x,)` stays unsolved, and funl holds it, stuck, until `x` gets a value elsewhere. (As a statement, `x` is first a tuple of a new part, and only that part waits.)",
  },
  suspension: {
    term: "suspension",
    means:
      "Work that can't run yet because an input is unknown stays pending instead of failing or guessing, and resumes when the input arrives (logic programming calls this residuation).",
    also: "`x + 1` with `x` unknown suspends. It never searches the integers for an `x`.",
  },
  stuck: {
    term: "stuck",
    means:
      "A branch with pending work and nothing runnable: something waits on an unknown that no equation will ever bind, or an operation was given a value it has no rule for, as `(1, 2) + 1`. It is not a failure (there's no contradiction) and it's not an answer either.",
    also: 'Verify has a verdict for it: a function with a world that can\'t finish "may get stuck".',
  },
  failure: {
    term: "failure",
    means:
      "An expression that gives no value: a false comparison, an equation with no solution, or `fail`. It is the empty result, not an exception: the alternatives next to it just go on.",
  },
  choice: {
    term: "choice",
    means:
      "`a | b` gives the results of `a`, then those of `b`. An expression denotes a sequence of values, choice concatenates sequences, and failure is the empty one.",
  },
  branch: {
    term: "branch",
    means:
      "One alternative being explored, with its own copy of the bindings and its own list of pending work. A choice replaces a branch with one per alternative, in order.",
  },
  store: {
    term: "store",
    means:
      "A branch's map from logic variables to what is known of them: unbound, bound to a value, or linked to another variable.",
  },
  task: {
    term: "task",
    means:
      "A unit of pending work in a branch: code still to evaluate, or a primitive operation waiting for operands, together with where its value must go.",
  },
  destination: {
    term: "destination",
    means:
      "Where a task's value goes: a value or a logic variable that the result is unified with. Delivering a result is an equation, never an overwrite.",
  },
  rigid: {
    term: "rigid",
    means:
      "A variable we can read but can't bind from where we stand. An equation that would need to bind it waits instead.",
    also: "Inside `all`, `one`, `if`, `for` and `f(x)`, the unknowns of the enclosing code are rigid. Otherwise a search could leak a guess out of an alternative that later fails.",
  },
  search: {
    term: "search",
    means:
      "A nested run of the machine over a body's alternatives, whose outcome is one value for the enclosing branch: all the results (`all`), the first (`one`), which body to take (`if`), or one success at a time (`for`).",
  },
  commit: {
    term: "commit",
    means:
      "A search settling on an outcome: its bindings and writes are copied into the enclosing branch, and the alternatives it did not need are pruned for good.",
  },
  core: {
    term: "core",
    means:
      "The small language the machine runs after the parser removes sugar: `exists`, equations, sequences, choice, the searches, primitive operations and calls.",
    also: "The debugger's Core checkbox prints it.",
  },
  anf: {
    term: "A-normal form",
    means:
      "A form where every operand is a name or a literal: `f(g(x))` becomes `t := g(x); f(t)`. It fixes the order of evaluation and gives every intermediate value a name.",
  },
  vc: {
    term: "Verse calculus (VC)",
    means:
      "The calculus of the VC paper (Augustsson et al., ICFP 2023), the earlier core of Verse, given by rewrite rules. Lambda calculus plus existentials, equations, choice, `one` and `all`.",
  },
  essentialVerse: {
    term: "Essential Verse",
    means:
      "The latest version of Verse by its authors, and what this guide means by Verse: terms that are both expressions and patterns, effects on functions, two call forms, and a verifier. It is defined by their Haskell rewriter on GitHub (the reference rewriter) and the lecture notes. Not to be confused with the VC paper's earlier calculus, or with shipped Verse, the language Epic released in UEFN.",
  },
  partialIdentity: {
    term: "partial identity",
    means:
      "A function that either returns its argument unchanged or doesn't return: `λx. if P(x) then x else fail`. In other words, a predicate packaged as a function.",
    also: "funl's built-in types are. `int[3]` is `3`; `int[(1, 2)]` fails. A type you write needn't be one: `abs` returns the absolute value.",
  },
  narrowing: {
    term: "narrowing",
    means:
      "Calling a function on an unknown argument by trying each value its domain allows, so the call binds the argument as well as giving a result.",
    also: "In funl, `xs[i]` with `i` unknown forks over the positions of `xs`, and so does a call to `(x := (1 | 2)) => …` over 1 and 2. A domain like `int` doesn't narrow: its check just waits.",
  },
  refinementType: {
    term: "refinement type",
    means:
      "A base type narrowed by a predicate, `{ x: int | x ≥ 0 }`. Checking one means proving the predicate, usually by handing implications to a solver.",
    also: "funl has no syntax for them: a function like `nat` is the predicate, and verify shows that its checks can't fail where nothing would catch the failure.",
  },
  contract: {
    term: "contract",
    means:
      "A check that can't be done when a function arrives, so it's attached to the function instead: a wrapper that checks each argument on the way in and each result on the way out (Findler and Felleisen, 2002).",
  },
  curryHoward: {
    term: "propositions as types",
    means:
      "Reading a type as a proposition and a program of that type as its proof. A total function `A → B` proves that A implies B.",
    also: "Here the proposition is the effect: `(n: nat)<succeeds>: nat` claims that for every natural the body gives exactly one result, and that it is a natural. The body isn't the proof though, verify has to find one.",
  },
  proofChecker: {
    term: "proof checker",
    means:
      "A program that is given a claim together with its proof, and only verifies that each step of the proof is allowed. It doesn't have to be clever, so it can be small.",
    also: "The kernel of Coq is one. funl has none: verify keeps no proof that could be checked again.",
  },
  prover: {
    term: "prover",
    means:
      "A program that is given only a claim and searches for a proof of it. It may find one, find a counterexample, or give up.",
    also: 'Verify is one, and so is an SMT solver. Prolog is one too, for the claim "this query has an answer".',
  },
  count: {
    term: "count",
    means:
      "How many results an expression can give, as a range `min..max`. `0..0` is fails, `0..1` decides, `1..1` succeeds, `0..∞` iterates. That's the property verify cares about.",
  },
  effect: {
    term: "effect",
    means:
      "What running an expression may do besides returning one value. In Verse the first effect is cardinality: may it fail, may it give several results.",
    also: "`<succeeds>` is exactly one result, and what a function with no effect written claims. `<decides>` is at most one, `<iterates>` any number, `<fails>` none. `<reads>`, `<writes>`, `<allocates>` are the heap effects.",
  },
  failureContext: {
    term: "failure context",
    means:
      "A place where failing is allowed because something consumes it: an `if` or `for` condition, the body of `one`, `all` or `check`. Outside one, a failure propagates to the caller. `one` still fails when its whole body does.",
  },
  ground: {
    term: "ground",
    means: "A value with no unbound logic variable anywhere inside it.",
    also: "What verify proves holds for ground arguments. A call that passes an unbound logic variable is checked again where it is made. A skolem is ground: we don't know its value, but it holds no logic variable.",
  },
  skolem: {
    term: "skolem",
    means:
      "A constant: some fixed value you know nothing about, and that you can't choose. To prove `∀x. P(x)`, prove `P(c)` for a fresh `c`. It's the opposite of a logic variable, which stands for `∃x` and may be bound.",
    also: "Verify runs a function on a skolem argument. It's a value of the machine: nothing can bind it, so an equation `u = 3` on it is a test, and what is known about it is kept in the world, not in the value. The debugger draws it as `⟨x⟩`.",
  },
  symbolicExecution: {
    term: "symbolic execution",
    means:
      "Running a program on symbols instead of values. A branch on a symbol forks the run, and each fork records the assumption it took.",
    also: "This is what verify does, on the real machine: the symbols are skolems and the forks are worlds.",
  },
  pathCondition: {
    term: "path condition",
    means:
      "The conjunction of the assumptions one symbolic run has made so far. A run whose path condition is unsatisfiable describes no real input and is discarded.",
    also: "In funl it's what a world assumes: facts about the integer skolems, what each skolem may still be (integer, tuple, function, reference), the items of a skolem tuple, and whether a `<decides>` call returned. A finding shows it as `when x ≤ 0`.",
  },
  world: {
    term: "world",
    means:
      "One copy of a verification: the whole state of the machine running the function on a skolem, together with what this copy assumes about it.",
    also: "A test that the assumptions don't settle replaces the world with 2 copies, one per answer. The function is proved when every world left keeps the effect.",
  },
  discharged: {
    term: "discharged",
    means:
      "Said of a world that is thrown away because what it assumes can't hold together: no argument takes it, so it has nothing to say about the function.",
    also: "A world is also discharged when a callee's declared range rejects the result skolem of a call. That one is relative: it stands for no run only as long as the callee keeps its declaration.",
  },
  takenByDeclaration: {
    term: "taken by declaration",
    means:
      "Using what a function declares in place of running its body: the call gives the count its effect says, and its result is a fresh skolem that its range accepts.",
    also: "Verify does it for a callee with a range (unless it's `<iterates>`), for an ascribed value an inlined callee's body gives (`:int = z`), for the function skolem behind a function type, and for a recursive call (by induction, on the same condition). The caller is then proved relative to that declaration.",
  },
  opaque: {
    term: "opaque",
    means:
      "Said of a callee whose body a caller's verification doesn't look at: only its declaration counts. The authors' slides call the other kind transparent.",
    also: "In funl a callee with a range is opaque (unless it's `<iterates>`), its calls are taken by declaration. One with no range is transparent, its calls are inlined, but a value it ascribes (`:int = z` at the end of its body) is opaque too.",
  },
  differenceConstraint: {
    term: "difference constraint",
    means:
      "A bound on the difference of two variables, `x − y ≤ k`. `x < y` is `x − y ≤ −1` over the integers; a constant is a difference with a variable fixed to 0.",
  },
  zone: {
    term: "zone",
    means:
      "A set of difference constraints kept as a matrix of the tightest bound between every pair (a difference-bound matrix). Tightening is an all-pairs shortest-path closure.",
  },
  negativeCycle: {
    term: "negative cycle",
    means:
      "Reading `x − y ≤ k` as an edge of weight k, a cycle sums to a bound on `x − x`. If the sum is negative the constraints say `0 < 0`: no integers satisfy them.",
  },
  entails: {
    term: "entails",
    means:
      "Facts entail a claim when every assignment satisfying the facts satisfies the claim. Equivalently, the facts plus the claim's negation are unsatisfiable.",
  },
  sound: {
    term: "sound",
    means:
      "Never wrong in the direction that matters: if a function is reported proved, no run that ends breaks its effect. The price to pay is conservatism, i.e. flagging some programs that are in fact fine.",
  },
  partialCorrectness: {
    term: "partial correctness",
    means:
      "A guarantee about runs that finish: if the call returns, it returns what was promised. A call that loops forever breaks nothing.",
  },
  inductionHypothesis: {
    term: "induction hypothesis",
    means:
      "Assuming the claim for the recursive calls while proving it for the body. The argument works for partial correctness: a run that ends made finitely many steps, each recursive call in it is a shorter run, and the claim is only used on those.",
  },
  contravariant: {
    term: "contravariant",
    means:
      "Function types flip direction on arguments: a function fits `(:int) => …` only if it accepts every int, so a function with a smaller domain doesn't fit.",
  },
  transactional: {
    term: "transactional",
    means:
      "Writes that happen only if the computation they belong to succeeds. A failing alternative leaves no trace in the heap.",
  },
  heap: {
    term: "heap",
    means: "A branch's map from references to their current values.",
  },
  closure: {
    term: "closure",
    means:
      "A function value, created when a run evaluates a function definition: its code together with the variables it captured there. One definition may create many closures, or none.",
  },
  mfun: {
    term: "MFUN",
    means:
      "Verse's rule for matching a value against a function term `(at) => bt`: wrap the value so that each call matches its argument against `at`, calls it, and matches the result against `bt`.",
  },
  normalizing: {
    term: "normalizing",
    means:
      "An evaluation strategy that reaches a result whenever some order of the rewrite rules would.",
    also: "funl's leftmost scheduler isn't: endless work on the left starves a failure on the right.",
  },
} satisfies Record<string, Entry>;

export type GlossaryKey = keyof typeof glossary;
