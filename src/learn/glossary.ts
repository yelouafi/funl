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
      "Refusing `x = (x,)`: an unknown can't be bound to a term containing itself, since no finite value satisfies it.",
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
    also: "The debugger's Core checkbox and the X-ray figures here print it.",
  },
  anf: {
    term: "A-normal form",
    means:
      "A form where every operand is a name or a literal: `f(g(x))` becomes `t := g(x); f(t)`. It fixes the order of evaluation and gives every intermediate value a name.",
  },
  vc: {
    term: "Verse calculus (VC)",
    means:
      "The core calculus of Verse, given by rewrite rules in Augustsson et al., ICFP 2023. Lambda calculus plus existentials, equations, choice, `one` and `all`.",
  },
  essentialVerse: {
    term: "Essential Verse",
    means:
      "The authors' later, larger language: terms that are both expressions and patterns, effects on functions, two call forms, and a verifier. It is defined by their Haskell rewriter and the lecture notes.",
  },
  partialIdentity: {
    term: "partial identity",
    means:
      "A function that either returns its argument unchanged or doesn't return: `λx. if P(x) then x else fail`. In other words, a predicate packaged as a function.",
    also: "Every funl type is one. `int[3]` is `3`; `int[(1, 2)]` fails.",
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
      "How many results an expression can give, as a range `min..max`. `0..0` is fails, `0..1` decides, `1..1` succeeds. That's the property verify cares about.",
  },
  effect: {
    term: "effect",
    means:
      "What running an expression may do besides returning one value. In Verse the first effect is cardinality: may it fail, may it give several results.",
    also: "`<succeeds>` is exactly one result, `<decides>` at most one, `<fails>` none. `<reads>`, `<writes>`, `<allocates>` are the heap effects.",
  },
  failureContext: {
    term: "failure context",
    means:
      "A place where failing is allowed because something consumes it: an `if` or `for` condition, the body of `one`, `all` or `check`. Outside one, a failure propagates to the caller. `one` still fails when its whole body does.",
  },
  ground: {
    term: "ground",
    means: "A value with no unbound logic variable anywhere inside it.",
    also: "What verify proves holds for ground arguments. A call that passes an unbound logic variable is checked again where it is made. A skolem is ground: it's unknown to us, but it holds no logic variable.",
  },
  skolem: {
    term: "skolem",
    means:
      "An unknown constant: some fixed value you know nothing about, and that you can't choose. To prove `∀x. P(x)`, prove `P(c)` for a fresh `c`. It's the opposite of a logic variable, which stands for `∃x` and may be bound.",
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
    also: "In funl it's what a world assumes: facts about the unknown integers, what each unknown may still be (integer, tuple, function, reference), the items of an unknown tuple, and whether a `<decides>` call returned. A finding shows it as `when x ≤ 0`.",
  },
  world: {
    term: "world",
    means:
      "One copy of a verification: the whole state of the machine running the function on its unknown argument, together with what this copy assumes about the unknown.",
    also: "A test that the assumptions don't settle replaces the world with 2 copies, one per answer. The function is proved when every world left keeps the effect.",
  },
  discharged: {
    term: "discharged",
    means:
      "Said of a world that is thrown away because what it assumes can't hold together: no argument takes it, so it has nothing to say about the function.",
    also: "A world is also discharged when a callee's declared range rejects the unknown result of a call. That one is relative: it stands for no run only as long as the callee keeps its declaration.",
  },
  unrefuted: {
    term: "no finding",
    means:
      'What a function reads when running it on an unknown gave no verdict (a reference, a budget, a capture bound too late) and the analysis found nothing against it. It is not "proved": the analysis doesn\'t look for a stuck run.',
    also: 'The code calls this verdict `unrefuted`. Only the machine says "proved" and "stuck".',
  },
  takenByDeclaration: {
    term: "taken by declaration",
    means:
      "Using what a function declares in place of running its body: the call gives the count its effect says, and its result is a fresh unknown that its range accepts.",
    also: "Verify does it for a callee with a declared effect and range, for the unknown function behind a function type, and for a recursive call (by induction). The caller is then proved relative to that declaration.",
  },
  abstractInterpretation: {
    term: "abstract interpretation",
    means:
      "Running a program on descriptions of values (int, a range, a set of facts) so that one run stands for all concrete runs. Where runs meet, descriptions are joined; loops iterate to a fixpoint.",
    also: "funl's analysis (`infer.ts`) is one. Running, not the analysis, decides a declared count (`<succeeds>`, `<decides>`, `<fails>`). The analysis gives shapes, counts and signatures, the heap effects, and its findings where verify has no verdict.",
  },
  lattice: {
    term: "lattice",
    means:
      "A set of descriptions ordered by precision (one description is below another when it allows fewer values), where any two have a join and a meet. An analysis works in a lattice so that it always has a way to combine what it knows from two paths, and to narrow what it knows by a test.",
    also: "Here the descriptions are shapes: `int` is below `any`, `(int, int)` is below `[]int`, and the empty set is at the bottom. If you know subtyping, it's the same picture: `any` is the top type, the empty set is the bottom type, a join is the least common supertype and a meet is an intersection type. With 2 differences though: nobody declares the order (a shape is below another just because it holds fewer values), and the meet does most of the work here, since every equation is one.",
  },
  join: {
    term: "join",
    means:
      "The least description that covers two others: what is true on either path. For shapes it is union, for counts the enclosing range, for facts the ones both sides imply.",
  },
  meet: {
    term: "meet",
    means:
      "The greatest description inside two others: what both allow. An equation narrows each side to the meet of their shapes, and an empty meet means it can't hold.",
  },
  widening: {
    term: "widening",
    means:
      "Jumping to a coarse description when an iteration keeps growing, so that it ends: a count that grows 1, 2, 3 becomes `1..∞`.",
  },
  fixpoint: {
    term: "fixpoint",
    means:
      "An approximation that analyzing once more does not change. For a recursive function: assume a result for the recursive call, analyze the body, repeat with what you got until it stops moving.",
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
  summary: {
    term: "summary",
    means: "What a caller may assume about a function without looking inside.",
    also: "In funl the analysis computes one for each function that declares an effect: the shape of its results and their count. Verify uses it at a recursive call with no declared range, and only for the kind of the result (integer, tuple, function, reference).",
  },
  polyvariant: {
    term: "per argument shape",
    means:
      "Analyzing a function's body again for each distinct shape of argument and state of its captures, instead of once for all (polyvariance). `id[3]` is an int and `id[(1, 2)]` a pair, with no type variables.",
  },
  contravariant: {
    term: "contravariant",
    means:
      "Function types flip direction on arguments: a function fits `(:int) => …` only if it accepts every int, so a function with a smaller domain doesn't fit.",
  },
  allocationSite: {
    term: "allocation site",
    means:
      "The place in the source where a reference is made. The analysis treats every reference made there, by any call, as one abstract location.",
  },
  flowInsensitive: {
    term: "flow-insensitive",
    means:
      "Ignoring the order of statements: a location's content is everything ever written to it. It's coarse, but it stays true whatever order backtracking and searches give the writes.",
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
    means: "A function value: its code together with the variables it captured where it was made.",
  },
  mfun: {
    term: "MFUN",
    means:
      "Essential Verse's rule for matching a value against a function term `(at) => bt`: wrap the value so that each call matches its argument against `at`, calls it, and matches the result against `bt`.",
  },
  normalizing: {
    term: "normalizing",
    means:
      "An evaluation strategy that reaches a result whenever some order of the rewrite rules would.",
    also: "funl's leftmost scheduler isn't: endless work on the left starves a failure on the right.",
  },
} satisfies Record<string, Entry>;

export type GlossaryKey = keyof typeof glossary;
