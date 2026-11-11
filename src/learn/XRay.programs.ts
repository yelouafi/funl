/** A program the X-ray figure opens on, the core node it selects first, and what to notice. */
export interface XRayProgram {
  readonly title: string;
  readonly source: string;
  /** The core text of the node selected at first. */
  readonly focus: string;
  readonly watch: string;
}

export const xray = {
  meet: {
    title: "A choice joins, an equation meets",
    source: `x := (1 | (2, 3));\nx + 1`,
    focus: "x + 1",
    watch:
      "The choice gives 2 results of shape `int | (int, int)`. But `x + 1` needs an integer, so after it `x` is `int`, and the sum only decides: on the pair the machine is stuck, which the analysis counts as no result. Note that the analysis doesn't follow each alternative on its own: it sees 2 results, each of which may or may not pass the sum, so the whole program gives `0..2`. Now click `(1 | (2, 3))`, then the outer `exists`.",
  },
  product: {
    title: "Choice adds, sequence multiplies",
    source: `x := (1 | 2);\ny := (10 | 20);\n(x, y)`,
    focus: "y = (10 | 20)",
    watch:
      "Each choice is `2..2`. Statements in sequence multiply their counts, so the program is `4..4`. That's not one of the 3 named effects of Verse, it's just a range.",
  },
  one: {
    title: "one caps a count",
    source: `xs := (3, 8, 9);\none { i := (0 | 1 | 2); y := xs[i]; y > 5; i }`,
    focus: "y > 5",
    watch:
      "Inside we have 3 alternatives and each one decides: `0..3`. `one` keeps the first, so the whole thing is `decides`. Observe that the failing comparison is in a failure context, so nothing outside can see how many alternatives failed.",
  },
  identity: {
    title: "Values keep their identity",
    source: `id := x => x;\nexists i { j := id[i]; (3, 7)[j] }`,
    focus: "(3, 7)[j]",
    watch:
      "The analysis unifies terms like the machine does, so it knows that `j` is the same unknown as `i` after the call. And indexing a pair with an unknown index forks over both positions: `2..2`.",
  },
  generator: {
    title: "Recursion iterates to a fixpoint",
    source: `nat := n => (n | nat[n + 1]);\none { nat[0] }`,
    focus: "nat[0]",
    watch:
      "Let's go step by step. The recursive call starts as `no result`, which makes the body `1..1`. Fed back, the body is `2..2`, joined with the first guess to `1..2`, then `1..3`. On the next round the upper bound is still growing, so it's widened to ∞. Click `nat` to see the signature this gives the function.",
  },
  fact: {
    title: "An if is a failure context",
    source: `fact := n => if (n = 0) then { 1 } else { n * fact(n - 1) };\nfact(5)`,
    focus: "n = 0",
    watch:
      "`n = 0` decides, and the `if` around it succeeds: the failure of the condition just selects `else`. Nobody wrote a type, and yet `fact` reads `(int)<succeeds> => int`.",
  },
  facts: {
    title: "Facts decide a comparison",
    source: `g := (x: int)<succeeds> => if (x > 5) then { x > 3; x } else { 0 };\ng[7]`,
    focus: "x > 3",
    watch:
      "The analysis keeps facts along a path too. `x > 5` alone decides. But `x > 3` sits where `x ≥ 6` is known, so it succeeds. Now click the `0` in the else: the negated condition, `x ≤ 5`, holds there.",
  },
  join: {
    title: "Where paths meet, common facts survive",
    source: `h := (x: int)<succeeds> => {
  y := if (x > 0) then { x } else { 1 };
  y >= 1;
  y
};
h[3]`,
    focus: "y >= 1",
    watch:
      "On the then path `y` is `x` and `x ≥ 1`. On the else path `y` is `1`. The bounds each path has on `x` don't survive the join. But what both imply does: `y ≥ 1`, so the comparison succeeds.",
  },
  forgets: {
    title: "A join forgets which one",
    source: `x := (1 | 2);\none { (x = 1; 10) | (x = 2; 20) }`,
    focus: "x = (1 | 2)",
    watch:
      "The machine gives exactly 2 answers here, `10` and `20`. But the analysis doesn't keep one `x` per alternative. After the choice it has a single `x`: an integer, with the facts `x ≥ 1` and `x ≤ 2`. So `x = 1` only decides, `x = 2` too, the `one` may fail, and the whole program comes out as `0..2`. Click the `one`, then the outer `exists`.",
  },
  cover: {
    title: "Two cases that cover",
    source: `h := (x: int)<succeeds> =>\n  one { (x > 5; 1) | (x <= 5; 2) };\nh[1]`,
    focus: "one { ( { x > 5; 1 } | { x <= 5; 2 } ) }",
    watch:
      "Each alternative decides, so the choice is `0..2` and the `one` around it is `decides`. The facts `x ≥ 6` and `x ≤ 5` are each known inside its own alternative, but nothing records that one of the 2 always holds. So the analysis reports that `h` may fail. Verify, which splits on `x > 5`, proves it.",
  },
  heap: {
    title: "A reference holds every write",
    source: `var c := 0;\nset c = (1, 2);\nc`,
    focus: "read[c]",
    watch:
      "This run reads `(1, 2)`. But the analysis says `int | (int, int)`: there's one abstract location per `var`, and it holds everything written there, in any order. It's coarse, but it stays true however the searches reorder the writes.",
  },
} satisfies Record<string, XRayProgram>;

export type XRayId = keyof typeof xray;
export const xrayPrograms: readonly XRayProgram[] = Object.values(xray);
