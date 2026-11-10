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
      "The choice gives two results of shape `int | (int, int)`. `x + 1` needs an integer, so after it `x` is `int`, and the sum only decides: on the pair the machine is stuck, which the analysis counts as no result. Click `(1 | (2, 3))`, then the outer `exists`.",
  },
  product: {
    title: "Choice adds, sequence multiplies",
    source: `x := (1 | 2);\ny := (10 | 20);\n(x, y)`,
    focus: "y = (10 | 20)",
    watch:
      "Each choice is `2..2`. Statements in sequence multiply their counts, so the program is `4..4`: not one of Verse's three named effects, just a range.",
  },
  one: {
    title: "one caps a count",
    source: `xs := (3, 8, 9);\none { i := (0 | 1 | 2); y := xs[i]; y > 5; i }`,
    focus: "y > 5",
    watch:
      "Inside, three alternatives each decide: `0..3`. `one` keeps the first, so the whole is `decides`. The failing comparison is in a failure context; nothing outside can see how many alternatives failed.",
  },
  identity: {
    title: "Values keep their identity",
    source: `id := x => x;\nexists i { j := id[i]; (3, 7)[j] }`,
    focus: "(3, 7)[j]",
    watch:
      "The analysis unifies terms as the machine does, so it knows `j` is the same unknown as `i` after the call. Indexing a pair with an unknown index forks over both positions: `2..2`.",
  },
  generator: {
    title: "Recursion iterates to a fixpoint",
    source: `nat := n => (n | nat[n + 1]);\none { nat[0] }`,
    focus: "nat[0]",
    watch:
      "The recursive call starts as `no result`, which makes the body `1..1`. Fed back, the body is `2..2`, joined with the first guess to `1..2`, then `1..3`. On the next round the still-growing upper bound is widened to ∞. Click `nat` for the signature this gives the function.",
  },
  fact: {
    title: "An if is a failure context",
    source: `fact := n => if (n = 0) then { 1 } else { n * fact(n - 1) };\nfact(5)`,
    focus: "n = 0",
    watch:
      "`n = 0` decides, and the `if` around it succeeds: the condition's failure selects `else`. Nobody wrote a type, yet `fact` reads `(int)<succeeds> => int`.",
  },
  facts: {
    title: "Facts decide a comparison",
    source: `g := (x: int)<succeeds> => if (x > 5) then { x > 3; x } else { 0 };\ng[7]`,
    focus: "x > 3",
    watch:
      "`x > 5` alone decides. `x > 3` sits where `x ≥ 6` is known, so it succeeds. Click the `0` in the else: the negated condition, `x ≤ 5`, holds there.",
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
      "On the then path `y` is `x` and `x ≥ 1`; on the else path `y` is `1`. The paths' own bounds on `x` do not survive the join. What both imply does: `y ≥ 1`, so the comparison succeeds.",
  },
  heap: {
    title: "A reference holds every write",
    source: `var c := 0;\nset c = (1, 2);\nc`,
    focus: "read[c]",
    watch:
      "This run reads `(1, 2)`. The analysis says `int | (int, int)`: one abstract location per `var`, holding everything written there in any order. Coarse, and true however searches reorder the writes.",
  },
} satisfies Record<string, XRayProgram>;

export type XRayId = keyof typeof xray;
export const xrayPrograms: readonly XRayProgram[] = Object.values(xray);
