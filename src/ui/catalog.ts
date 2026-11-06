import type { examples } from "../examples.ts";

export type ExampleId = keyof typeof examples;
export type ExampleGroup =
  | "Values and constraints"
  | "Choices"
  | "Information and functions"
  | "Putting it together";

export const exampleGroups: readonly ExampleGroup[] = [
  "Values and constraints",
  "Choices",
  "Information and functions",
  "Putting it together",
];
export const initialExampleId: ExampleId = "value";

export interface ExampleInfo {
  readonly id: ExampleId;
  readonly group: ExampleGroup;
  readonly title: string;
  readonly concept: string;
  readonly description: string;
  readonly source: string;
  readonly insight: string;
  readonly expectedStatus: "complete" | "stuck";
  readonly expectedAnswers: readonly string[];
}

export const catalog: readonly ExampleInfo[] = [
  {
    id: "value",
    group: "Values and constraints",
    title: "A value",
    concept: "Stepping and results",
    description: "Start with a program that produces one number.",
    source: "42",
    insight:
      "Step to watch the value become the program result. The branch succeeds once its pending work is empty.",
    expectedStatus: "complete",
    expectedAnswers: ["42"],
  },
  {
    id: "binding",
    group: "Values and constraints",
    title: "Bind and calculate",
    concept: "Named values",
    description: "Give a value a name, then use it in arithmetic.",
    source: `x := 7;
x + 1`,
    insight:
      "Watch x become 7 in Bindings. The final expression uses that same value to calculate 8.",
    expectedStatus: "complete",
    expectedAnswers: ["8"],
  },
  {
    id: "contradiction",
    group: "Values and constraints",
    title: "Conflicting bindings",
    concept: "Equality is a constraint",
    description: "Require one variable to be both 1 and 2.",
    source: `exists x {
  x = 1;
  x = 2;
  x
}`,
    insight:
      "The second equation cannot overwrite the first binding. It checks 1 against 2 and fails the branch, producing no answers.",
    expectedStatus: "complete",
    expectedAnswers: [],
  },
  {
    id: "tupleMatching",
    group: "Values and constraints",
    title: "Match a tuple",
    concept: "Unification supplies values",
    description: "Match two tuples with unknowns on opposite sides.",
    source: `exists x, y {
  (x, 3) = (2, y);
  (x, y)
}`,
    insight:
      "Tuple equality becomes a check for each corresponding pair. It supplies x = 2 from the right and y = 3 from the left.",
    expectedStatus: "complete",
    expectedAnswers: ["(2, 3)"],
  },
  {
    id: "orderedChoice",
    group: "Choices",
    title: "Two alternatives",
    concept: "Ordered choice",
    description: "A program can produce more than one answer.",
    source: "1 | 2",
    insight:
      "Watch one branch split into two. Each alternative runs in its own branch, and answers retain the left-to-right order.",
    expectedStatus: "complete",
    expectedAnswers: ["1", "2"],
  },
  {
    id: "sharedChoice",
    group: "Choices",
    title: "Shared choice",
    concept: "One choice, shared value",
    description: "Two references to x share the same decision.",
    source: `x := (1 | 2);
(x, x)`,
    insight:
      "A branch binds x once. Reusing x does not choose again, so the answers are (1, 1) and (2, 2), never a mixed pair.",
    expectedStatus: "complete",
    expectedAnswers: ["(1, 1)", "(2, 2)"],
  },
  {
    id: "independentChoices",
    group: "Choices",
    title: "Independent choices",
    concept: "Combining alternatives",
    description: "Choose x and y separately.",
    source: `x := (1 | 2);
y := (10 | 20);
(x, y)`,
    insight:
      "Compare with Shared choice: two separate choices create four combinations. Both y alternatives are explored for x = 1 before x = 2.",
    expectedStatus: "complete",
    expectedAnswers: ["(1, 10)", "(1, 20)", "(2, 10)", "(2, 20)"],
  },
  {
    id: "filteredChoice",
    group: "Choices",
    title: "Filter alternatives",
    concept: "Failure removes a branch",
    description: "Keep only choices greater than 1.",
    source: `x := (1 | 2 | 3);
x > 1;
x`,
    insight:
      "The comparison fails the x = 1 branch. The other branches survive in their original order; the comparison is a constraint, not a Boolean test.",
    expectedStatus: "complete",
    expectedAnswers: ["2", "3"],
  },
  {
    id: "aliases",
    group: "Information and functions",
    title: "Linked unknowns",
    concept: "Aliasing",
    description: "Link two unknowns before either has a value.",
    source: `exists x, y {
  x = y;
  y = 7;
  x
}`,
    insight:
      "The first equation links x and y. Once y becomes 7, x resolves to 7 too; no second assignment to x is needed.",
    expectedStatus: "complete",
    expectedAnswers: ["7"],
  },
  {
    id: "delayedAddition",
    group: "Information and functions",
    title: "Wait, then resume",
    concept: "Suspension",
    description: "Use x before a later equation supplies it.",
    source: `exists x, total {
  total = x + 1;
  x = 7;
  total
}`,
    insight:
      "Addition waits in place while x is unknown. Later work binds x to 7; the scheduler revisits the addition and computes 8.",
    expectedStatus: "complete",
    expectedAnswers: ["8"],
  },
  {
    id: "missingInput",
    group: "Information and functions",
    title: "An input never arrives",
    concept: "Stuck is different from failed",
    description: "Leave an operand unknown.",
    source: `exists x {
  x + 1
}`,
    insight:
      "Addition waits, but no remaining task can supply x. The machine becomes stuck. This is missing information, unlike the contradiction in Conflicting bindings.",
    expectedStatus: "stuck",
    expectedAnswers: [],
  },
  {
    id: "functionCall",
    group: "Information and functions",
    title: "Call a function",
    concept: "Parameters and function bodies",
    description: "Apply a small function to a known argument.",
    source: `increment := (n => n + 1);
increment(4)`,
    insight:
      "The call creates a fresh parameter n and binds it to 4. Watch the source highlight move from the call into n + 1 in the function body.",
    expectedStatus: "complete",
    expectedAnswers: ["5"],
  },
  {
    id: "tupleIndex",
    group: "Putting it together",
    title: "Index a tuple",
    concept: "A known index",
    description: "Select a tuple element by position.",
    source: "(10, 20, 10)[1]",
    insight:
      "Indices start at 0, so index 1 selects 20. Compare this known-index lookup with the unknown index in the next example.",
    expectedStatus: "complete",
    expectedAnswers: ["20"],
  },
  {
    id: "reverseIndex",
    group: "Putting it together",
    title: "Reverse indexing",
    concept: "Finding an unknown input",
    description: "Find every position containing the value 10.",
    source: `exists i {
  10 = (10, 20, 10)[i];
  i
}`,
    insight:
      "An unknown index explores the tuple’s finite domain. Each branch checks a position; indices 0 and 2 return 10. This search is supported specifically for tuple indexing, not general arithmetic inversion.",
    expectedStatus: "complete",
    expectedAnswers: ["0", "2"],
  },
  {
    id: "constrainedSum",
    group: "Putting it together",
    title: "Constrained sum",
    concept: "Suspension + choice",
    description: "Three possible pairs. One consistent answer.",
    source: `exists x, y, total {
  total = x + y;
  total = 12;
  (x, y) = ((1, 10)
          | (2, 10)
          | (2, 20));
  (x, y, total)
}`,
    insight:
      "Addition waits for x and y. Each choice gets its own bindings and a copy of that waiting computation. Only a sum of 12 survives.",
    expectedStatus: "complete",
    expectedAnswers: ["(2, 10, 12)"],
  },
  {
    id: "delayedFunctionChoice",
    group: "Putting it together",
    title: "Delayed function choice",
    concept: "Preserving result order",
    description: "An earlier call gets to choose first.",
    source: `exists f, a, b {
  a = f(0);
  b = (10 | 20);
  f = (ignored => (1 | 2));
  (a, b)
}`,
    insight:
      "The call to f may introduce a choice. The later choice for b waits until f is known, preserving the same answer order as Independent choices.",
    expectedStatus: "complete",
    expectedAnswers: ["(1, 10)", "(1, 20)", "(2, 10)", "(2, 20)"],
  },
];

export function findExample(id: string): ExampleInfo {
  const example = catalog.find((item) => item.id === id);
  if (example === undefined) throw new Error(`Unknown example: ${id}`);
  return example;
}
