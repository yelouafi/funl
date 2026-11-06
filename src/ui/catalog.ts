import type { examples } from "../examples.ts";

export type ExampleId = keyof typeof examples;

export interface ExampleInfo {
  readonly id: ExampleId;
  readonly title: string;
  readonly concept: string;
  readonly description: string;
  readonly source: string;
  readonly insight: string;
}

export const catalog: readonly ExampleInfo[] = [
  {
    id: "constrainedSum",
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
  },
  {
    id: "sharedChoice",
    title: "Shared choice",
    concept: "One choice, shared value",
    description: "Two references to x share the same decision.",
    source: `x := (1 | 2);
(x, x)`,
    insight:
      "A branch binds x once. Reusing x does not choose again, so the answers are (1, 1) and (2, 2), never a mixed pair.",
  },
  {
    id: "reverseIndex",
    title: "Reverse indexing",
    concept: "Finding an unknown input",
    description: "Find every position containing the value 10.",
    source: `exists i {
  10 = (10, 20, 10)[i];
  i
}`,
    insight:
      "An unknown index explores the tuple’s finite domain. Each branch checks a position; indices 0 and 2 return 10.",
  },
  {
    id: "delayedFunctionChoice",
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
      "The call to f may introduce a choice. The later choice for b waits until f is known, preserving the order of the results.",
  },
];

export function findExample(id: string): ExampleInfo {
  const example = catalog.find((item) => item.id === id);
  if (example === undefined) throw new Error(`Unknown example: ${id}`);
  return example;
}
