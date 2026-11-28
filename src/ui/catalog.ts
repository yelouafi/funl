import type { examples } from "../examples.ts";

export type ExampleId = keyof typeof examples;
export type ExampleGroup =
  | "Values and constraints"
  | "Choices"
  | "Information and functions"
  | "Putting it together"
  | "Local search"
  | "Outer variables"
  | "First result"
  | "Conditionals"
  | "Patterns and recursion"
  | "Loops with for"
  | "Order of work"
  | "Types as checks"
  | "References"
  | "Type annotations"
  | "Vars"
  | "Effects"
  | "Verify by running";

export const exampleGroups: readonly ExampleGroup[] = [
  "Values and constraints",
  "Choices",
  "Information and functions",
  "Putting it together",
  "Local search",
  "Outer variables",
  "First result",
  "Conditionals",
  "Patterns and recursion",
  "Loops with for",
  "Order of work",
  "Types as checks",
  "References",
  "Type annotations",
  "Vars",
  "Effects",
  "Verify by running",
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
  /** limited: the program never finishes, so a run stops at its step budget. */
  readonly expectedStatus: "complete" | "stuck" | "error" | "limited";
  readonly expectedAnswers: readonly string[];
  /**
   * The declared function, by position in the source, whose verification
   * the debugger steps when the example opens; absent for a plain run.
   */
  readonly verifies?: number;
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
    id: "stringMatching",
    group: "Choices",
    title: "Match a string",
    concept: "Strings are tuples of characters",
    description: "Keep the words that start with 'c', then append to them.",
    source: `word := ("cat" | "dog" | "cow");
exists a, b {
  word = ('c', a, b);
  "a " + word
}`,
    insight:
      "\"cat\" is the tuple ('c', 'a', 't'), so a tuple pattern matches it character by character. 'd' is not 'c', so the dog branch fails; in the others a and b get the last two letters. + appends two tuples, which is how strings join.",
    expectedStatus: "complete",
    expectedAnswers: ['"a cat"', '"a cow"'],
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
    source: `increment(n: int) := n + 1;
increment(4)`,
    insight:
      "The call creates a fresh parameter n, checks that 4 is an integer, and binds n to it. Watch the source highlight move from the call into n + 1 in the function body. As in Verse, f(x) checks that the call gives exactly one result: the call runs in a small search of its own, shown as check.",
    expectedStatus: "complete",
    expectedAnswers: ["5"],
  },
  {
    id: "checkedCall",
    group: "Information and functions",
    title: "Two ways to call",
    concept: "f[x] may fail; f(x) must succeed",
    description: "Call a function that fails for some arguments, both ways.",
    source: `positive(n: int)<decides> := { n > 0; n };
positive[5] | positive[-1] | positive(-1)`,
    insight:
      "Verse has two calls. f[x] is the plain call: it may fail, or give several results, like any expression. f(x) is check<succeeds>{f[x]}: its results are collected, and anything but exactly one leaves the check stuck, not failed: Essential Verse has no rule for a wrong count. So positive[-1] fails quietly, while positive(-1) is stuck, and the program with it. <decides> says positive may fail; without it, positive would be <succeeds>.",
    expectedStatus: "stuck",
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
    id: "tupleNarrowing",
    group: "Putting it together",
    title: "Index with an unknown",
    concept: "Narrowing",
    description: "Index a tuple with an index nobody gave.",
    source: "exists x { (4, 1, 7)[x] }",
    insight:
      "The rewrite slides call this rule BETA-T: an unknown index becomes a choice of every position, (x = 0; 4) | (x = 1; 1) | (x = 2; 7). Step to watch the fork: each branch binds x and gives one element.",
    expectedStatus: "complete",
    expectedAnswers: ["4", "1", "7"],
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
    concept: "Choice order",
    description: "A stuck call lets a later choice go first.",
    source: `exists f, a, b {
  a = f[0];
  b = (10 | 20);
  f = ((ignored: any)<iterates> => (1 | 2));
  (a, b)
}`,
    insight:
      "f[0] waits for f. A stuck call is choice-free, as in Essential Verse, so b's choice splits first; each branch then binds f and calls it. f(0) would require exactly one result.",
    expectedStatus: "complete",
    expectedAnswers: ["(1, 10)", "(2, 10)", "(1, 20)", "(2, 20)"],
  },
  {
    id: "collectResults",
    group: "Local search",
    title: "Collect a search",
    concept: "Many alternatives, one value",
    description: "Search locally, then return one tuple to the caller.",
    source: `answers := all {
  x := (1 | 2 | 3);
  x > 1;
  x * 10
};
answers`,
    insight:
      "The alternatives live inside all. The outer branch continues once with (20, 30). Expand all search to inspect its branches.",
    expectedStatus: "complete",
    expectedAnswers: ["(20, 30)"],
  },
  {
    id: "collectDuplicates",
    group: "Local search",
    title: "Keep order and duplicates",
    concept: "Collecting is not a set operation",
    description: "Drop a failed alternative and retain both occurrences of 2.",
    source: "all { 2 | fail | 2 | 1 }",
    insight:
      "A failed alternative contributes no element. Successful alternatives retain their order and multiplicity, so the tuple is (2, 2, 1).",
    expectedStatus: "complete",
    expectedAnswers: ["(2, 2, 1)"],
  },
  {
    id: "collectEmpty",
    group: "Local search",
    title: "An empty search",
    concept: "Failure becomes an empty tuple",
    description: "Finish a local search with no successful alternatives.",
    source: "all { fail }",
    insight:
      "The inner branch fails, but all succeeds with (). The program has one answer: an empty tuple. This differs from fail on its own, which has no answers.",
    expectedStatus: "complete",
    expectedAnswers: ["()"],
  },
  {
    id: "collectNested",
    group: "Local search",
    title: "Search inside a search",
    concept: "Each all creates a boundary",
    description: "Collect two searches as two tuple values.",
    source: `all {
  all { 1 | 2 }
  | all { fail }
}`,
    insight:
      "The inner searches return (1, 2) and (). The outer search collects those two values into ((1, 2), ()); nested tuples are not flattened.",
    expectedStatus: "complete",
    expectedAnswers: ["((1, 2), ())"],
  },
  {
    id: "collectStuck",
    group: "Local search",
    title: "An unfinished search",
    concept: "A partial result is not a complete tuple",
    description: "One alternative succeeds; another still needs an input.",
    source: `all {
  1 | exists x { x + 1 }
}`,
    insight:
      "The search has found 1, but cannot complete while addition is waiting. all stays stuck instead of returning (1,). Compare this with An empty search, whose alternatives have all finished.",
    expectedStatus: "stuck",
    expectedAnswers: [],
  },
  {
    id: "collectOuterInput",
    group: "Outer variables",
    title: "Read an outer input",
    concept: "Rigid outer variables",
    description: "Use a known input without choosing a new value for it.",
    source: `offset := 10;
all {
  x := (1 | 2);
  x + offset
}`,
    insight:
      "offset is declared outside all and marked outer in the inner inspector. Each inner branch reads the same 10; only its local x is chosen.",
    expectedStatus: "complete",
    expectedAnswers: ["(11, 12)"],
  },
  {
    id: "collectWaitForOuter",
    group: "Outer variables",
    title: "Wait for an outer input",
    concept: "Information crosses inward",
    description: "Suspend the search until an enclosing equation supplies x.",
    source: `exists x, answers {
  answers = all { x + 1 };
  x = 10;
  answers
}`,
    insight:
      "Addition waits inside all. The enclosing branch continues to x = 10, then the same inner task resumes and produces 11. No completed search work is replayed.",
    expectedStatus: "complete",
    expectedAnswers: ["(11,)"],
  },
  {
    id: "collectCheckOuter",
    group: "Outer variables",
    title: "Check an outer input",
    concept: "An inner equation cannot bind an outer unknown",
    description: "Wait for x, then discover that it is not 1.",
    source: `exists x, answers {
  answers = all { x = 1; 99 };
  x = 2;
  (x, answers)
}`,
    insight:
      "The inner x = 1 waits: x is rigid here. The outer equation supplies 2, so the inner check fails. all returns (), and the outer branch succeeds with (2, ()).",
    expectedStatus: "complete",
    expectedAnswers: ["(2, ())"],
  },
  {
    id: "collectOuterChoices",
    group: "Outer variables",
    title: "Outer choices wake a search",
    concept: "Separate outer branches, separate searches",
    description: "Give each copy of a waiting search a different outer value.",
    source: `exists x, answers {
  answers = all { x = 1; 99 };
  x = (1 | 2);
  (x, answers)
}`,
    insight:
      "The outer choice copies the waiting search. For x = 1 it collects (99,); for x = 2 it collects (). Bindings and progress remain isolated between those copies.",
    expectedStatus: "complete",
    expectedAnswers: ["(1, (99,))", "(2, ())"],
  },
  {
    id: "collectMapTuple",
    group: "Outer variables",
    title: "Map over a supplied tuple",
    concept: "A function with local search",
    description: "Enumerate a tuple's positions and collect transformed values.",
    source: `map(f: any, xs: any) := all {
  exists i {
    item := xs[i];
    f(item)
  }
};
map(((n: int) => n * 10), (2, 4))`,
    insight:
      "f and xs are inputs from outside all. Its local unknown i enumerates the tuple positions; each call produces a value that all collects in order.",
    expectedStatus: "complete",
    expectedAnswers: ["(20, 40)"],
  },
  {
    id: "firstMatching",
    group: "First result",
    title: "First matching answer",
    concept: "Ordered early commitment",
    description: "Keep the first successful alternative and prune the rest.",
    source: `one {
  x := (1 | 2 | 3);
  x > 1;
  x
}`,
    insight:
      "1 fails the comparison. 2 succeeds, so one returns 2 and prunes the alternative 3. Unlike all, the result is a value rather than a tuple.",
    expectedStatus: "complete",
    expectedAnswers: ["2"],
  },
  {
    id: "firstEmpty",
    group: "First result",
    title: "No successful answer",
    concept: "Failure crosses the search boundary",
    description: "An exhausted one search fails its enclosing branch.",
    source: "one { fail }",
    insight:
      "There is no answer to choose. one fails; all { fail } would instead succeed with the empty tuple ().",
    expectedStatus: "complete",
    expectedAnswers: [],
  },
  {
    id: "firstCommitted",
    group: "First result",
    title: "Commit before a later constraint",
    concept: "Discarded choices cannot reopen",
    description: "A later failure cannot ask one for its next answer.",
    source: `x := one { 1 | 2 };
x > 1;
x`,
    insight:
      "one commits to 1 and prunes 2. The later comparison fails the program; it cannot retry the discarded answer. Move the comparison inside one to make it part of the search.",
    expectedStatus: "complete",
    expectedAnswers: [],
  },
  {
    id: "firstWaitForOuter",
    group: "First result",
    title: "Wait before taking a fallback",
    concept: "An earlier answer has priority",
    description: "Wait for an outer input before deciding which answer wins.",
    source: `exists x {
  answer := one { (x = 1; 10) | 99 };
  x = 2;
  answer
}`,
    insight:
      "The first alternative waits because x is rigid. The enclosing equation supplies 2, so x = 1 fails and the fallback 99 wins. Supplying 1 instead would select 10 and prune 99.",
    expectedStatus: "complete",
    expectedAnswers: ["99"],
  },
  {
    id: "firstStuck",
    group: "First result",
    title: "An unresolved first alternative",
    concept: "Waiting is not failure",
    description: "A ready fallback cannot overtake an earlier unknown.",
    source: `exists x {
  one { (x = 1; 10) | 99 }
}`,
    insight:
      "No equation supplies x, so the earlier alternative stays unresolved. one cannot select 99 or prune either alternative. This is stuck computation, not an empty search.",
    expectedStatus: "stuck",
    expectedAnswers: [],
  },
  {
    id: "firstShortCircuit",
    group: "First result",
    title: "Skip an unfinished alternative",
    concept: "The remaining search is unnecessary",
    description: "Return the first answer without evaluating the rest.",
    source: `one {
  42 | (exists x { x + 1 })
}`,
    insight:
      "42 wins before the second alternative runs. The pruned branch retains its pending task for inspection. With all, the unknown x would block collection; one would also skip a divergent later alternative.",
    expectedStatus: "complete",
    expectedAnswers: ["42"],
  },
  {
    id: "conditionChoice",
    group: "Conditionals",
    title: "A condition that fails",
    concept: "Success, not booleans",
    description: "Select a body by whether a condition succeeds.",
    source: `x := 7;
if (x = 0) then { 10 } else { 20 }`,
    insight:
      "The condition is checked in its own search, where x is an outer input that it cannot bind. 7 does not match 0, so the condition fails and if runs else.",
    expectedStatus: "complete",
    expectedAnswers: ["20"],
  },
  {
    id: "conditionWaits",
    group: "Conditionals",
    title: "Wait before deciding",
    concept: "Unknown is not false",
    description: "A condition on an unknown input waits instead of taking else.",
    source: `exists x {
  answer := if (x = 0) then { 10 } else { 20 };
  x = 7;
  answer
}`,
    insight:
      "While x is unknown, the condition cannot tell, so if waits rather than guessing else. x = 7 supplies the input; the check fails and else gives 20.",
    expectedStatus: "complete",
    expectedAnswers: ["20"],
  },
  {
    id: "conditionFinds",
    group: "Conditionals",
    title: "Use what the condition found",
    concept: "Condition variables scope over then",
    description: "Search inside the condition, then use its first success.",
    source: `xs := (3, 8, 9);
if (i := (0 | 1 | 2); y := xs[i]; y > 5) then { (i, y) } else { 0 }`,
    insight:
      "The condition searches like one: position 0 fails y > 5, position 1 succeeds. if commits to it, prunes position 2, and runs then with i and y from that success.",
    expectedStatus: "complete",
    expectedAnswers: ["(1, 8)"],
  },
  {
    id: "conditionBodyChoice",
    group: "Conditionals",
    title: "The body keeps its choices",
    concept: "Only the condition commits",
    description: "A selected body can still produce several results.",
    source: `x := 4;
if (x > 1) then { x | x * 10 } else { 0 }`,
    insight:
      "if commits only to its decision. The then body runs in the enclosing branch, so its choice forks there and both results remain.",
    expectedStatus: "complete",
    expectedAnswers: ["4", "40"],
  },
  {
    id: "conditionNoFallback",
    group: "Conditionals",
    title: "A failing body",
    concept: "else is not a fallback",
    description: "Once the condition holds, a failing then body does not try else.",
    source: `x := 4;
if (x > 1) then { x > 9 } else { 0 }`,
    insight:
      "The condition holds, so if runs then. The body fails, and so does the branch: else is chosen only when the condition fails. Move x > 9 into the condition to choose by it.",
    expectedStatus: "complete",
    expectedAnswers: [],
  },
  {
    id: "patternMismatch",
    group: "Patterns and recursion",
    title: "A parameter pattern",
    concept: "Calls match their argument",
    description: "A tuple pattern names the parts of an argument, and constrains its shape.",
    source: `add(a: int, b: int) := a + b;
p := ((1, 2) | (3, 4, 5));
add[p]`,
    insight:
      "The call creates a and b and matches the argument against (a: int, b: int). (1, 2) fits; the three-item tuple cannot match a pair, so that call fails like any other failed equation. add(p) would leave the call stuck instead.",
    expectedStatus: "complete",
    expectedAnswers: ["3"],
  },
  {
    id: "recursiveFactorial",
    group: "Patterns and recursion",
    title: "Recursion with if",
    concept: "Each call has its own variables",
    description: "A function that calls itself until its condition holds.",
    source: `fact(n: int): int := if (n = 0) then { 1 } else {
  m := n - 1;
  r := fact(m);
  n * r
};
fact(3)`,
    insight:
      "Each call creates fresh n, m and r, and its own if. Calls nest until n = 0 holds; each multiplication waits for the result of the call below it. The range : int says what a call returns, which is what verify needs to take the recursive call by.",
    expectedStatus: "complete",
    expectedAnswers: ["6"],
  },
  {
    id: "recursiveRange",
    group: "Patterns and recursion",
    title: "A recursive generator",
    concept: "Recursion with choice",
    description: "A function whose results are the numbers from lo to hi.",
    source: `range(lo: int, hi: int)<iterates> := (lo <= hi; next := lo + 1; lo | range[next, hi]);
all { range[1, 3] }`,
    insight:
      "Each call offers lo, or the rest of the range. The guard lo <= hi fails once the range is empty, which ends the recursion. all collects the alternatives in order. A generator is <iterates>, any number of results, and is called with f[x]: f(x) would require exactly one result.",
    expectedStatus: "complete",
    expectedAnswers: ["(1, 2, 3)"],
  },
  {
    id: "infiniteFirst",
    group: "Patterns and recursion",
    title: "First from an infinite search",
    concept: "one stops at the first success",
    description: "Search an endless generator for the first square above 10.",
    source: `from(n: int)<iterates> := (next := n + 1; n | from[next]);
one { x := from[1]; sq := x * x; sq > 10; x }`,
    insight:
      "from never runs out of alternatives. one tries them in order and commits at 4, so the remaining infinite alternatives are pruned without running.",
    expectedStatus: "complete",
    expectedAnswers: ["4"],
  },
  {
    id: "infiniteAll",
    group: "Patterns and recursion",
    title: "Collecting an infinite search",
    concept: "all needs every alternative",
    description: "A guard on each result does not end the search.",
    source: `from(n: int)<iterates> := (next := n + 1; n | from[next]);
all { x := from[1]; x <= 3; x }`,
    insight:
      "1, 2 and 3 succeed, and every later alternative fails x <= 3, but nothing tells the machine that all of them will. all keeps trying, so the run stops at its step budget. Bound the generator instead, as range does.",
    expectedStatus: "limited",
    expectedAnswers: [],
  },
  {
    id: "forMap",
    group: "Loops with for",
    title: "A body per success",
    concept: "One success, one body",
    description: "Run a body once for each value the condition finds.",
    source: `for (x := (2 | 3 | 5)) { x + 1 }`,
    insight:
      "The condition is searched until its first success, x = 2, whose body runs into the first item. Only then does the for look for the next success, and so on until none remain; the items form one tuple.",
    expectedStatus: "complete",
    expectedAnswers: ["(3, 4, 6)"],
  },
  {
    id: "forFilter",
    group: "Loops with for",
    title: "Filtering in the condition",
    concept: "A failing alternative is skipped",
    description: "A check in the condition drops the values that fail it.",
    source: `for (x := (2 | 3 | 5); x > 2) { x + 1 }`,
    insight:
      "x = 2 fails x > 2, so that alternative of the condition fails and gets no body. Filtering needs nothing beyond failure.",
    expectedStatus: "complete",
    expectedAnswers: ["(4, 6)"],
  },
  {
    id: "forIndex",
    group: "Loops with for",
    title: "Iterating over a tuple",
    concept: "An unknown index forks",
    description: "Find every position whose item exceeds 4, without stating bounds.",
    source: `xs := (3, 8, 9);
for (exists i, x { x = xs[i]; x > 4 }) { (i, x) }`,
    insight:
      "With i unknown, xs[i] forks over the positions of xs. Both i and x are declared in the condition, so the body sees them. No loop bounds appear, so none can be off by one.",
    expectedStatus: "complete",
    expectedAnswers: ["((1, 8), (2, 9))"],
  },
  {
    id: "forBodyChoice",
    group: "Loops with for",
    title: "A body with choices",
    concept: "map, not flatMap",
    description: "Each body result is one item; its choices multiply the tuples.",
    source: `for (x := (10 | 20)) { x | x + 1 }`,
    insight:
      "The bodies run in the enclosing branch, so the first body's choice forks it before the condition finds x = 20. Each fork then continues the condition on its own, and the second body forks again. Each tuple picks one result per item: four tuples of two items, not one tuple of four.",
    expectedStatus: "complete",
    expectedAnswers: ["(10, 20)", "(10, 21)", "(11, 20)", "(11, 21)"],
  },
  {
    id: "forBodyFails",
    group: "Loops with for",
    title: "A failing body",
    concept: "Filter in the condition",
    description: "A check in the body fails the whole for.",
    source: `for (x := (1 | 2 | 3)) { x < 3; x }`,
    insight:
      "Only the condition filters. The body for x = 3 fails, and since every body runs in this branch, the whole for fails. Move x < 3 into the condition to skip 3 instead.",
    expectedStatus: "complete",
    expectedAnswers: [],
  },
  {
    id: "appendBackwards",
    group: "Order of work",
    title: "Split a list",
    concept: "Unknown arguments, known result",
    description: "Ask append which two lists join to make w.",
    source: `append(xs: any, ys: any)<iterates> :=
  (xs = (); ys) | (exists h, t { xs = (h, t); r := append[t, ys]; (h, r) });
rest := (2, ());
w := (1, rest);
exists a, b { w = append[a, b]; (a, b) }`,
    insight:
      "A list is nested pairs ending in (). With a and b unknown, each call offers both shapes of xs. Before each fork the machine tries the pending checks, such as (h, r) meeting the known result, on a copy: once a split is longer than w they fail, so the fork is skipped instead of recursing forever. The calls use append[…]: running backwards gives several results.",
    expectedStatus: "complete",
    expectedAnswers: ["((), (1, (2, ())))", "((1, ()), (2, ()))", "((1, (2, ())), ())"],
  },
  {
    id: "loopHidesFailure",
    group: "Order of work",
    title: "A loop hides a failure",
    concept: "Order is a strategy, not semantics",
    description: "A program that should fail, but whose failure our scheduler never reaches.",
    source: `// In VC this program fails: rules may apply in
// any order, and a fair strategy would reach
// fail. This machine always runs the leftmost
// task first, and loop[()] never finishes, so
// fail never gets a turn: the run stops at its
// step budget. Swap the two lines to see fail.
loop(u: any) := loop[u];
loop[()];
fail`,
    insight:
      "Running out of budget is not failure. VC calls a strategy normalizing if it finds a result whenever some order would; a fair one, taking turns between pending tasks, would reach fail. Leftmost-first keeps traces in source order, at the cost of programs like this.",
    expectedStatus: "limited",
    expectedAnswers: [],
  },
  {
    id: "typeIsFunction",
    group: "Types as checks",
    title: "A type is a function",
    concept: "Identity or failure",
    description: "Apply int and tuple to values of each kind.",
    source: `int[3] | int[(1, 2)] | tuple[(1, 2)]`,
    insight:
      "In Verse a type is a partial identity function: it returns its argument when the argument has the type, and fails otherwise. So checking a type is just a call, f[x], and a failed check is an ordinary failure. int((1, 2)) would be stuck.",
    expectedStatus: "complete",
    expectedAnswers: ["3", "(1, 2)"],
  },
  {
    id: "typeFilters",
    group: "Types as checks",
    title: "A type filters choices",
    concept: "A check after a choice",
    description: "Keep the alternatives that are integers.",
    source: `x := (1 | (2, 3) | 4);
int[x]`,
    insight:
      "Each branch checks its own x. The tuple branch fails like any failed equation, so only 1 and 4 remain: a type check filters exactly as x > 2 would.",
    expectedStatus: "complete",
    expectedAnswers: ["1", "4"],
  },
  {
    id: "typeWaits",
    group: "Types as checks",
    title: "A check waits",
    concept: "Unknown is not wrong",
    description: "Check that i is an integer before anything says which one.",
    source: `xs := (8, 4, 7);
exists i { int[i]; i > 0; xs[i] }`,
    insight:
      "With i unknown, int[i] neither fails nor guesses an integer: it waits, like i > 0. Then xs[i] forks over the positions, and in each branch both checks wake with i known. The Verse notes write this as i:int; i > 0; xs[i].",
    expectedStatus: "complete",
    expectedAnswers: ["4", "7"],
  },
  {
    id: "typeAsArgument",
    group: "Types as checks",
    title: "Types as arguments",
    concept: "Your own types",
    description: "Pass built-in and user-defined types to the same filter.",
    source: `keep(t: type, xs: any) := for (exists i, x { x = xs[i]; t[x] }) { x };
nat(n: any)<decides> := { int[n]; n >= 0 };
mixed := (3, (1, 2), -1, 5);
keep(int, mixed) | keep(nat, mixed)`,
    insight:
      "int is a value, so keep can take it as t. nat is an ordinary function that returns n or fails (<decides>), so it is a type too, and keep cannot tell the two apart. A type is whatever checks a value and returns it.",
    expectedStatus: "complete",
    expectedAnswers: ["(3, -1, 5)", "(3, 5)"],
  },
  {
    id: "refBasics",
    group: "References",
    title: "A reference",
    concept: "alloc, read, write",
    description: "Create a reference, read it, and write a new value.",
    source: `r := alloc(1);
x := read(r);
y := x + 1;
write(r, y);
read(r)`,
    insight:
      "Logical variables never change, but a reference can: alloc creates one holding 1, write replaces its value and returns (), and read sees the latest write. Reference operations run in program order. The References table shows the heap.",
    expectedStatus: "complete",
    expectedAnswers: ["2"],
  },
  {
    id: "refIfRollback",
    group: "References",
    title: "Failure undoes writes",
    concept: "Effects are transactional",
    description: "A write in a failing condition is not seen afterwards.",
    source: `r := alloc(0);
if (write(r, 1); fail) then { 1 } else { 2 };
read(r)`,
    insight:
      "The VC paper's own example. The condition writes 1 and then fails, so the if runs else, and the write is gone: read gives 0. The condition ran in its own branch, with its own copy of the heap, and that branch was discarded.",
    expectedStatus: "complete",
    expectedAnswers: ["0"],
  },
  {
    id: "refOneCommits",
    group: "References",
    title: "one keeps the winner's writes",
    concept: "Commit or discard",
    description: "Only the alternative one commits to keeps its writes.",
    source: `r := alloc(0);
one { (write(r, 1); fail) | write(r, 2) };
read(r)`,
    insight:
      "The first alternative writes 1 and fails, so its write is discarded with its branch. The second writes 2 and succeeds; one commits to it, and its heap replaces the enclosing branch's.",
    expectedStatus: "complete",
    expectedAnswers: ["2"],
  },
  {
    id: "refBranches",
    group: "References",
    title: "Alternatives take turns",
    concept: "A success hands on its heap",
    description: "Three alternatives each add one to the same counter.",
    source: `r := alloc(0);
x := (1 | 2 | 3);
n := read(r);
m := n + 1;
write(r, m);
m`,
    insight:
      "The alternatives run in order: each starts once the ones before it have finished, on the heap of the last one that succeeded, so the second reads 1 and the third 2. This is how Verse threads the store (VC Appendix F). A failed alternative's writes are dropped with its branch.",
    expectedStatus: "complete",
    expectedAnswers: ["1", "2", "3"],
  },
  {
    id: "refForBody",
    group: "References",
    title: "Bodies between successes",
    concept: "for takes one success at a time",
    description: "Each round reads the counter in the condition and adds its x in the body.",
    source: `r := alloc(0);
for (x := (1 | 2 | 3); n := read(r)) {
  m := n + x; write(r, m); n
}`,
    insight:
      "The condition finds one success, its body runs, and only then does the condition look for the next, as VC defines for through split (Appendix F). So x = 2 reads the 1 that the first body wrote, and x = 3 reads 3. The answer lists what each round's condition read.",
    expectedStatus: "complete",
    expectedAnswers: ["(0, 1, 3)"],
  },
  {
    id: "refEffectOrder",
    group: "References",
    title: "Writes keep program order",
    concept: "Effects wait their turn",
    description: "A later write waits for an earlier call that might write.",
    source: `exists f {
  r := alloc(0);
  f(r);
  write(r, 1);
  f = ((q: any) => write(q, 5));
  read(r)
}`,
    insight:
      "f(r) waits for f. The write after it could run, but f might write too, so it waits its turn. Once f is known, f(r) writes 5 and then write(r, 1) runs: read gives 1, as the program order says.",
    expectedStatus: "complete",
    expectedAnswers: ["1"],
  },
  {
    id: "refAllWrites",
    group: "References",
    title: "Writes inside all",
    concept: "all keeps the last heap",
    description: "A search keeps a running total; a failing alternative's write is dropped.",
    source: `r := alloc(0);
sums := all {
  x := (1 | 2 | 3);
  n := read(r); m := n + x; write(r, m);
  x < 3;
  m
};
total := read(r);
(sums, total)`,
    insight:
      "Inside all, alternatives take turns with the heap as they do at the top level, and when the search ends, the last success's heap becomes the enclosing branch's, as VC's split does. x = 3 writes 6 and then fails its check, so its write is dropped and the total is 3.",
    expectedStatus: "complete",
    expectedAnswers: ["((1, 3), 3)"],
  },
  {
    id: "annotDeclare",
    group: "Type annotations",
    title: "Declare with a type",
    concept: "x: t introduces x",
    description: "Declare i as an integer, with no value yet, then index with it.",
    source: `xs := (3, 7, 4);
i: int;
i > 0;
xs[i]`,
    insight:
      "i: int means i := :int, as in Essential Verse: i is int's result for a new unknown i'. int returns i' at once and only its check waits, so i and i' are one unknown. xs[i] forks over the positions, i > 0 cuts out position 0, and the waiting check wakes in each branch. The highlighted step is the annotation itself.",
    expectedStatus: "complete",
    expectedAnswers: ["7", "4"],
  },
  {
    id: "rewriteTrace",
    group: "Type annotations",
    title: "The rewrite slides' example",
    concept: "Waiting until y is known",
    description: "The program the rewrite slides reduce step by step, with their heap.",
    source: `x := 6;
y: int;
r := (y, 77);
y > 5;
y = x + 3;
r`,
    insight:
      "Compare with the slides' heap: x and r get their values first, while int's check and y > 5 wait on y. Then y = x + 3 binds y to 9, the waiting work wakes up, and r is (9, 77).",
    expectedStatus: "complete",
    expectedAnswers: ["(9, 77)"],
  },
  {
    id: "annotParameter",
    group: "Type annotations",
    title: "A typed parameter",
    concept: "Checked on entry",
    description: "A function whose parameter is annotated rejects a tuple.",
    source: `succ(x: int) := x + 1;
succ[3] | succ[(1, 2)]`,
    insight:
      "A parameter is matched against the argument: succ(x: int) := x + 1 means succ(x') := exists x { x = int[x']; x + 1 }, where x' is the argument. succ[(1, 2)] fails at the annotation, so the function's domain is the integers, as in Verse, where a call outside a function's domain fails.",
    expectedStatus: "complete",
    expectedAnswers: ["4"],
  },
  {
    id: "annotUserType",
    group: "Type annotations",
    title: "Your own type",
    concept: "Any check is a type",
    description: "Define nat with a typed parameter, then use it as a type.",
    source: `nat(n: int)<decides> := n >= 0;
double(k: nat) := k * 2;
double[3] | double[-1] | double[(1,)]`,
    insight:
      "nat returns its argument when it is a natural number and fails otherwise (<decides>), so it can annotate a parameter just like int. double[-1] fails in nat's comparison and double[(1,)] in nat's own int check.",
    expectedStatus: "complete",
    expectedAnswers: ["6"],
  },
  {
    id: "annotTypeParameter",
    group: "Type annotations",
    title: "A type as a parameter",
    concept: "Types are values",
    description: "One parameter is a type, and the others are annotated with it.",
    source: `swap(t: type, x: t, y: t) := (y, x);
swap[int, 1, 2] | swap[tuple, (), 3]`,
    insight:
      "A type is an ordinary value, so an annotation can name a parameter: x: t matches with whatever t the caller passed. This is shipped Verse's swap(t:type, x:t, y:t). The second call fails because 3 is not a tuple.",
    expectedStatus: "complete",
    expectedAnswers: ["(2, 1)"],
  },
  {
    id: "annotResult",
    group: "Type annotations",
    title: "A type's result",
    concept: "x: t binds t's result",
    description: "Annotate with a function that changes its argument.",
    source: `succ(n: int) := n + 1;
next(x: succ) := x;
next[3] | next[(1,)]`,
    insight:
      "x: t binds x to t's result, x = succ[x'], so next[3] gives 4 rather than 3. For a type that returns its argument, like int or tuple, the result is the argument. next[(1,)] fails inside succ's own int check.",
    expectedStatus: "complete",
    expectedAnswers: ["4"],
  },
  {
    id: "annotTerms",
    group: "Type annotations",
    title: "Parameters are terms",
    concept: "Any term can match",
    description: "A parameter relates the second argument to the first.",
    source: `step(x: int, y := x + 1) := (x, y);
step[1, 2] | step[1, 5]`,
    insight:
      "A parameter is a term matched against the argument, so y := x + 1 binds y to the second item and requires it to equal x + 1. step[1, 5] fails that equation. An integer or :t also works as a parameter: (0) => … accepts only 0, and (:int, y) => y checks a part it does not name.",
    expectedStatus: "complete",
    expectedAnswers: ["(1, 2)"],
  },
  {
    id: "annotFunction",
    group: "Type annotations",
    title: "A function type",
    concept: "Contracts wrap functions",
    description: "A parameter that must be a function from int to int.",
    source: `twice(f: type{(:int) => :int}, x: int) := f[f[x]];
twice[((n: int) => n + 1), 3] | twice[((n: int) => (n, n)), 3]`,
    insight:
      "A function type cannot be checked when the function arrives, only when it is called. So, as in Essential Verse, type{(:int) => :int} wraps f: the wrapper checks each argument with int, calls f, and checks the result with int. In the Core view the wrapper is '1 => '2 = int['1]; 'u2 = 'u1['2]; int['u2]. The second call fails at its first result, (3, 3).",
    expectedStatus: "complete",
    expectedAnswers: ["5"],
  },
  {
    id: "varCounter",
    group: "Vars",
    title: "A var changes",
    concept: "var and set",
    description: "Declare a var, update it twice, and read it.",
    source: `var x := 0;
set x = x + 1;
set x = x * 10;
x`,
    insight:
      "var x := 0 allocates a reference for x, and set x = … writes it. A plain x reads the current value, so each step reads what the previous set wrote. The trace says Read x: ref1 holds … wherever a use reads it, and the References table shows the heap.",
    expectedStatus: "complete",
    expectedAnswers: ["10"],
  },
  {
    id: "varSnapshot",
    group: "Vars",
    title: "A read is a snapshot",
    concept: "Logical variables never change",
    description: "Copy a var into a logical variable, then set the var.",
    source: `var x := 1;
y := x;
set x = 5;
(y, x)`,
    insight:
      "y := x reads x once and binds y to 1, and logical variables never change. The later x reads again and sees 5. Only vars change, and only through set.",
    expectedStatus: "complete",
    expectedAnswers: ["(1, 5)"],
  },
  {
    id: "varLoop",
    group: "Vars",
    title: "Accumulate in a loop",
    concept: "for bodies run in order",
    description: "Add each success of a for condition to a running total.",
    source: `var total := 0;
for (i := (1 | 2 | 3)) { set total = total + i };
total`,
    insight:
      "The condition's successes are 1, 2 and 3. Each body runs before the condition looks for the next success, so each reads the total the last one wrote.",
    expectedStatus: "complete",
    expectedAnswers: ["6"],
  },
  {
    id: "varClosure",
    group: "Vars",
    title: "A function that counts",
    concept: "Closures share a var",
    description: "A function sets a var it captured, so each call returns a new number.",
    source: `var count := 0;
next() := { set count = count + 1; count };
a := next();
b := next();
(a, b)`,
    insight:
      "next captures the var count, not its value, so each call reads and sets the same reference. The two calls give different results although nothing else differs: next is not a mathematical function, which is why Verse tracks effects.",
    expectedStatus: "complete",
    expectedAnswers: ["(1, 2)"],
  },
  {
    id: "effectDeclared",
    group: "Effects",
    title: "Declared effects",
    concept: "<decides> and <succeeds>",
    description: "Two functions with the same body, one declared to always succeed.",
    source: `positive(n: int)<decides> := { n > 0; n };
double(n: int)<succeeds> := n + n;
safe(n: int)<succeeds> := { n > 0; n };
double[5] | positive[-1] | safe[3]`,
    insight:
      "An effect says how many results a call may give: <succeeds> exactly one, <decides> at most one, <fails> none. As in Essential Verse it does not change a run, except that type rejects a function declared <iterates>; verify checks it, running each body on an unknown argument after the parameter matches. n > 0 may fail, which <decides> allows and <succeeds> does not, so safe gets a diagnostic below the code although safe[3] runs fine. A function with no count effect is <succeeds>, as in Verse, and verified as such; <iterates> allows any number of results.",
    expectedStatus: "complete",
    expectedAnswers: ["10", "3"],
  },
  {
    id: "effectFunctionType",
    group: "Effects",
    title: "An effect on a function type",
    concept: "Verify trusts contracts",
    description: "A parameter that must be a function that decides.",
    source: `apply(f: type{(:int)<decides> => :int}, x: int)<decides> := f[x];
apply[((n: int)<decides> => { n > 0; n }), 3] | apply[((n: int)<iterates> => n | 0), 3]`,
    insight:
      "Verifying apply, f is unknown, so verify assumes it keeps its type: f[x] decides, and so does apply. The type is checked instead where a known function meets it: n | 0 gives two results, which its own <iterates> allows, so the type (:int)<decides> => :int gets a diagnostic pointing at n | 0. apply itself stays unknown: running can't decide it here, and its row says why. The run is unchanged and gives 3, 3 and 0.",
    expectedStatus: "complete",
    expectedAnswers: ["3", "3", "0"],
  },
  {
    id: "effectHeap",
    group: "Effects",
    title: "Heap effects",
    concept: "<computes>, <reads>, <writes>",
    description: "A function with a local var, and one that updates a var outside it.",
    source: `var total := 0;
count(n: int)<succeeds><computes> := { var t := 0; set t = t + n; t };
add(n: int)<succeeds><writes> := { set total = total + n; total };
a := count(2);
b := add(3);
a + b`,
    insight:
      "Heap effects say what state outside a call a function may touch: <reads>, <writes>, <allocates>, <transacts> for all three, <computes> for none. They come from shipped Verse; the authors' rewriter has no side effects. count's var t is made in each call and never leaves it, so count touches nothing outside and is <computes>. add writes total, which <writes> allows, but also reads it, which it does not. Verify does not check heap effects: they are parsed and accepted, as in the authors' front end, whose core checks counts only. Heap effects do not change a run.",
    expectedStatus: "complete",
    expectedAnswers: ["5"],
  },
  {
    id: "verifySplit",
    group: "Verify by running",
    title: "A split on an assumption",
    concept: "Worlds",
    description: "Verify runs the body on an unknown x, and splits where x decides.",
    source: `sign(x: int)<succeeds> := if (x > 0) then { 1 } else { 0 - 1 };
sign[3]`,
    insight:
      "The verify search under Root runs sign on an unknown constant x. Nothing settles int[x], then x > 0, so each time the whole world splits in two, one per answer; a world's path condition is read down its edges. Inside each world the if sees a definite answer. Both integer worlds return once, so sign is proved; the world where x is not an integer fails in the parameter's match, which is not a call. The program's own run goes on beside it and gives 1.",
    expectedStatus: "complete",
    expectedAnswers: ["1"],
    verifies: 0,
  },
  {
    id: "verifyCover",
    group: "Verify by running",
    title: "Two cases that cover",
    concept: "Counting across alternatives",
    description: "One of two guarded alternatives always succeeds.",
    source: `h(x: int)<succeeds> := one { (x > 5; 1) | (x <= 5; 2) };
h[1]`,
    insight:
      "Each alternative may fail, and an analysis that joins them concludes that h may fail. Running splits the world on x > 5 instead: where it holds, one takes the first alternative; where it does not, the second. Every world has exactly one result, so h is proved.",
    expectedStatus: "complete",
    expectedAnswers: ["2"],
    verifies: 0,
  },
  {
    id: "verifyDischarged",
    group: "Verify by running",
    title: "A discharged world",
    concept: "A broken callee",
    description: "A callee's range rules out a world; the callee itself is broken.",
    source: `g(n: int)<succeeds>: ((r: any)<decides> => { n > 0; r }) := n;
f(x: int)<succeeds> := g[x];
f[1]`,
    insight:
      "Verifying f, the call g[x] is not run: g declares an effect and a range, so its result is a new unknown and the range is run on it. Where x <= 0 the range rejects every result, so no finished call of g comes back and that world is discharged: it stands for no argument, if g keeps its declaration. But g may get stuck: for n <= 0 its own range rejects its result, so the range's check has no result and is stuck, whatever g declares. So f's worlds rest on a declaration that does not hold, and f is not proved: it is inconclusive, and rightly, since f[0] is stuck in a run.",
    expectedStatus: "complete",
    expectedAnswers: ["1"],
    verifies: 2,
  },
  {
    id: "verifyDeclared",
    group: "Verify by running",
    title: "A call taken by its declaration",
    concept: "Declared ranges",
    description: "What a caller knows of a result is the callee's range.",
    source: `g(n: int)<succeeds>: ((r: int)<decides> => { r > n; r }) := n + 1;
f(x: int)<succeeds> := { g[x] > x; 0 };
f[4]`,
    insight:
      "g[x] is taken by g's declaration: one result, which the range r > n accepts. The result is an unknown named g[x], and the assume search runs the range on it; the worlds where it is not an integer above x are discharged. In the world left, g[x] > x holds by assumption, so f is proved without looking at g's body. g is verified on its own, and proved.",
    expectedStatus: "complete",
    expectedAnswers: ["0"],
    verifies: 2,
  },
  {
    id: "verifyRecursion",
    group: "Verify by running",
    title: "Recursion by induction",
    concept: "A recursive call is not unfolded",
    description: "The recursive call is taken by the function's own declaration.",
    source: `f(n: int)<succeeds>: int := if (n < 1) then { 0 } else { n + f[n - 1] };
f[2]`,
    insight:
      "In the world n >= 1 the body calls f again. Verify does not unfold it: by induction the call has the declared count, and its result is an unknown that the declared range :int describes. So n + f[n - 1] has an integer to add. Both worlds return once: proved, relying on f itself. Without the range nothing would say what the result is, and f would be unknown.",
    expectedStatus: "complete",
    expectedAnswers: ["3"],
    verifies: 0,
  },
  {
    id: "verifyStuck",
    group: "Verify by running",
    title: "May get stuck",
    concept: "A verdict of its own",
    description: "An untyped parameter may be something + cannot add.",
    source: `f(x: any) := x + 1;
f[2]`,
    insight:
      "f writes no effect, so it is <succeeds>, as in Verse. x has no type, so the first split is on whether it is an integer. Where it is, f returns. Where it is not, x + 1 waits for an integer that never comes: the world is stuck, as a run of f[()] is. That is neither a result nor a failure, so it is reported as its own verdict, with the witness f[()].",
    expectedStatus: "complete",
    expectedAnswers: ["3"],
    verifies: 0,
  },
];

export function findExample(id: string): ExampleInfo {
  const example = catalog.find((item) => item.id === id);
  if (example === undefined) throw new Error(`Unknown example: ${id}`);
  return example;
}
