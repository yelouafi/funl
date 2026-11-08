import * as ast from "./ast.ts";
import type { Expression } from "./ast.ts";

const x = ast.variable("x");
const y = ast.variable("y");
const total = ast.variable("total");
const i = ast.variable("i");
const f = ast.variable("f");
const a = ast.variable("a");
const b = ast.variable("b");

export const value: Expression = ast.integer(42);

export const binding: Expression = ast.letIn(
  "x",
  ast.integer(7),
  ast.arithmetic("+", x, ast.integer(1)),
);

export const contradiction: Expression = ast.exists(
  "x",
  ast.sequence(ast.equal(x, ast.integer(1)), ast.equal(x, ast.integer(2)), x),
);

export const tupleMatching: Expression = ast.exists(
  ["x", "y"],
  ast.sequence(
    ast.equal(ast.tuple(x, ast.integer(3)), ast.tuple(ast.integer(2), y)),
    ast.tuple(x, y),
  ),
);

export const orderedChoice: Expression = ast.choice(ast.integer(1), ast.integer(2));

export const independentChoices: Expression = ast.letIn(
  "x",
  ast.choice(ast.integer(1), ast.integer(2)),
  ast.letIn("y", ast.choice(ast.integer(10), ast.integer(20)), ast.tuple(x, y)),
);

export const filteredChoice: Expression = ast.letIn(
  "x",
  ast.choice(ast.integer(1), ast.choice(ast.integer(2), ast.integer(3))),
  ast.sequence(ast.compare(">", x, ast.integer(1)), x),
);

export const aliases: Expression = ast.exists(
  ["x", "y"],
  ast.sequence(ast.equal(x, y), ast.equal(y, ast.integer(7)), x),
);

export const delayedAddition: Expression = ast.exists(
  ["x", "total"],
  ast.sequence(
    ast.equal(total, ast.arithmetic("+", x, ast.integer(1))),
    ast.equal(x, ast.integer(7)),
    total,
  ),
);

export const missingInput: Expression = ast.exists("x", ast.arithmetic("+", x, ast.integer(1)));

export const functionCall: Expression = ast.letIn(
  "increment",
  ast.lambda("n", ast.arithmetic("+", ast.variable("n"), ast.integer(1))),
  ast.apply(ast.variable("increment"), ast.integer(4)),
);

export const tupleIndex: Expression = ast.apply(
  ast.tuple(ast.integer(10), ast.integer(20), ast.integer(10)),
  ast.integer(1),
);

/** The addition suspends, each alternative wakes it, and only one agrees with total = 12. */
export const constrainedSum: Expression = ast.exists(
  ["x", "y", "total"],
  ast.sequence(
    ast.equal(total, ast.arithmetic("+", x, y)),
    ast.equal(total, ast.integer(12)),
    ast.equal(
      ast.tuple(x, y),
      ast.choice(
        ast.tuple(ast.integer(1), ast.integer(10)),
        ast.choice(
          ast.tuple(ast.integer(2), ast.integer(10)),
          ast.tuple(ast.integer(2), ast.integer(20)),
        ),
      ),
    ),
    ast.tuple(x, y, total),
  ),
);

export const sharedChoice: Expression = ast.letIn(
  "x",
  ast.choice(ast.integer(1), ast.integer(2)),
  ast.tuple(x, x),
);

export const reverseIndex: Expression = ast.exists(
  "i",
  ast.sequence(
    ast.equal(
      ast.integer(10),
      ast.apply(ast.tuple(ast.integer(10), ast.integer(20), ast.integer(10)), i),
    ),
    i,
  ),
);

/** The late binding of f must unblock its call before the choice for b can split. */
export const delayedFunctionChoice: Expression = ast.exists(
  ["f", "a", "b"],
  ast.sequence(
    ast.equal(a, ast.apply(f, ast.integer(0))),
    ast.equal(b, ast.choice(ast.integer(10), ast.integer(20))),
    ast.equal(f, ast.lambda("ignored", ast.choice(ast.integer(1), ast.integer(2)))),
    ast.tuple(a, b),
  ),
);

export const collectResults: Expression = ast.letIn(
  "answers",
  ast.all(
    ast.letIn(
      "x",
      ast.choice(ast.integer(1), ast.choice(ast.integer(2), ast.integer(3))),
      ast.sequence(ast.compare(">", x, ast.integer(1)), ast.arithmetic("*", x, ast.integer(10))),
    ),
  ),
  ast.variable("answers"),
);

export const collectDuplicates: Expression = ast.all(
  ast.choice(ast.integer(2), ast.choice(ast.fail, ast.choice(ast.integer(2), ast.integer(1)))),
);
export const collectEmpty: Expression = ast.all(ast.fail);
export const collectNested: Expression = ast.all(
  ast.choice(ast.all(ast.choice(ast.integer(1), ast.integer(2))), ast.all(ast.fail)),
);
export const collectStuck: Expression = ast.all(
  ast.choice(ast.integer(1), ast.exists("x", ast.arithmetic("+", x, ast.integer(1)))),
);

export const collectOuterInput: Expression = ast.letIn(
  "offset",
  ast.integer(10),
  ast.all(
    ast.letIn(
      "x",
      ast.choice(ast.integer(1), ast.integer(2)),
      ast.arithmetic("+", x, ast.variable("offset")),
    ),
  ),
);
export const collectWaitForOuter: Expression = ast.exists(
  ["x", "answers"],
  ast.sequence(
    ast.equal(ast.variable("answers"), ast.all(ast.arithmetic("+", x, ast.integer(1)))),
    ast.equal(x, ast.integer(10)),
    ast.variable("answers"),
  ),
);
export const collectCheckOuter: Expression = ast.exists(
  ["x", "answers"],
  ast.sequence(
    ast.equal(
      ast.variable("answers"),
      ast.all(ast.sequence(ast.equal(x, ast.integer(1)), ast.integer(99))),
    ),
    ast.equal(x, ast.integer(2)),
    ast.tuple(x, ast.variable("answers")),
  ),
);
export const collectOuterChoices: Expression = ast.exists(
  ["x", "answers"],
  ast.sequence(
    ast.equal(
      ast.variable("answers"),
      ast.all(ast.sequence(ast.equal(x, ast.integer(1)), ast.integer(99))),
    ),
    ast.equal(x, ast.choice(ast.integer(1), ast.integer(2))),
    ast.tuple(x, ast.variable("answers")),
  ),
);
export const collectMapTuple: Expression = ast.letIn(
  "map",
  ast.lambda(
    "pair",
    ast.exists(
      ["f", "xs"],
      ast.sequence(
        ast.equal(ast.variable("pair"), ast.tuple(f, ast.variable("xs"))),
        ast.all(
          ast.exists(
            "i",
            ast.letIn("item", ast.apply(ast.variable("xs"), i), ast.apply(f, ast.variable("item"))),
          ),
        ),
      ),
    ),
  ),
  ast.apply(
    ast.variable("map"),
    ast.tuple(
      ast.lambda("n", ast.arithmetic("*", ast.variable("n"), ast.integer(10))),
      ast.tuple(ast.integer(2), ast.integer(4)),
    ),
  ),
);

export const firstMatching: Expression = ast.one(
  ast.letIn(
    "x",
    ast.choice(ast.integer(1), ast.choice(ast.integer(2), ast.integer(3))),
    ast.sequence(ast.compare(">", x, ast.integer(1)), x),
  ),
);
export const firstEmpty: Expression = ast.one(ast.fail);
export const firstCommitted: Expression = ast.letIn(
  "x",
  ast.one(ast.choice(ast.integer(1), ast.integer(2))),
  ast.sequence(ast.compare(">", x, ast.integer(1)), x),
);
export const firstWaitForOuter: Expression = ast.exists(
  "x",
  ast.letIn(
    "answer",
    ast.one(
      ast.choice(ast.sequence(ast.equal(x, ast.integer(1)), ast.integer(10)), ast.integer(99)),
    ),
    ast.sequence(ast.equal(x, ast.integer(2)), ast.variable("answer")),
  ),
);
export const firstStuck: Expression = ast.exists(
  "x",
  ast.one(ast.choice(ast.sequence(ast.equal(x, ast.integer(1)), ast.integer(10)), ast.integer(99))),
);
export const firstShortCircuit: Expression = ast.one(
  ast.choice(ast.integer(42), ast.exists("x", ast.arithmetic("+", x, ast.integer(1)))),
);

export const conditionChoice: Expression = ast.letIn(
  "x",
  ast.integer(7),
  ast.conditional(ast.equal(x, ast.integer(0)), ast.integer(10), ast.integer(20)),
);
export const conditionWaits: Expression = ast.exists(
  "x",
  ast.letIn(
    "answer",
    ast.conditional(ast.equal(x, ast.integer(0)), ast.integer(10), ast.integer(20)),
    ast.sequence(ast.equal(x, ast.integer(7)), ast.variable("answer")),
  ),
);
export const conditionFinds: Expression = ast.letIn(
  "xs",
  ast.tuple(ast.integer(3), ast.integer(8), ast.integer(9)),
  ast.conditional(
    ast.letIn(
      "i",
      ast.choice(ast.integer(0), ast.choice(ast.integer(1), ast.integer(2))),
      ast.letIn("y", ast.apply(ast.variable("xs"), i), ast.compare(">", y, ast.integer(5))),
    ),
    ast.tuple(i, y),
    ast.integer(0),
  ),
);
export const conditionBodyChoice: Expression = ast.letIn(
  "x",
  ast.integer(4),
  ast.conditional(
    ast.compare(">", x, ast.integer(1)),
    ast.choice(x, ast.arithmetic("*", x, ast.integer(10))),
    ast.integer(0),
  ),
);
export const conditionNoFallback: Expression = ast.letIn(
  "x",
  ast.integer(4),
  ast.conditional(
    ast.compare(">", x, ast.integer(1)),
    ast.compare(">", x, ast.integer(9)),
    ast.integer(0),
  ),
);

const n = ast.variable("n");
const lo = ast.variable("lo");
const hi = ast.variable("hi");
const next = ast.variable("next");
export const patternMismatch: Expression = ast.letIn(
  "add",
  ast.lambda(ast.tuplePattern("a", "b"), ast.arithmetic("+", a, b)),
  ast.letIn(
    "p",
    ast.choice(
      ast.tuple(ast.integer(1), ast.integer(2)),
      ast.tuple(ast.integer(3), ast.integer(4), ast.integer(5)),
    ),
    ast.apply(ast.variable("add"), ast.variable("p")),
  ),
);
export const recursiveFactorial: Expression = ast.letIn(
  "fact",
  ast.lambda(
    "n",
    ast.conditional(
      ast.equal(n, ast.integer(0)),
      ast.integer(1),
      ast.letIn(
        "m",
        ast.arithmetic("-", n, ast.integer(1)),
        ast.letIn(
          "r",
          ast.apply(ast.variable("fact"), ast.variable("m")),
          ast.arithmetic("*", n, ast.variable("r")),
        ),
      ),
    ),
  ),
  ast.apply(ast.variable("fact"), ast.integer(3)),
);
const range = ast.lambda(
  ast.tuplePattern("lo", "hi"),
  ast.sequence(
    ast.compare("<=", lo, hi),
    ast.letIn(
      "next",
      ast.arithmetic("+", lo, ast.integer(1)),
      ast.choice(lo, ast.apply(ast.variable("range"), ast.tuple(next, hi))),
    ),
  ),
);
export const recursiveRange: Expression = ast.letIn(
  "range",
  range,
  ast.all(ast.apply(ast.variable("range"), ast.tuple(ast.integer(1), ast.integer(3)))),
);
const from = ast.lambda(
  "n",
  ast.letIn(
    "next",
    ast.arithmetic("+", n, ast.integer(1)),
    ast.choice(n, ast.apply(ast.variable("from"), next)),
  ),
);
export const infiniteFirst: Expression = ast.letIn(
  "from",
  from,
  ast.one(
    ast.letIn(
      "x",
      ast.apply(ast.variable("from"), ast.integer(1)),
      ast.letIn(
        "sq",
        ast.arithmetic("*", x, x),
        ast.sequence(ast.compare(">", ast.variable("sq"), ast.integer(10)), x),
      ),
    ),
  ),
);
export const infiniteAll: Expression = ast.letIn(
  "from",
  from,
  ast.all(
    ast.letIn(
      "x",
      ast.apply(ast.variable("from"), ast.integer(1)),
      ast.sequence(ast.compare("<=", x, ast.integer(3)), x),
    ),
  ),
);

const xs = ast.variable("xs");
const int = ast.integer;
const twoThreeFive = ast.choice(int(2n), ast.choice(int(3n), int(5n)));
export const forMap: Expression = ast.forEach(
  ast.exists("x", ast.equal(x, twoThreeFive)),
  ast.arithmetic("+", x, int(1n)),
);
export const forFilter: Expression = ast.forEach(
  ast.exists("x", ast.sequence(ast.equal(x, twoThreeFive), ast.compare(">", x, int(2n)))),
  ast.arithmetic("+", x, int(1n)),
);
export const forIndex: Expression = ast.letIn(
  "xs",
  ast.tuple(int(3n), int(8n), int(9n)),
  ast.forEach(
    ast.exists(
      ["i", "x"],
      ast.sequence(ast.equal(x, ast.apply(xs, i)), ast.compare(">", x, int(4n))),
    ),
    ast.tuple(i, x),
  ),
);
export const forBodyChoice: Expression = ast.forEach(
  ast.exists("x", ast.equal(x, ast.choice(int(10n), int(20n)))),
  ast.choice(x, ast.arithmetic("+", x, int(1n))),
);
export const forBodyFails: Expression = ast.forEach(
  ast.exists("x", ast.equal(x, ast.choice(int(1n), ast.choice(int(2n), int(3n))))),
  ast.sequence(ast.compare("<", x, int(3n)), x),
);
const ys = ast.variable("ys");
const h = ast.variable("h");
const t = ast.variable("t");
const r = ast.variable("r");
const append = ast.lambda(
  ast.tuplePattern("xs", "ys"),
  ast.choice(
    ast.sequence(ast.equal(xs, ast.tuple()), ys),
    ast.exists(
      ["h", "t"],
      ast.sequence(
        ast.equal(xs, ast.tuple(h, t)),
        ast.letIn("r", ast.apply(ast.variable("append"), ast.tuple(t, ys)), ast.tuple(h, r)),
      ),
    ),
  ),
);
export const appendBackwards: Expression = ast.letIn(
  "append",
  append,
  ast.letIn(
    "rest",
    ast.tuple(int(2n), ast.tuple()),
    ast.letIn(
      "w",
      ast.tuple(int(1n), ast.variable("rest")),
      ast.exists(
        ["a", "b"],
        ast.sequence(
          ast.equal(ast.variable("w"), ast.apply(ast.variable("append"), ast.tuple(a, b))),
          ast.tuple(a, b),
        ),
      ),
    ),
  ),
);
// fail would end the program under a fair strategy, but loop(()) runs first forever.
export const loopHidesFailure: Expression = ast.letIn(
  "loop",
  ast.lambda("u", ast.apply(ast.variable("loop"), ast.variable("u"))),
  ast.sequence(ast.apply(ast.variable("loop"), ast.tuple()), ast.fail),
);

const intType = ast.type("int");
const tupleType = ast.type("tuple");
export const typeIsFunction: Expression = ast.choice(
  ast.apply(intType, int(3n)),
  ast.choice(
    ast.apply(intType, ast.tuple(int(1n), int(2n))),
    ast.apply(tupleType, ast.tuple(int(1n), int(2n))),
  ),
);
export const typeFilters: Expression = ast.letIn(
  "x",
  ast.choice(int(1n), ast.choice(ast.tuple(int(2n), int(3n)), int(4n))),
  ast.apply(intType, x),
);
// int(i) waits for i, like i > 0; the lookup's fork supplies it.
export const typeWaits: Expression = ast.letIn(
  "xs",
  ast.tuple(int(8n), int(4n), int(7n)),
  ast.exists(
    "i",
    ast.sequence(ast.apply(intType, i), ast.compare(">", i, int(0n)), ast.apply(xs, i)),
  ),
);
// A built-in type and a user-defined one, passed to the same filter.
const mixed = ast.variable("mixed");
const keep = ast.variable("keep");
export const typeAsArgument: Expression = ast.letIn(
  "keep",
  ast.lambda(
    ast.tuplePattern("t", "xs"),
    ast.forEach(
      ast.exists(["i", "x"], ast.sequence(ast.equal(x, ast.apply(xs, i)), ast.apply(t, x))),
      x,
    ),
  ),
  ast.letIn(
    "nat",
    ast.lambda("n", ast.sequence(ast.apply(intType, n), ast.compare(">=", n, int(0n)))),
    ast.letIn(
      "mixed",
      ast.tuple(int(3n), ast.tuple(int(1n), int(2n)), int(-1n), int(5n)),
      ast.choice(
        ast.apply(keep, ast.tuple(intType, mixed)),
        ast.apply(keep, ast.tuple(ast.variable("nat"), mixed)),
      ),
    ),
  ),
);

export const examples = {
  value,
  binding,
  contradiction,
  tupleMatching,
  orderedChoice,
  sharedChoice,
  independentChoices,
  filteredChoice,
  aliases,
  delayedAddition,
  missingInput,
  functionCall,
  tupleIndex,
  reverseIndex,
  constrainedSum,
  delayedFunctionChoice,
  collectResults,
  collectDuplicates,
  collectEmpty,
  collectNested,
  collectStuck,
  collectOuterInput,
  collectWaitForOuter,
  collectCheckOuter,
  collectOuterChoices,
  collectMapTuple,
  firstMatching,
  firstEmpty,
  firstCommitted,
  firstWaitForOuter,
  firstStuck,
  firstShortCircuit,
  conditionChoice,
  conditionWaits,
  conditionFinds,
  conditionBodyChoice,
  conditionNoFallback,
  patternMismatch,
  recursiveFactorial,
  recursiveRange,
  infiniteFirst,
  infiniteAll,
  forMap,
  forFilter,
  forIndex,
  forBodyChoice,
  forBodyFails,
  appendBackwards,
  loopHidesFailure,
  typeIsFunction,
  typeFilters,
  typeWaits,
  typeAsArgument,
} satisfies Record<string, Expression>;
