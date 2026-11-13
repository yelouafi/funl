import * as ast from "./ast.ts";
import type { Atom, Expression } from "./ast.ts";

const x = ast.variable("x");
const y = ast.variable("y");
const total = ast.variable("total");
const i = ast.variable("i");
const f = ast.variable("f");
const a = ast.variable("a");
const b = ast.variable("b");

/**
 * `(x: int, y: int) => body`, or `(x: int) => body` for one name, as the
 * parser builds it: each argument part, named x', is matched against int.
 */
function intParameters(names: readonly string[], body: Expression): Atom {
  const [only] = names;
  const pattern =
    names.length === 1 && only !== undefined
      ? ast.typedName(only)
      : ast.tuplePattern(...names.map(ast.typedName));
  const checked = names.reduceRight(
    (rest, name) => ast.sequence(ast.typed(name, ast.builtin("int")), rest),
    body,
  );
  return ast.lambda(pattern, ast.exists(names, checked));
}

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
  intParameters(["n"], ast.arithmetic("+", ast.variable("n"), ast.integer(1))),
  ast.call(ast.variable("increment"), ast.integer(4)),
);

const positive = ast.variable("positive");
export const checkedCall: Expression = ast.letIn(
  "positive",
  intParameters(
    ["n"],
    ast.sequence(ast.compare(">", ast.variable("n"), ast.integer(0)), ast.variable("n")),
  ),
  ast.choice(
    ast.apply(positive, ast.integer(5)),
    ast.choice(ast.apply(positive, ast.integer(-1)), ast.call(positive, ast.integer(-1))),
  ),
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
    ast.tuplePattern("f", "xs"),
    ast.all(
      ast.exists(
        "i",
        ast.letIn("item", ast.apply(ast.variable("xs"), i), ast.call(f, ast.variable("item"))),
      ),
    ),
  ),
  ast.call(
    ast.variable("map"),
    ast.tuple(
      intParameters(["n"], ast.arithmetic("*", ast.variable("n"), ast.integer(10))),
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
  intParameters(["a", "b"], ast.arithmetic("+", a, b)),
  ast.letIn(
    "p",
    ast.choice(
      ast.tuple(ast.integer(1), ast.integer(2)),
      ast.tuple(ast.integer(3), ast.integer(4), ast.integer(5)),
    ),
    ast.apply(ast.variable("add"), ast.variable("p")),
  ),
);
/** `(n: int): range => result`: the result, named `'u1`, is matched against the range. */
const rangedInt = (result: Expression, range: Atom): Atom =>
  ast.lambda(
    ast.typedName("n"),
    ast.exists(
      ["n", "'u1"],
      ast.sequence(
        ast.typed("n", ast.builtin("int")),
        ast.equal(ast.variable("'u1"), result),
        ast.typeCheck(range, ast.variable("'u1")),
      ),
    ),
  );
export const recursiveFactorial: Expression = ast.letIn(
  "fact",
  rangedInt(
    ast.conditional(
      ast.equal(n, ast.integer(0)),
      ast.integer(1),
      ast.letIn(
        "m",
        ast.arithmetic("-", n, ast.integer(1)),
        ast.letIn(
          "r",
          ast.call(ast.variable("fact"), ast.variable("m")),
          ast.arithmetic("*", n, ast.variable("r")),
        ),
      ),
    ),
    ast.builtin("int"),
  ),
  ast.call(ast.variable("fact"), ast.integer(3)),
);
const range = intParameters(
  ["lo", "hi"],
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
const from = intParameters(
  ["n"],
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

const intType = ast.builtin("int");
const tupleType = ast.builtin("tuple");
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
        ast.call(keep, ast.tuple(intType, mixed)),
        ast.call(keep, ast.tuple(ast.variable("nat"), mixed)),
      ),
    ),
  ),
);

const alloc = (value: ast.Atom): Expression => ast.apply(ast.builtin("alloc"), value);
const read = (reference: ast.Atom): Expression => ast.apply(ast.builtin("read"), reference);
const write = (reference: ast.Atom, value: ast.Atom): Expression =>
  ast.apply(ast.builtin("write"), ast.tuple(reference, value));
export const refBasics: Expression = ast.letIn(
  "r",
  alloc(int(1n)),
  ast.letIn(
    "x",
    read(r),
    ast.letIn("y", ast.arithmetic("+", x, int(1n)), ast.sequence(write(r, y), read(r))),
  ),
);
// The VC paper's example (Appendix F): the failing condition's write is undone.
export const refIfRollback: Expression = ast.letIn(
  "r",
  alloc(int(0n)),
  ast.sequence(
    ast.conditional(ast.sequence(write(r, int(1n)), ast.fail), int(1n), int(2n)),
    read(r),
  ),
);
export const refOneCommits: Expression = ast.letIn(
  "r",
  alloc(int(0n)),
  ast.sequence(
    ast.one(ast.choice(ast.sequence(write(r, int(1n)), ast.fail), write(r, int(2n)))),
    read(r),
  ),
);
const m = ast.variable("m");
// Each alternative counts on from the heap of the one before it.
const countOn = (step: Atom, ...after: Expression[]): Expression =>
  ast.letIn(
    "n",
    read(r),
    ast.letIn("m", ast.arithmetic("+", n, step), ast.sequence(write(r, m), ...after, m)),
  );
export const refBranches: Expression = ast.letIn(
  "r",
  alloc(int(0n)),
  ast.letIn("x", ast.choice(int(1n), ast.choice(int(2n), int(3n))), countOn(int(1n))),
);
// Each body runs before the condition looks for its next success, so later
// alternatives read what earlier bodies wrote.
export const refForBody: Expression = ast.letIn(
  "r",
  alloc(int(0n)),
  ast.forEach(
    ast.exists(
      "x",
      ast.sequence(
        ast.equal(x, ast.choice(int(1n), ast.choice(int(2n), int(3n)))),
        ast.exists("n", ast.equal(n, read(r))),
      ),
    ),
    ast.letIn("m", ast.arithmetic("+", n, x), ast.sequence(write(r, m), n)),
  ),
);
// f(r) waits for f, and the write after it waits for f(r): f might write too.
export const refEffectOrder: Expression = ast.exists(
  "f",
  ast.letIn(
    "r",
    alloc(int(0n)),
    ast.sequence(
      ast.call(f, r),
      write(r, int(1n)),
      ast.equal(f, ast.lambda("q", write(ast.variable("q"), int(5n)))),
      read(r),
    ),
  ),
);
const sums = ast.variable("sums");
export const refAllWrites: Expression = ast.letIn(
  "r",
  alloc(int(0n)),
  ast.letIn(
    "sums",
    ast.all(
      ast.letIn(
        "x",
        ast.choice(int(1n), ast.choice(int(2n), int(3n))),
        countOn(x, ast.compare("<", x, int(3n))),
      ),
    ),
    ast.letIn("total", read(r), ast.tuple(sums, total)),
  ),
);

// Annotations are matches, as in Essential Verse: `i: int; …` is `i := :int`,
// so i is int's result for a new unknown i', and `(x: int) => e` matches the
// argument, named x', against `x: int` before the body.
export const annotDeclare: Expression = ast.letIn(
  "xs",
  ast.tuple(int(3n), int(7n), int(4n)),
  ast.declare("i", intType, ast.sequence(ast.compare(">", i, int(0n)), ast.apply(xs, i))),
);
const succ = ast.variable("succ");
export const annotParameter: Expression = ast.letIn(
  "succ",
  ast.lambda(
    ast.typedName("x"),
    ast.exists("x", ast.sequence(ast.typed("x", intType), ast.arithmetic("+", x, int(1n)))),
  ),
  ast.choice(ast.apply(succ, int(3n)), ast.apply(succ, ast.tuple(int(1n), int(2n)))),
);
const k = ast.variable("k");
const double = ast.variable("double");
export const annotUserType: Expression = ast.letIn(
  "nat",
  ast.lambda(
    ast.typedName("n"),
    ast.exists("n", ast.sequence(ast.typed("n", intType), ast.compare(">=", n, int(0n)))),
  ),
  ast.letIn(
    "double",
    ast.lambda(
      ast.typedName("k"),
      ast.exists(
        "k",
        ast.sequence(ast.typed("k", ast.variable("nat")), ast.arithmetic("*", k, int(2n))),
      ),
    ),
    ast.choice(
      ast.apply(double, int(3n)),
      ast.choice(ast.apply(double, int(-1n)), ast.apply(double, ast.tuple(int(1n)))),
    ),
  ),
);
const swap = ast.variable("swap");
export const annotTypeParameter: Expression = ast.letIn(
  "swap",
  ast.lambda(
    ast.tuplePattern("t", ast.typedName("x"), ast.typedName("y")),
    ast.exists(["x", "y"], ast.sequence(ast.typed("x", t), ast.typed("y", t), ast.tuple(y, x))),
  ),
  ast.choice(
    ast.apply(swap, ast.tuple(intType, int(1n), int(2n))),
    ast.apply(swap, ast.tuple(tupleType, ast.tuple(), int(3n))),
  ),
);

const nextFn = ast.variable("next");
export const annotResult: Expression = ast.letIn(
  "succ",
  ast.lambda(
    ast.typedName("n"),
    ast.exists("n", ast.sequence(ast.typed("n", intType), ast.arithmetic("+", n, int(1n)))),
  ),
  ast.letIn(
    "next",
    ast.lambda(ast.typedName("x"), ast.exists("x", ast.sequence(ast.typed("x", succ), x))),
    ast.choice(ast.apply(nextFn, int(3n)), ast.apply(nextFn, ast.tuple(int(1n)))),
  ),
);
const step = ast.variable("step");
export const annotTerms: Expression = ast.letIn(
  "step",
  ast.lambda(
    ast.tuplePattern(ast.typedName("x"), "y"),
    ast.exists(
      "x",
      ast.sequence(
        ast.typed("x", intType),
        ast.equal(y, ast.arithmetic("+", x, int(1n))),
        ast.tuple(x, y),
      ),
    ),
  ),
  ast.choice(
    ast.apply(step, ast.tuple(int(1n), int(2n))),
    ast.apply(step, ast.tuple(int(1n), int(5n))),
  ),
);

// Verse's var and set: a plain use of a var reads its current value.
// type{(:int) => :int}: a type that wraps its argument in a contract.
const intToInt = ast.lambda(
  "'u1",
  ast.lambda(
    "'1",
    ast.exists(
      ["'2", "'u2"],
      ast.sequence(
        ast.equal(ast.variable("'2"), ast.apply(intType, ast.variable("'1"))),
        ast.equal(ast.variable("'u2"), ast.apply(ast.variable("'u1"), ast.variable("'2"))),
        ast.apply(intType, ast.variable("'u2")),
      ),
    ),
  ),
);
const twice = ast.variable("twice");
export const annotFunction: Expression = ast.letIn(
  "twice",
  ast.lambda(
    ast.tuplePattern("f'", "x'"),
    ast.exists(
      ["f", "x"],
      ast.sequence(
        ast.equal(f, ast.apply(intToInt, ast.variable("f'"))),
        ast.typed("x", intType),
        ast.exists(
          "$2",
          ast.sequence(
            ast.equal(ast.variable("$2"), ast.apply(f, x)),
            ast.apply(f, ast.variable("$2")),
          ),
        ),
      ),
    ),
  ),
  ast.choice(
    ast.apply(twice, ast.tuple(intParameters(["n"], ast.arithmetic("+", n, int(1n))), int(3n))),
    ast.apply(twice, ast.tuple(intParameters(["n"], ast.tuple(n, n)), int(3n))),
  ),
);

const cur = ast.current;
export const varCounter: Expression = ast.declareVar(
  "x",
  int(0n),
  ast.sequence(
    ast.set("x", ast.arithmetic("+", cur("x"), int(1n))),
    ast.set("x", ast.arithmetic("*", cur("x"), int(10n))),
    cur("x"),
  ),
);
export const varSnapshot: Expression = ast.declareVar(
  "x",
  int(1n),
  ast.letIn("y", cur("x"), ast.sequence(ast.set("x", int(5n)), ast.tuple(y, cur("x")))),
);
export const varLoop: Expression = ast.declareVar(
  "total",
  int(0n),
  ast.sequence(
    ast.forEach(
      ast.exists("i", ast.equal(i, ast.choice(int(1n), ast.choice(int(2n), int(3n))))),
      ast.set("total", ast.arithmetic("+", cur("total"), i)),
    ),
    cur("total"),
  ),
);
const nextCall = ast.call(ast.variable("next"), ast.tuple());
export const varClosure: Expression = ast.declareVar(
  "count",
  int(0n),
  ast.letIn(
    "next",
    ast.lambda(
      ast.tuplePattern(),
      ast.sequence(ast.set("count", ast.arithmetic("+", cur("count"), int(1n))), cur("count")),
    ),
    ast.letIn("a", nextCall, ast.letIn("b", nextCall, ast.tuple(a, b))),
  ),
);

// Declared effects do not change a run: (n: int)<succeeds> => e runs as
// (n: int) => e, and only verify checks e against the effect.
const positiveBody = ast.lambda(
  ast.typedName("n"),
  ast.exists("n", ast.sequence(ast.typed("n", intType), ast.compare(">", n, int(0n)), n)),
);
export const effectDeclared: Expression = ast.letIn(
  "positive",
  positiveBody,
  ast.letIn(
    "double",
    ast.lambda(
      ast.typedName("n"),
      ast.exists("n", ast.sequence(ast.typed("n", intType), ast.arithmetic("+", n, n))),
    ),
    ast.letIn(
      "safe",
      positiveBody,
      ast.choice(
        ast.apply(double, int(5n)),
        ast.choice(
          ast.apply(ast.variable("positive"), int(-1n)),
          ast.apply(ast.variable("safe"), int(3n)),
        ),
      ),
    ),
  ),
);
const applyFn = ast.variable("apply");
export const effectFunctionType: Expression = ast.letIn(
  "apply",
  ast.lambda(
    ast.tuplePattern("f'", "x'"),
    ast.exists(
      ["f", "x"],
      ast.sequence(
        ast.equal(f, ast.apply(intToInt, ast.variable("f'"))),
        ast.typed("x", intType),
        ast.apply(f, x),
      ),
    ),
  ),
  ast.choice(
    ast.apply(
      applyFn,
      ast.tuple(intParameters(["n"], ast.sequence(ast.compare(">", n, int(0n)), n)), int(3n)),
    ),
    ast.apply(applyFn, ast.tuple(intParameters(["n"], ast.choice(n, int(0n))), int(3n))),
  ),
);

// Heap effects do not change a run either.
const intParameter = (body: Expression): Atom =>
  ast.lambda(ast.typedName("n"), ast.exists("n", ast.sequence(ast.typed("n", intType), body)));
export const effectHeap: Expression = ast.declareVar(
  "total",
  int(0n),
  ast.letIn(
    "count",
    intParameter(
      ast.declareVar(
        "t",
        int(0n),
        ast.sequence(ast.set("t", ast.arithmetic("+", cur("t"), n)), cur("t")),
      ),
    ),
    ast.letIn(
      "add",
      intParameter(
        ast.sequence(ast.set("total", ast.arithmetic("+", cur("total"), n)), cur("total")),
      ),
      ast.letIn(
        "a",
        ast.call(ast.variable("count"), int(2n)),
        ast.letIn("b", ast.call(ast.variable("add"), int(3n)), ast.arithmetic("+", a, b)),
      ),
    ),
  ),
);

// Verification examples run as any program: the declared effects and ranges
// are only read by verify, so these manual terms leave the declarations out
// (a range's match is part of the body, and stays).
const intArgument = (name: string, body: Expression): Atom =>
  ast.lambda(ast.typedName(name), ast.exists(name, ast.sequence(ast.typed(name, intType), body)));
const g = ast.variable("g");
export const verifySplit: Expression = ast.letIn(
  "sign",
  intArgument(
    "x",
    ast.conditional(ast.compare(">", x, int(0n)), int(1n), ast.arithmetic("-", int(0n), int(1n))),
  ),
  ast.apply(ast.variable("sign"), int(3n)),
);
export const verifyCover: Expression = ast.letIn(
  "h",
  intArgument(
    "x",
    ast.one(
      ast.choice(
        ast.sequence(ast.compare(">", x, int(5n)), int(1n)),
        ast.sequence(ast.compare("<=", x, int(5n)), int(2n)),
      ),
    ),
  ),
  ast.apply(h, int(1n)),
);
/** A function with a range: its result, named `'u1`, is matched against the range. */
const ranged = (result: Expression, range: Atom): Atom =>
  ast.lambda(
    ast.typedName("n"),
    ast.exists(
      ["n", "'u1"],
      ast.sequence(
        ast.typed("n", intType),
        ast.equal(ast.variable("'u1"), result),
        ast.typeCheck(range, ast.variable("'u1")),
      ),
    ),
  );
export const verifyDischarged: Expression = ast.letIn(
  "g",
  ranged(n, ast.lambda("r", ast.sequence(ast.compare(">", n, int(0n)), r))),
  ast.letIn("f", intArgument("x", ast.apply(g, x)), ast.apply(f, int(1n))),
);
export const verifyDeclared: Expression = ast.letIn(
  "g",
  ranged(
    ast.arithmetic("+", n, int(1n)),
    intParameters(["r"], ast.sequence(ast.compare(">", r, n), r)),
  ),
  ast.letIn(
    "f",
    intArgument(
      "x",
      ast.sequence(
        ast.letIn("$2", ast.apply(g, x), ast.compare(">", ast.variable("$2"), x)),
        int(0n),
      ),
    ),
    ast.apply(f, int(4n)),
  ),
);
export const verifyRecursion: Expression = ast.letIn(
  "f",
  ranged(
    ast.conditional(
      ast.compare("<", n, int(1n)),
      int(0n),
      ast.exists(
        ["$2", "$3"],
        ast.sequence(
          ast.equal(ast.variable("$2"), ast.arithmetic("-", n, int(1n))),
          ast.equal(ast.variable("$3"), ast.apply(f, ast.variable("$2"))),
          ast.arithmetic("+", n, ast.variable("$3")),
        ),
      ),
    ),
    intType,
  ),
  ast.apply(f, int(2n)),
);
export const verifyStuck: Expression = ast.letIn(
  "f",
  ast.lambda("x", ast.arithmetic("+", x, int(1n))),
  ast.apply(f, int(2n)),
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
  checkedCall,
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
  refBasics,
  refIfRollback,
  refOneCommits,
  refBranches,
  refForBody,
  refEffectOrder,
  refAllWrites,
  annotDeclare,
  annotParameter,
  annotUserType,
  annotTypeParameter,
  annotResult,
  annotTerms,
  annotFunction,
  varCounter,
  varSnapshot,
  varLoop,
  varClosure,
  effectDeclared,
  effectFunctionType,
  effectHeap,
  verifySplit,
  verifyCover,
  verifyDischarged,
  verifyDeclared,
  verifyRecursion,
  verifyStuck,
} satisfies Record<string, Expression>;
