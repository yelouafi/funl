import * as ast from "./ast.ts";
import type { Atom, CheckEffect, Expression } from "./ast.ts";

const x = ast.variable("x");
const y = ast.variable("y");
const total = ast.variable("total");
const i = ast.variable("i");
const f = ast.variable("f");
const a = ast.variable("a");
const b = ast.variable("b");

/**
 * `(x: t, y: u) => body`, or `(x: t) => body` for one item, as the parser
 * builds it: each argument part, named x', is matched against its type, and
 * x is the result, `x = t[x']`. Several items are Essential Verse's MTup:
 * the argument, named `split`, must be the tuple of the parts,
 * `'1 = (x', y')`, before the items are matched.
 */
function typedParameters(
  items: readonly (readonly [string, Atom])[],
  body: Expression,
  out = "'u1",
): Atom {
  const names = items.map(([name]) => name);
  const [only] = names;
  const single = names.length === 1 && only !== undefined;
  const value = single ? ast.variable(only) : ast.tuple(...names.map((name) => ast.variable(name)));
  // After the split '1, the parameter's value is '2.
  const parameter = single ? "'1" : "'2";
  const checked = items.reduceRight(
    (rest, [name, type]) => ast.sequence(ast.typed(name, type), rest),
    withValue(parameter, value, matchedResult(out, body)),
  );
  if (single) {
    return ast.lambda(ast.typedName(only), ast.exists([only, parameter, out], checked));
  }
  const parts = names.map(ast.typedName);
  const tuple = ast.tuple(...parts.map((part) => ast.variable(part)));
  return ast.lambda(
    "'1",
    ast.exists(
      [...names, ...parts, parameter, out],
      ast.sequence(ast.equal(ast.variable("'1"), tuple), checked),
    ),
  );
}

/**
 * MFun's `p := (u ⇝ at)` after a parameter's matches: p, named like the
 * parser's unnamed parts after them, is bound to the parameter's value,
 * which nothing uses.
 */
function withValue(parameter: string, value: Atom, body: Expression): Expression {
  return ast.sequence(ast.equal(ast.variable(parameter), value), body);
}

/**
 * MFun's `q ⇝ body` in a plain function's range, q named `out`: a
 * sequence's statements run as they are and its last is matched (MSemi),
 * each alternative of a choice and each branch of an `if` is matched
 * (MChoice, MIf), a tuple is MTup, `one` is MIf on the reference's
 * `if (x := e) then x else fail`, and a term whose rule is an equation is
 * `q = e; q`. MTup's parts and results are named after `out`, in order, as
 * the parser names them.
 */
function matchedResult(out: string, body: Expression): Expression {
  return matchAgainst(out, body, Number(out.slice(2)));
}

/**
 * `input ⇝ term`, as matchedResult matches a body, the new names the match
 * makes numbered from `'u${after + 1}` on.
 */
function matchAgainst(out: string, body: Expression, after: number): Expression {
  let next = after;
  const fresh = (): string => `'u${++next}`;
  const match = (input: string, term: Expression): Expression => {
    const q = ast.variable(input);
    switch (term.kind) {
      case "sequence":
        return { ...term, second: match(input, term.second) };
      case "exists":
        return { ...term, body: match(input, term.body) };
      case "var":
        return { ...term, body: match(input, term.body) };
      case "choice":
        return ast.choice(match(input, term.left), match(input, term.right));
      case "if":
        return {
          ...term,
          thenBody: match(input, term.thenBody),
          elseBody: match(input, term.elseBody),
        };
      case "fail":
        return term;
      case "one": {
        // As a term one{e} is `if (x := e) then x else fail`, matched by MIf.
        const first = fresh();
        return ast.conditional(
          ast.exists(first, ast.equal(ast.variable(first), term.body)),
          ast.sequence(ast.equal(q, ast.variable(first)), q),
          ast.fail,
        );
      }
      case "tuple": {
        const parts = term.items.map((item) => ({ item, part: fresh(), result: fresh() }));
        return ast.exists(
          parts.flatMap(({ part, result }) => [part, result]),
          ast.sequence(
            ast.equal(q, ast.tuple(...parts.map(({ part }) => ast.variable(part)))),
            ...parts.map(({ item, part, result }) =>
              ast.equal(ast.variable(result), match(part, item)),
            ),
            ast.tuple(...parts.map(({ result }) => ast.variable(result))),
          ),
        );
      }
      default:
        return ast.sequence(ast.equal(q, term), q);
    }
  };
  return match(out, body);
}

/** `(name: int) => body`: name' checked by int, then MFun's p, `'1 = name`. */
function intArgument(name: string, body: Expression, out = "'u1"): Atom {
  return ast.lambda(
    ast.typedName(name),
    ast.exists(
      [name, "'1", out],
      ast.sequence(
        ast.typed(name, intType),
        withValue("'1", ast.variable(name), matchedResult(out, body)),
      ),
    ),
  );
}

function intParameters(names: readonly string[], body: Expression, out = "'u1"): Atom {
  return typedParameters(
    names.map((name) => [name, ast.builtin("int")]),
    body,
    out,
  );
}

function anyParameters(names: readonly string[], body: Expression, out = "'u1"): Atom {
  return typedParameters(
    names.map((name) => [name, ast.builtin("any")]),
    body,
    out,
  );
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

/**
 * `value = term` where term's match uses its input (Essential Verse's MUnif
 * with the left side computed, as the parser writes it): `'uN := (value ⇝
 * term); value = 'uN`, the match's own names numbered after N.
 */
function unifyMatched(value: string, term: Expression, result: string): Expression {
  return ast.exists(
    result,
    ast.sequence(
      ast.equal(ast.variable(result), matchAgainst(value, term, Number(result.slice(2)))),
      ast.equal(ast.variable(value), ast.variable(result)),
    ),
  );
}

// The left side is computed, named $1; the right, with an unknown in it, is
// matched against it (MTup).
export const tupleMatching: Expression = ast.exists(
  ["x", "y"],
  ast.sequence(
    ast.exists(
      "$1",
      ast.sequence(
        ast.equal(ast.variable("$1"), ast.tuple(x, ast.integer(3))),
        unifyMatched("$1", ast.tuple(ast.integer(2), y), "'u1"),
      ),
    ),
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

// A string literal is a tuple of characters, so a tuple pattern matches it
// (MTup over the chars) and + appends two of them.
export const stringMatching: Expression = ast.letIn(
  "word",
  ast.choice(ast.string("cat"), ast.choice(ast.string("dog"), ast.string("cow"))),
  ast.exists(
    ["a", "b"],
    ast.sequence(
      unifyMatched("word", ast.tuple(ast.char("c"), a, b), "'u1"),
      ast.arithmetic("+", ast.string("a "), ast.variable("word")),
    ),
  ),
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
    // The left side is computed, named $1, and each alternative of the right
    // is matched against it by MTup.
    ast.exists(
      "$1",
      ast.sequence(
        ast.equal(ast.variable("$1"), ast.tuple(x, y)),
        unifyMatched(
          "$1",
          ast.choice(
            ast.tuple(ast.integer(1), ast.integer(10)),
            ast.choice(
              ast.tuple(ast.integer(2), ast.integer(10)),
              ast.tuple(ast.integer(2), ast.integer(20)),
            ),
          ),
          "'u1",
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

/** The rewrite slides' BETA-T example: an unknown index offers every position. */
export const tupleNarrowing: Expression = ast.exists(
  "x",
  ast.apply(ast.tuple(ast.integer(4), ast.integer(1), ast.integer(7)), x),
);

/** The stuck call f[0] is choice-free: b's choice splits first, then each branch binds f. */
export const delayedFunctionChoice: Expression = ast.exists(
  ["f", "a", "b"],
  ast.sequence(
    ast.equal(a, ast.apply(f, ast.integer(0))),
    ast.equal(b, ast.choice(ast.integer(10), ast.integer(20))),
    ast.equal(f, anyParameters(["ignored"], ast.choice(ast.integer(1), ast.integer(2)))),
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
  anyParameters(
    ["f", "xs"],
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
      intParameters(["n"], ast.arithmetic("*", ast.variable("n"), ast.integer(10)), "'u2"),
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
/**
 * `f(n: int): range := result`'s function: the body is Essential Verse's `result |> range`,
 * the ascription node, whose match in the range checks the result, named `'u1`:
 * `'u1 = result; check<succeeds>{ range['u1] }`.
 */
const rangedInt = (result: Expression, range: Atom, out = "'u1"): Atom =>
  ast.lambda(
    ast.typedName("n"),
    ast.exists(
      ["n", "'1", out],
      ast.sequence(
        ast.typed("n", ast.builtin("int")),
        ast.equal(ast.variable("'1"), n),
        ast.ascription(
          range,
          ast.sequence(
            ast.equal(ast.variable(out), result),
            ast.check("succeeds", ast.typeCheck(range, ast.variable(out))),
          ),
        ),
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
const append = anyParameters(
  ["xs", "ys"],
  ast.choice(
    ast.sequence(ast.equal(xs, ast.tuple()), ys),
    ast.exists(
      ["h", "t"],
      ast.sequence(
        unifyMatched("xs", ast.tuple(h, t), "'u1"),
        ast.letIn("r", ast.apply(ast.variable("append"), ast.tuple(t, ys)), ast.tuple(h, r)),
      ),
    ),
  ),
  "'u6",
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
  anyParameters(["u"], ast.apply(ast.variable("loop"), ast.variable("u"))),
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
  typedParameters(
    [
      ["t", ast.builtin("type")],
      ["xs", ast.builtin("any")],
    ],
    // A for whose body is a name, matched against the result, is MAll.
    ast.all(
      ast.exists(
        ["i", "x"],
        ast.sequence(ast.sequence(ast.equal(x, ast.apply(xs, i)), ast.apply(t, x)), x),
      ),
    ),
  ),
  ast.letIn(
    "nat",
    anyParameters(["n"], ast.sequence(ast.apply(intType, n), ast.compare(">=", n, int(0n))), "'u2"),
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
      ast.equal(f, anyParameters(["q"], write(ast.variable("q"), int(5n)))),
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

// The program the rewrite slides reduce step by step: y > 5 waits until
// y = x + 3 binds y, as their rewriting does.
export const rewriteTrace: Expression = ast.letIn(
  "x",
  int(6n),
  ast.declare(
    "y",
    intType,
    ast.letIn(
      "r",
      ast.tuple(y, int(77n)),
      ast.sequence(ast.compare(">", y, int(5n)), ast.equal(y, ast.arithmetic("+", x, int(3n))), r),
    ),
  ),
);
const succ = ast.variable("succ");
export const annotParameter: Expression = ast.letIn(
  "succ",
  intArgument("x", ast.arithmetic("+", x, int(1n))),
  ast.choice(ast.apply(succ, int(3n)), ast.apply(succ, ast.tuple(int(1n), int(2n)))),
);
const k = ast.variable("k");
const double = ast.variable("double");
export const annotUserType: Expression = ast.letIn(
  "nat",
  intArgument("n", ast.compare(">=", n, int(0n))),
  ast.letIn(
    "double",
    ast.lambda(
      ast.typedName("k"),
      ast.exists(
        ["k", "'1", "'u2"],
        ast.sequence(
          ast.typed("k", ast.variable("nat")),
          withValue("'1", k, matchedResult("'u2", ast.arithmetic("*", k, int(2n)))),
        ),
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
  typedParameters(
    [
      ["t", ast.builtin("type")],
      ["x", t],
      ["y", t],
    ],
    ast.tuple(y, x),
  ),
  ast.choice(
    ast.apply(swap, ast.tuple(intType, int(1n), int(2n))),
    ast.apply(swap, ast.tuple(tupleType, ast.tuple(), int(3n))),
  ),
);

const nextFn = ast.variable("next");
export const annotResult: Expression = ast.letIn(
  "succ",
  intArgument("n", ast.arithmetic("+", n, int(1n))),
  ast.letIn(
    "next",
    ast.lambda(
      ast.typedName("x"),
      ast.exists(
        ["x", "'1", "'u2"],
        ast.sequence(ast.typed("x", succ), withValue("'1", x, matchedResult("'u2", x))),
      ),
    ),
    ast.choice(ast.apply(nextFn, int(3n)), ast.apply(nextFn, ast.tuple(int(1n)))),
  ),
);
const step = ast.variable("step");
export const annotTerms: Expression = ast.letIn(
  "step",
  // `y := x + 1` is MDef: y is the part's match against x + 1, `'u1 = x + 1; 'u1`.
  ast.lambda(
    "'1",
    ast.exists(
      ["x", "y", "x'", "'u1", "'2", "'u2"],
      ast.sequence(
        ast.equal(ast.variable("'1"), ast.tuple(ast.variable("x'"), ast.variable("'u1"))),
        ast.typed("x", intType),
        ast.equal(
          y,
          ast.sequence(
            ast.equal(ast.variable("'u1"), ast.arithmetic("+", x, int(1n))),
            ast.variable("'u1"),
          ),
        ),
        withValue("'2", ast.tuple(x, y), matchedResult("'u2", ast.tuple(x, y))),
      ),
    ),
  ),
  ast.choice(
    ast.apply(step, ast.tuple(int(1n), int(2n))),
    ast.apply(step, ast.tuple(int(1n), int(5n))),
  ),
);

// Verse's var and set: a plain use of a var reads its current value.
// type{(:int) => :int}: a type that wraps its argument in a contract. As
// Verse's function(x := (:int) => :int){x}, it binds x ('u3) to the
// wrapper and MFun's p ('u4) to x, and returns x. The wrapper calls the
// wrapped 'u1 with its own p, '2, and asserts the range: 'u5 |> int, with
// the function type's effect.
const intToIntWith = (effect: CheckEffect): Atom =>
  ast.lambda(
    "'u1",
    ast.exists(
      ["'u3", "'u4"],
      ast.sequence(
        ast.equal(
          ast.variable("'u4"),
          ast.equal(
            ast.variable("'u3"),
            ast.lambda(
              "'1",
              ast.exists(
                ["'2", "'u5"],
                ast.sequence(
                  ast.equal(ast.variable("'2"), ast.apply(intType, ast.variable("'1"))),
                  ast.equal(
                    ast.variable("'u5"),
                    ast.apply(ast.variable("'u1"), ast.variable("'2")),
                  ),
                  ast.ofType(ast.variable("'u5"), intType, effect),
                ),
              ),
            ),
          ),
        ),
        ast.variable("'u3"),
      ),
    ),
  );
const intToInt = intToIntWith("succeeds");
const twice = ast.variable("twice");
export const annotFunction: Expression = ast.letIn(
  "twice",
  ast.lambda(
    "'1",
    ast.exists(
      ["f", "x", "f'", "x'", "'2", "'u6"],
      ast.sequence(
        ast.equal(ast.variable("'1"), ast.tuple(ast.variable("f'"), ast.variable("x'"))),
        ast.equal(f, ast.apply(intToInt, ast.variable("f'"))),
        ast.typed("x", intType),
        withValue(
          "'2",
          ast.tuple(f, x),
          // (The plain function the type's term writes names its result
          // 'u2, though only its contract is used.)
          matchedResult(
            "'u6",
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
    ),
  ),
  ast.choice(
    ast.apply(
      twice,
      ast.tuple(intParameters(["n"], ast.arithmetic("+", n, int(1n)), "'u7"), int(3n)),
    ),
    ast.apply(twice, ast.tuple(intParameters(["n"], ast.tuple(n, n), "'u8"), int(3n))),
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
    // `()` is MTup with no items: the argument must be ().
    ast.lambda(
      "'1",
      ast.exists(
        ["'2", "'u1"],
        ast.sequence(
          ast.equal(ast.variable("'1"), ast.tuple()),
          withValue(
            "'2",
            ast.tuple(),
            matchedResult(
              "'u1",
              ast.sequence(
                ast.set("count", ast.arithmetic("+", cur("count"), int(1n))),
                cur("count"),
              ),
            ),
          ),
        ),
      ),
    ),
    ast.letIn("a", nextCall, ast.letIn("b", nextCall, ast.tuple(a, b))),
  ),
);

// Declared effects do not change a run: (n: int)<succeeds> => e runs as
// (n: int) => e, and only verify checks e against the effect. (funl's one
// exception: `type` rejects a function declared <iterates>.)
const positiveBody = (out: string): Atom =>
  intArgument("n", ast.sequence(ast.compare(">", n, int(0n)), n), out);
export const effectDeclared: Expression = ast.letIn(
  "positive",
  positiveBody("'u1"),
  ast.letIn(
    "double",
    intArgument("n", ast.arithmetic("+", n, n), "'u2"),
    ast.letIn(
      "safe",
      positiveBody("'u3"),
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
    "'1",
    ast.exists(
      ["f", "x", "f'", "x'", "'2", "'u6"],
      ast.sequence(
        ast.equal(ast.variable("'1"), ast.tuple(ast.variable("f'"), ast.variable("x'"))),
        ast.equal(f, ast.apply(intToIntWith("decides"), ast.variable("f'"))),
        ast.typed("x", intType),
        withValue("'2", ast.tuple(f, x), matchedResult("'u6", ast.apply(f, x))),
      ),
    ),
  ),
  ast.choice(
    ast.apply(
      applyFn,
      ast.tuple(
        intParameters(["n"], ast.sequence(ast.compare(">", n, int(0n)), n), "'u7"),
        int(3n),
      ),
    ),
    ast.apply(applyFn, ast.tuple(intParameters(["n"], ast.choice(n, int(0n)), "'u8"), int(3n))),
  ),
);

// Heap effects do not change a run either.
const intParameter = (body: Expression, out: string): Atom => intArgument("n", body, out);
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
      "'u1",
    ),
    ast.letIn(
      "add",
      intParameter(
        ast.sequence(ast.set("total", ast.arithmetic("+", cur("total"), n)), cur("total")),
        "'u2",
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
/** A function with a range: its result, named `'u1`, must have one result of the range. */
const ranged = (result: Expression, range: Atom, out = "'u1"): Atom =>
  ast.lambda(
    ast.typedName("n"),
    ast.exists(
      ["n", "'1", out],
      ast.sequence(
        ast.typed("n", intType),
        ast.equal(ast.variable("'1"), n),
        ast.ascription(
          range,
          ast.sequence(
            ast.equal(ast.variable(out), result),
            ast.check("succeeds", ast.typeCheck(range, ast.variable(out))),
          ),
        ),
      ),
    ),
  );
export const verifyDischarged: Expression = ast.letIn(
  "g",
  // The range's own result is 'u1, g's 'u2, and f's 'u4 ('u3 is verify's input to the range).
  ranged(n, anyParameters(["r"], ast.sequence(ast.compare(">", n, int(0n)), r)), "'u2"),
  ast.letIn("f", intArgument("x", ast.apply(g, x), "'u4"), ast.apply(f, int(1n))),
);
export const verifyDeclared: Expression = ast.letIn(
  "g",
  ranged(
    ast.arithmetic("+", n, int(1n)),
    intParameters(["r"], ast.sequence(ast.compare(">", r, n), r)),
    "'u2",
  ),
  ast.letIn(
    "f",
    intArgument(
      "x",
      ast.sequence(
        ast.letIn("$1", ast.apply(g, x), ast.compare(">", ast.variable("$1"), x)),
        int(0n),
      ),
      "'u4",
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
        ["$1", "$2"],
        ast.sequence(
          ast.equal(ast.variable("$1"), ast.arithmetic("-", n, int(1n))),
          ast.equal(ast.variable("$2"), ast.apply(f, ast.variable("$1"))),
          ast.arithmetic("+", n, ast.variable("$2")),
        ),
      ),
    ),
    intType,
  ),
  ast.apply(f, int(2n)),
);
export const verifyStuck: Expression = ast.letIn(
  "f",
  anyParameters(["x"], ast.arithmetic("+", x, int(1n))),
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
  stringMatching,
  aliases,
  delayedAddition,
  missingInput,
  functionCall,
  checkedCall,
  tupleIndex,
  reverseIndex,
  tupleNarrowing,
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
  rewriteTrace,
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
