import * as ast from "./ast.ts";
import type { Expression } from "./ast.ts";

const x = ast.variable("x");
const y = ast.variable("y");
const total = ast.variable("total");
const i = ast.variable("i");
const f = ast.variable("f");
const a = ast.variable("a");
const b = ast.variable("b");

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

export const examples = {
  constrainedSum,
  sharedChoice,
  reverseIndex,
  delayedFunctionChoice,
} satisfies Record<string, Expression>;
