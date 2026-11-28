/*
 * The arguments the differential oracle (src/testing/differential.oracle.ts)
 * runs f on, beyond the grid's own: tuples over a pool of items, in every
 * order, with the program's own literals in every position. And the order
 * verify's example search tries the grid's arguments in, so that a missed
 * example is judged against the budget that search shares among them. Used
 * by the tests; it is not part of verify.
 */
import { bodySpine, parameterPattern, subexpressions } from "../ast.ts";
import type { Expression } from "../ast.ts";
import { charText } from "../lexer.ts";
import { parse } from "../parser.ts";
import type { Lambda } from "../runtime.ts";
import { GRID_ARGUMENTS, boundaryValues } from "../verify.examples.ts";
import type { Runnable } from "./differential.observe.ts";

/** Items every tuple argument may hold, besides the program's own literals. */
const POOL_EXTRAS = ["'a'", "()", '"ab"'];
/** The items of the longer tuples, with the program's own literals added. */
const SMALL_POOL = ["0", "1", "'a'", "()"];
/** The fast run's: a value of each of two kinds. */
const FAST_POOL = ["0", "'a'"];

/**
 * Arguments for f beyond the grid's own: for a tuple parameter, every tuple
 * of length 0 to 2 over the pool, in every order and with repeats; of length
 * 3 over a smaller pool with every literal the program writes; and of
 * length 4 where f reads index 3 or more, over 0 and those literals. For
 * another parameter, the pool's integers. Verify's witnesses are added as
 * they are, and their items to the pool. "narrow": tuples of length 0 to 2
 * over a small pool with the literals and the witnesses' items only.
 */
export function argumentsFor(
  { program, lambda }: Runnable,
  witnesses: readonly string[],
  breadth: "exhaustive" | "fast" | "narrow",
): string[] {
  const exhaustive = breadth === "exhaustive";
  const boundary = boundaryValues(program, undefined);
  const witnessItems = witnesses.flatMap(itemsOf);
  const pool = [...new Set([...boundary, ...POOL_EXTRAS, ...witnessItems])];
  if (!takesTuple(lambda)) {
    return [...new Set([...witnesses, ...pool.filter((item) => /^-?\d+$/.test(item))])];
  }
  const literals = programLiterals(program);
  if (breadth === "narrow") {
    const narrow = [...new Set([...FAST_POOL, "()", ...literals, ...witnessItems])];
    const tuples = [0, 1, 2].flatMap((length) => tuplesOf(narrow, length));
    return [...new Set([...witnesses, ...tuples])];
  }
  const small = [...new Set([...(exhaustive ? SMALL_POOL : FAST_POOL), ...literals])];
  const longest = Math.max(-1, ...indicesRead(lambda));
  const tuples = [
    ...tuplesOf(pool, 0),
    ...tuplesOf(pool, 1),
    ...tuplesOf(pool, 2),
    ...tuplesOf(exhaustive ? pool : small, 3),
    ...(longest >= 3 ? tuplesOf(exhaustive ? small : [...new Set(["0", ...literals])], 4) : []),
  ];
  return [...new Set([...witnesses, ...tuples])];
}

/** Whether the parameter's matches check it with `tuple`. */
function takesTuple(lambda: Lambda): boolean {
  const { matches } = bodySpine(lambda.body, lambda.declared?.domain ?? 0);
  return matches.some((match) => {
    const checked = match.kind === "equal" ? match.right : match;
    return (
      checked.kind === "apply" &&
      checked.typeCheck === true &&
      checked.callee.kind === "builtin" &&
      checked.callee.name === "tuple"
    );
  });
}

/**
 * Every integer and character literal the program writes, in every
 * definition (a helper may give f a value it compares with), as source.
 */
function programLiterals(program: Expression): string[] {
  const found: string[] = [];
  const visit = (node: Expression): void => {
    if (node.kind === "integer") found.push(String(node.value));
    if (node.kind === "char") found.push(charText(node.value));
    for (const part of subexpressions(node)) visit(part);
  };
  visit(program);
  return [...new Set(found)];
}

/** The constant indices f may read of a tuple (`x[3]`): integers it applies a name to. */
function indicesRead(lambda: Lambda): number[] {
  const found: number[] = [];
  const visit = (node: Expression): void => {
    if (node.kind === "apply" && node.callee.kind === "variable") {
      if (node.argument.kind === "integer") found.push(Number(node.argument.value));
    }
    for (const part of subexpressions(node)) visit(part);
  };
  visit(lambda.body);
  return found;
}

/** Every tuple of this length over the items, as source. */
function tuplesOf(items: readonly string[], length: number): string[] {
  let partial: string[][] = [[]];
  for (let index = 0; index < length; index++) {
    partial = partial.flatMap((prefix) => items.map((item) => [...prefix, item]));
  }
  return partial.map((parts) =>
    parts.length === 1 ? `(${parts[0] ?? ""},)` : `(${parts.join(", ")})`,
  );
}

/** The top-level items of a witness that is a tuple (a string too), as source; read by the parser. */
function itemsOf(witness: string): string[] {
  let parsed: Expression;
  try {
    parsed = parse(witness);
  } catch {
    return [];
  }
  if (parsed.kind !== "tuple") return [];
  return parsed.items.flatMap((item) => {
    if (item.kind === "char") return [charText(item.value)];
    if (item.kind === "integer") return [String(item.value)];
    const range = item.source;
    const text = range === undefined ? "" : witness.slice(range.start, range.end);
    // Small items only: a long one widens the pool past use.
    return text !== "" && text.length <= 4 ? [text] : [];
  });
}

/**
 * The arguments verify's example search tries, in its order (`candidates`
 * in src/verify.examples.ts, without its arguments for `: type` parts,
 * which generated programs do not write): integers nearest zero first, a
 * positive one before its negative, then the tuples as listed.
 */
export function searchOrder({ program, lambda }: Runnable): string[] {
  const all = [
    ...new Set([...GRID_ARGUMENTS, ...boundaryValues(program, parameterPattern(lambda))]),
  ];
  const size = (argument: string): bigint | null => {
    if (!/^-?\d+$/.test(argument)) return null;
    const value = BigInt(argument);
    return value < 0n ? -value : value;
  };
  return all
    .map((argument, index) => ({ argument, index, size: size(argument) }))
    .sort((left, right) => {
      if (left.size === null || right.size === null) {
        return left.size === right.size ? left.index - right.index : left.size === null ? 1 : -1;
      }
      if (left.size !== right.size) return left.size < right.size ? -1 : 1;
      return left.argument.startsWith("-") === right.argument.startsWith("-")
        ? 0
        : left.argument.startsWith("-")
          ? 1
          : -1;
    })
    .map(({ argument }) => argument);
}
