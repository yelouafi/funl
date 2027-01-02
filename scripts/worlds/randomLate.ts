import type { Random } from "./variants.ts";

/**
 * Random programs with names that get their value late, or never, as u in `u: int; 3 = (u <= 4)`. There
 * the equation waits for the comparison, and that for u. What the checker proves must not be stuck like
 * this, and must have the same answers on the Machine. So the programs have all kinds of steps, in any
 * order, and mean nothing.
 */
export function programWithLateNames(below: Random): string {
  const pick = <T>(first: T, ...others: readonly T[]): T =>
    others[below(others.length + 1) - 1] ?? first;
  /** Is stuck for every value, as its first step waits for what its second would give. */
  const hasLateType = below(4) === 0;
  const names = ["a", "b", "c"].slice(0, 1 + below(3));
  /** Names of an inner block, a loop or a condition, while they are in scope. */
  let inner: readonly string[] = [];
  const name = (): string => pick("n", ...names, ...names, ...inner, ...inner);
  const atom = (): string => pick(name(), name(), name(), String(below(4)));
  const list = (): string =>
    pick("(3, 1, 2)", "(2,)", "()", `(${atom()}, ${atom()})`, `(${atom()}, ${atom()})`, `"ab"`);
  const asked = (): string =>
    pick(
      "int",
      "low",
      "same",
      "next",
      "kind",
      "any",
      "less",
      "over",
      "few",
      "either",
      "pair",
      "small",
      "string",
      hasLateType ? "late" : "int",
    );
  const within = (own: readonly string[], part: () => string): string => {
    const before = inner;
    inner = [...inner, ...own];
    const made = part();
    inner = before;
    return made;
  };
  const value = (depth: number): string => {
    if (depth === 0) return atom();
    const less = (): string => value(depth - 1);
    return pick(
      atom,
      atom,
      () => `(${atom()} ${pick("<=", "<", ">", ">=")} ${atom()})`,
      () => `(${atom()} ${pick("+", "-", "*")} ${atom()})`,
      () => `${asked()}[${atom()}]`,
      () => `${asked()}[${atom()}]`,
      () => `${pick("low", "same", "next", "less")}(${atom()})`,
      () => `${list()}[${pick("0", "1", atom())}]`,
      () => `pair[${atom()}][${pick("0", "1")}]`,
      () => `{ ${step(depth - 1)}; ${less()} }`,
      () => {
        const own = `x${depth}`;
        return within([own], () => `{ ${own}: ${type()}; ${step(depth - 1)}; ${less()} }`);
      },
      () => {
        const own = `i${depth}`;
        const condition = pick(`${own} := ${less()}`, step(depth - 1));
        const then = condition.startsWith(`${own} :=`) ? within([own], less) : less();
        return `(if (${condition}) then { ${then} } else { ${less()} })`;
      },
      () => `one { ${less()} }`,
      () => `(${less()} | ${less()})`,
      () => `(${atom()}, ${less()})[0]`,
      () => `all { ${less()} }[${pick("0", atom())}]`,
      () => `size(all { ${less()} })`,
      () => {
        const own = `e${depth}`;
        const over = pick(`${own}: ${list()}`, `${own} := ${less()}`);
        const body = within([own], () => `${step(0)}; ${less()}`);
        return `(for (${over}) { ${body} })[${pick("0", atom())}]`;
      },
      () => {
        const own = `k${depth}`;
        return `{ k: int; ${own} := ${list()}[k]; ${within(["k", own], less)} }`;
      },
      () => `(${list()} + ${list()})[${pick("0", "2", atom())}]`,
      // A pattern tests its names before the value that it takes apart is known.
      () => {
        const own = [`p${depth}`, `q${depth}`];
        const pattern = `(${own.map((each) => `${each}: ${type()}`).join(", ")})`;
        const rows = `((${atom()}, ${atom()}), ${list()})`;
        const first = within(own, less);
        const last = within(own, less);
        return pick(
          `{ ${pattern} = ${pick(list(), `pair[${atom()}]`, `(${atom()}, ${less()})`)}; ${last} }`,
          `size(for (${pattern} = ${rows}[j: int]; ${first}) { ${last} })`,
          `size(for (${rows}[j: int] = ${pattern}) { ${last} })`,
          `(if (${pattern} = ${rows}[j: int]) then { ${last} } else { ${atom()} })`,
        );
      },
      // A test before the search, or before the choice, that gives its value.
      () => {
        const own = `v${depth}`;
        const test = pick(
          `${asked()}[${own}]`,
          `(if (${own} = ${atom()}) then { 1 } else { 2 })`,
          `for (s: ${own}) { s }`,
          `${own} <= ${atom()}`,
        );
        const given = pick(
          `${list()}[j: int]`,
          `(${atom()} | ${atom()})`,
          `either[${atom()}]`,
          atom(),
          `next(${atom()})`,
        );
        return `size(all { ${own}: any; ${test}; ${pick("", `${list()}[l: int]; `)}${own} = ${given}; ${own} })`;
      },
      () =>
        `size(for (d := (-1 | 0 | 1); ${list()}[${atom()} + d] ${pick("=", "<=")} ${atom()}) { ${atom()} })`,
      () => {
        const own = `g${depth}`;
        const body = within(["y"], less);
        return `{ ${own}(y: ${type()})<${pick("decides", "iterates")}> := { ${body} }; ${own}[${atom()}] }`;
      },
    )();
  };
  const type = (): string =>
    pick(
      "int",
      "int",
      "int",
      "any",
      "low",
      "few",
      "small",
      "string",
      hasLateType ? "late" : "kind",
    );
  const step = (depth: number): string => {
    const side = pick(atom(), pick("a", ...names), pick("a", ...names), pick("a", ...names));
    return pick(
      () => `${side} = ${value(depth)}`,
      () => `${side} = ${value(depth)}`,
      () => value(depth),
      () => `(${atom()}, ${atom()}) = (${atom()}, ${atom()})`,
      () => `(${atom()}, ${atom()}) = pair[${atom()}]`,
      () => `${list()} = ${list()}`,
    )();
  };
  const body = (): string => {
    const declared = names.map((each) => `${each}: ${type()}`);
    const steps = Array.from({ length: 1 + below(3) }, () => step(1 + below(2)));
    return [...declared, ...steps, pick("n", atom(), `(${atom()}, ${atom()})`)].join("; ");
  };
  return `
    low(x: int)<decides> := { x <= 4; x };
    small(x: int)<decides> := if (x < 3) then { x } else { fail };
    kind := type{u: int where u <= 3};
    less(x: any)<decides> := x <= 2;
    over(x: any)<decides> := 2 > x;
    few := type{u: int where u >= 1, u <= 3};
    ${hasLateType ? "late := type{u: int; u <= 3};" : ""}
    either(x: int)<iterates>: int := (x | x + 1);
    pair(x: any): tuple := (x, 1);
    size(xs: tuple): int := if (xs[1]) then { 2 } else { if (xs[0]) then { 1 } else { 0 } };
    same(x: int): int := x;
    next(x: int): int := x + 1;
    f(n: int)<${pick("decides", "iterates")}>: any := { ${body()} };
    all { f[${below(4)}] }`;
}
