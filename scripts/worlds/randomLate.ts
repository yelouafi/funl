import type { Random } from "./variants.ts";

/**
 * Random programs with names that get their value late, or never, as u in `u: int; 3 = (u <= 4)`. There
 * the equation waits for the comparison, and that for u. What the checker proves must not be stuck like this.
 */
export function programWithLateNames(below: Random): string {
  const pick = <T>(first: T, ...others: readonly T[]): T =>
    others[below(others.length + 1) - 1] ?? first;
  const names = ["a", "b", "c"].slice(0, 1 + below(3));
  const name = (): string => pick("n", ...names, ...names);
  const atom = (): string => pick(name(), name(), name(), String(below(4)));
  const value = (depth: number): string => {
    if (depth === 0) return atom();
    const inner = (): string => value(depth - 1);
    return pick(
      atom,
      () => `(${atom()} ${pick("<=", "<", ">", ">=")} ${atom()})`,
      () => `(${atom()} ${pick("+", "-", "*")} ${atom()})`,
      () =>
        `${pick("int", "low", "same", "next", "kind", "any", "less", "over", "few")}[${atom()}]`,
      () => `${pick("low", "same", "next", "less")}(${atom()})`,
      () => `(${atom()}, ${atom()})[${pick("0", "1", atom())}]`,
      () => `{ ${step(depth - 1)}; ${inner()} }`,
      () => `(if (${step(depth - 1)}) then { ${inner()} } else { ${inner()} })`,
      () => `one { ${inner()} }`,
      () => `(for (x: (${atom()}, ${atom()})) { ${step(0)}; x <= ${atom()} })[${atom()}]`,
      () => `(${inner()} | ${inner()})`,
      () => `(${atom()}, ${inner()})[0]`,
    )();
  };
  const step = (depth: number): string => {
    const side = pick(atom(), atom(), name());
    return pick(
      () => `${side} = ${value(depth)}`,
      () => `${side} = ${value(depth)}`,
      () => value(depth),
      () => `(${atom()}, ${atom()}) = (${atom()}, ${atom()})`,
    )();
  };
  const body = (): string => {
    const declared = names.map((each) => `${each}: ${pick("int", "int", "any", "low")}`);
    const steps = Array.from({ length: 1 + below(3) }, () => step(1 + below(2)));
    return [...declared, ...steps, pick("n", atom())].join("; ");
  };
  return `
    low(x: int)<decides> := { x <= 4; x };
    kind := type{u: int; u <= 3};
    less(x: any)<decides> := x <= 2;
    over(x: any)<decides> := 2 > x;
    few := type{u: int where u >= 1; u <= 3};
    same(x: int): int := x;
    next(x: int): int := x + 1;
    f(n: int)<${pick("decides", "iterates")}>: any := { ${body()} };
    all { f[${below(4)}] }`;
}
