import type { Random } from "./variants.ts";

/**
 * Random conditions with many ways through their choices, where only the first that is right counts, and
 * conditions and loops that use a table. All names have a value when they are asked for. So nearly every
 * program runs, and the first answer, the order of all, and that there is none can be compared.
 */
export function programWithWays(below: Random): string {
  const pick = <T>(first: T, ...others: readonly T[]): T =>
    others[below(others.length + 1) - 1] ?? first;
  const few = (): string => String(below(4));
  function steps(depth: number) {
    const lines: string[] = [];
    let names: readonly string[] = ["n", "m"];
    const atom = (): string => pick(few(), ...names, ...names);
    const number = (): string => pick(atom(), atom(), `${atom()} ${pick("+", "-")} ${few()}`);
    const choice = (): string => `(${number()} | ${number()} | ${number()})`;
    for (let at = 0; at < 2 + below(2); at++) {
      const own = `v${depth}${at}`;
      const other = `w${depth}${at}`;
      const [line, ...made] = pick(
        [`${own} := ${choice()}`, own],
        [`${own} := ${choice()}`, own],
        [`${own} := (${number()} | { ${number()} > ${few()}; ${number()} })`, own],
        [`(${own}: int, ${other}: int) = rows[i${depth}${at}: int]`, own, other],
        [`(${own}: int, ${other}: int) = own[i${depth}${at}: int]`, own, other],
        [`${own}: (${number()}, ${number()}, ${number()})`, own],
        [`${own} := own[${few()}][${few()}]`, own],
        [`${own} := (if (${atom()} < ${atom()}) then { ${atom()} } else { ${number()} })`, own],
      );
      lines.push(line ?? "");
      names = [...names, ...made];
      for (let tests = below(3); tests > 0; tests--)
        lines.push(
          pick(
            `${number()} ${pick("<", "<=", "=", ">")} ${number()}`,
            `(${number()}, ${atom()}) = (${number()}, ${atom()})`,
            `rows[${atom()}][${pick("0", "1", atom())}] = ${number()}`,
            `own[${atom()}] = (${number()}, ${number()})`,
            `${number()} = ${choice()}`,
            `low[${number()}]`,
          ),
        );
    }
    return { text: lines.join("; "), result: () => `(${names.slice(2).join(", ")}, ${number()})` };
  }
  const table = "own := ((0, 1), (2, 3), (1, 1))";
  const body = (depth: number): string => {
    const { text, result } = steps(depth);
    return pick(
      () => `if (${text}) then { ${result()} } else { (n, m) }`,
      () => `if (${text}) then { ${result()} } else { (n, m) }`,
      () => `one { ${text}; ${result()} }`,
      () => `for (${text}) { ${result()} }`,
      () => `all { ${text}; ${result()} }`,
    )();
  };
  const calls = Array.from({ length: 4 }, () => `all { f[${below(5)}, ${below(4)}] }`);
  return `
    low(x: int)<decides> := { x <= 2; x };
    rows := ((1, 2), (3, 0), (2, 2), (0, 3));
    f(n: int, m: int)<decides>: any := { ${table}; ${body(1)} };
    g(n: int, m: int)<decides>: any := { ${table}; ${body(2)} };
    (${calls.join(", ")}, all { g[1, 2] })`;
}
