import type { Random } from "./variants.ts";

/**
 * Random programs with vars, to run as they are and as `vars.ts` rewrites them: sets in conditions,
 * in branches, in loops and in loops in those, in `one`, and in a value that something else uses,
 * parts that fail after a set, and choices where only the first answer counts or, rarely, where not.
 * Inside of a function some names are also those of the program's functions, and `up` may mean `two`,
 * which has several answers. So have `item` and `h`, if their argument has no value yet.
 */
export function programWithVars(below: Random): string {
  const pick = <T>(first: T, ...others: readonly T[]): T =>
    others[below(others.length + 1) - 1] ?? first;
  let made = 0;
  /** The names of functions that may be given to something else here. */
  let hidden: string[] = [];
  const fresh = (): string => (below(3) === 0 ? hidden.pop() : undefined) ?? `n${made++}`;
  let isInside = false;
  interface Names {
    readonly vars: readonly string[];
    readonly names: readonly string[];
  }
  const simple = ({ vars, names }: Names): string =>
    pick(String(below(4)), ...vars, ...vars, ...names);
  const value = (here: Names): string =>
    pick(
      simple(here),
      simple(here),
      `${simple(here)} ${pick("+", "-", "*")} ${simple(here)}`,
      `${simple(here)} ${pick("+", "-", "*")} ${simple(here)}`,
      `up(${simple(here)})`,
    );
  const test = (here: Names): string =>
    pick(
      `${simple(here)} ${pick("<", ">", "<=")} ${simple(here)}`,
      `${simple(here)} = ${simple(here)}`,
    );
  const list = (here: Names): string => `(${value(here)}, ${value(here)}, ${simple(here)})`;
  /** A step that gives a value too. */
  function part(here: Names, depth: number, mayFail: boolean): string {
    const { vars, names } = here;
    const inner = (fails = mayFail): string => block(here, depth - 1, fails);
    const plain = (): string => {
      const own = pick("", ...vars, ...vars, ...vars);
      return own === "" ? value(here) : `{ set ${own} = ${value(here)}; ${value(here)} }`;
    };
    if (depth === 0) return plain();
    return pick(
      plain,
      plain,
      () => (mayFail ? `up[${simple(here)}]` : plain()),
      () => {
        const [first, second] = [fresh(), fresh()];
        const type = pick("int", "nat", "small");
        const pair = `(${simple(here)}, ${value(here)})`;
        return `{ (${first}: ${type}, ${second}: int) = ${pair}; ${first} - ${second} }`;
      },
      () => `(if (${condition(here, depth - 1)}) then { ${inner()} } else { ${inner()} })`,
      () => {
        const item = fresh();
        const inside = { vars, names: [...names, item] };
        const range = pick(
          `${item}: ${list(here)}`,
          `${item} := (${value(here)} | ${value(here)})`,
          `${item}: ${list(here)}; ${item} > ${below(3)}`,
          // What the condition reads may be set by the loop.
          `${item}: ${list(here)}; ${test(inside)}`,
          `${item}: ${list(here)}; ${test(here)}; ${test(inside)}`,
          `${item} := (${value(here)} | ${value(here)}); ${test(inside)}`,
          // A constant of the program, and a part of a constant.
          `${item}: row`,
          `${item}: row; ${test(here)}; ${test(inside)}`,
          `${item}: rows[${below(3)}]`,
          `line: rows; ${item} := line[${below(3)}]`,
          `(${item}: int, other: int) = rows[j: int]; ${test(inside)}`,
        );
        // Of a loop's result only some item is used, as sums need numbers.
        const loop = `for (${range}) { ${block(inside, depth - 1, mayFail)} }`;
        const found = fresh();
        return `{ ${found} := ${loop}; (if (first := ${found}[${below(3)}]) then { first } else { 0 }) }`;
      },
      () =>
        `(if (r := one { { ${inner(true)} } ${pick("|", "| 1 = 2 |")} { ${inner(true)} } }) then { r } else { 0 })`,
    )();
  }
  function condition(here: Names, depth: number): string {
    const name = fresh();
    return pick(
      test(here),
      `${name} := ${part(here, depth, true)}; ${test({ ...here, names: [...here.names, name] })}`,
      `${name} := (${value(here)} | ${value(here)}); set ${here.vars[0] ?? "x"} = ${name}; ${test(here)}`,
    );
  }
  function block(here: Names, depth: number, mayFail: boolean): string {
    const lines: string[] = [];
    let { vars, names } = here;
    for (let left = below(4); left > 0; left--) {
      const name = fresh();
      const inside = { vars, names };
      if (mayFail && below(5) === 0) lines.push(test(inside));
      else if (mayFail && below(30) === 0) {
        const index = fresh();
        const own = vars[0] ?? "x";
        lines.push(
          `${index}: int; ${name} := ${pick("item", "h")}[${index}]; set ${own} = ${own} + ${name}`,
        );
        names = [...names, name];
      } else if (isInside && below(mayFail ? 6 : 12) === 0) {
        lines.push(
          pick(
            "up := two",
            `up(a: int): int := a * ${simple(inside)}`,
            `up(a: int) := (a | a + 2); ${name} := up[${simple(inside)}]; set ${vars[0] ?? "x"} = ${name}`,
            `up := two; ${name} := up[${simple(inside)}]; set ${vars[0] ?? "x"} = ${name}`,
          ),
        );
        // A name is declared once in a function.
        isInside = false;
      } else if (below(5) === 0) {
        lines.push(`var ${name} := ${part(inside, depth, mayFail)}`);
        vars = [...vars, name];
      } else if (below(3) === 0) lines.push(part(inside, depth, mayFail));
      else {
        lines.push(`${name} := ${part(inside, depth, mayFail)}`);
        names = [...names, name];
      }
    }
    return [...lines, value({ vars, names })].join("; ");
  }
  const body = (fails: boolean): string => {
    const here = { vars: ["x", "y"], names: ["n"] };
    hidden = pick(["f", "g"], ["g", "f"]);
    isInside = true;
    const text = `{ var x := n; var y := ${below(3)}; r := { ${block(here, 2, fails)} }; (r, x, y) }`;
    hidden = [];
    isInside = false;
    return text;
  };
  return `
    up(a: int): int := a + 7; two(a: int)<iterates>: int := (a | a + 1);
    nat(a: int)<decides> := { a >= 0; a };
    small(a: int)<decides> := if (a < 3) then { a } else { fail };
    item(a: int)<decides>: int := (3, 4)[a];
    h(a: int)<decides>: int := { var t := 1; b := (3, 4)[a]; set t = t + b; t };
    row := (2, 0, 3); rows := ((1, 2), (4, 0), (3, 3));
    f(n: int): any := ${body(false)};
    g(n: int)<${pick("decides", "iterates")}>: any := ${body(true)};
    n := ${below(4)}; ${below(6) === 0 ? "k := (1 | 2);" : ""} var x := 0; var y := 1;
    r := { ${block({ vars: ["x", "y"], names: ["n"] }, 2, true)} };
    (f(1), f(4), all { g[0] }, all { g[3] }, r, x, y)`;
}
