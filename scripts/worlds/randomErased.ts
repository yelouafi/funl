import type { Random } from "./variants.ts";

/**
 * Random programs to run with and without their tests, for what could go wrong in `erase.ts`: names
 * from a condition, values that nobody uses, tests that give an unknown its value, calls that may
 * fail next to those that may not, calls that wait for a value, types that give back another value,
 * names that hide a function, equations that are tests, and names that are used before the step that gives them a value.
 * They need no proof here: where a run as written has an answer, the types accepted the arguments
 * of each `f(x)` on the way to it. A call next to something that fails may still be given anything,
 * as in `x := f(0 - 1); 1 = 2`. The checker refuses that, and no such program is made here.
 */
const types = `
  pos(n: int)<decides> := { n > 0; n };
  low(n: any)<decides> := if (int[n]) then { n < 6; n } else { 0[0] };
  twice(n: int): int := n * 2;
  cut(n: int): int := if (n > 4) then { 4 } else { n };
  over(k: int) := ((n: int)<decides> => { n > k; n });
  list(xs: any)<decides> := if (xs = ()) then { xs } else { exists h, r { xs = (h, r); int[h]; list[r]; xs } };
  single(x: any)<decides> := { x = 1; x };
  first(x: single, y: int): int := x + y;
  given(x: any, y: int): single := x;
  mk(k: int) := ((n: int) => n);
  less(n: int)<decides> := { n > 1; n - 2 };
  by(pos: any) := ((n: int)<decides> => pos[n]);
  more(k: int) := ((n: int) => n + k);
  hidden(n: int where (mk := more)): mk(1) := n;
  sign(n: int): int := ({ n < 2; 0 - n } | { n >= 2; n });
  size(n: int): int := if (n < 2) then { 1 } else { n };`;
/** What may come after `where`: calls that may fail or find a value, and several things at once. */
const conditions = [
  " where pos[y]",
  " where (x = x; low[y])",
  " where (sign(x) = sign(x))",
  " where (z := less[y])",
  " where (first[z, 0] = 1; z: int)",
  " where (size(y) >= 1, int[x + y])",
];
export function programForErasing(below: Random): string {
  const pick = <T>(first: T, ...others: readonly T[]): T =>
    others[below(others.length + 1) - 1] ?? first;
  let made = 0;
  const fresh = (): string => `v${made++}`;
  const functions: { readonly name: string; readonly isSure: boolean }[] = [];
  const typeFor = (names: readonly string[]): string =>
    pick(
      "int",
      "int",
      "pos",
      "low",
      "twice",
      "cut",
      // A type that a function gives, also one with a parameter that hides the function pos.
      "over(0)",
      "by(less)",
      "by(pos)",
      ...names.slice(0, 1).map((name) => `over(${name})`),
      ...names.slice(0, 2).map((name) => `type{u: int where ${name} = ${name}}`),
    );

  /** An integer. */
  function value(names: readonly string[], depth: number): string {
    const simple = (): string => pick(String(below(5)), ...names, ...names);
    if (depth === 0) return simple();
    const called = functions[below(functions.length)];
    return pick(
      simple,
      () => `(${value(names, depth - 1)} ${pick("+", "-", "*")} ${simple()})`,
      () => `(${simple()}, ${value(names, depth - 1)})[${below(2)}]`,
      () =>
        called === undefined ? simple() : `${called.name}(${value(names, depth - 1)}, ${simple()})`,
      () =>
        called === undefined ? simple() : `${called.name}(${value(names, depth - 1)}, ${simple()})`,
      () => block(names, depth - 1),
      () => unknown(names, depth - 1),
      () => branch(names, depth - 1),
      () => late(names, depth - 1),
      () => `${pick("hidden", "size")}(${value(names, depth - 1)})`,
    )();
  }
  /** Steps, and the names that they leave. Some are never used again. */
  function steps(
    names: readonly string[],
    depth: number,
    mayFail: boolean,
  ): [string, readonly string[]] {
    const lines: string[] = [];
    let known = names;
    for (let left = below(4); left > 0; left--) {
      const name = fresh();
      const called = functions[below(functions.length)];
      const asked =
        called === undefined
          ? "int[1]"
          : `${called.name}[${value(known, depth)}, ${value(known, 0)}]`;
      const isTest = mayFail && below(3) > 0;
      if (isTest && below(2) === 0)
        lines.push(pick(asked, `${value(known, 0)} > ${value(known, 0)}`, equation(known)));
      else {
        lines.push(`${name} := ${isTest ? asked : value(known, depth)}`);
        known = [...known, name];
      }
    }
    return [lines.join("; "), known];
  }
  /** An equation that is a test, as its name has a value: from before, from a condition or a loop. */
  function equation(names: readonly string[]): string {
    const [name, simple] = [fresh(), (): string => value(names, 0)];
    return pick(
      `${pick(simple(), ...names)} = ${simple()}`,
      `for (${name}: (${simple()}, ${simple()})) { ${name} = ${simple()}; ${simple()} }`,
      `if (${name} := ${simple()}; ${simple()} > 1) then { ${name} = ${simple()}; 0 } else { 0 }`,
      `exists ${name} { ${name} = { ${name} = ${simple()}; ${simple()} } }`,
    );
  }
  /** The type of the parameter, or of the result, finds the value. */
  function unknown(names: readonly string[], depth: number): string {
    const [name, other] = [fresh(), fresh()];
    const call = `${pick("first", "given")}${pick("(", "[")}${name}, ${value(names, depth)}`;
    return `exists ${name} { ${other} := ${call}${call.includes("[" + name) ? "]" : ")"}; ${other} + ${name} }`;
  }
  /** A call that has to wait for its argument, which may then have two values. */
  function late(names: readonly string[], depth: number): string {
    const [name, result] = [fresh(), fresh()];
    const given = pick(value(names, depth), `(${value(names, 0)} | ${value(names, 0)})`);
    const call = `${pick("sign", "size", "hidden", "twice")}(${pick(name, name, `${name} + 1`)})`;
    return `(for (${name}: int; ${result} := ${call}; ${name} = ${given}) { ${result} })[0]`;
  }
  function block(names: readonly string[], depth: number): string {
    if (below(3) === 0) {
      // The first name waits for the second.
      const [first, second] = [fresh(), fresh()];
      const late = `${first} = ${second} + ${below(3)}; ${second} = ${value(names, depth)}`;
      return `exists ${first}, ${second} { ${late}; ${value([...names, first, second], depth)} }`;
    }
    const [lines, known] = steps(names, depth, false);
    return `{ ${lines === "" ? "" : `${lines}; `}${value(known, depth)} }`;
  }
  function branch(names: readonly string[], depth: number): string {
    const [lines, known] = steps(names, depth, true);
    const condition = lines === "" ? `${value(names, 0)} > 1` : lines;
    return `(if (${condition}) then { ${value(known, depth)} } else { ${value(names, depth)} })`;
  }
  const definitions = Array.from({ length: 3 + below(3) }, (_, at) => {
    const isSure = below(3) > 0;
    const where =
      below(3) === 0 ? pick(" where y > 0", " where (z := y + 1; z > 0)", ...conditions) : "";
    const names = /\bz\b/.test(where) ? ["x", "y", "z"] : ["x", "y"];
    const [lines, known] = steps(names, 1, !isSure);
    const body = `${lines === "" ? "" : `${lines}; `}${value(known, 2)}`;
    const head = `f${at}(x: ${typeFor([])}, y: ${typeFor([])}${where})${isSure ? "" : "<decides>"}`;
    const result = `${head}: ${typeFor(names)} := { ${body} };`;
    functions.push({ name: `f${at}`, isSure });
    return result;
  });
  const calls = Array.from({ length: 3 }, () => `all { ${value([], 1)} }`);
  return `${types}\n  ${definitions.join("\n  ")}\n  list((1, (2, ()))); (${calls.join(", ")})`;
}
