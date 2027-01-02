import type { Random } from "./variants.ts";

/**
 * Random programs to run on the Machine and as JavaScript, for what could go wrong in `compile.ts`:
 * several answers and what comes after them, calls at the end of a function with other ways left,
 * names that get a value later, in a branch or in both alternatives, names that hide others, tuples
 * of another length, places outside of a tuple, and functions that are values.
 * They need no proof here. Many get stuck on the Machine, and those say nothing.
 */
export function programWithAnswers(below: Random): string {
  const pick = <T>(first: T, ...others: readonly T[]): T =>
    others[below(others.length + 1) - 1] ?? first;
  /** From a few names only, so that some hide others. */
  const fresh = (): string => pick("a", "b", "c", "d", "e");
  type Names = readonly string[];
  const simple = (names: Names): string => pick(String(below(4)), ...names, ...names);

  /** A number, in `isSure` contexts without other answers. */
  function value(names: Names, depth: number): string {
    if (depth === 0) return simple(names);
    const inner = (): string => value(names, depth - 1);
    return pick(
      () => simple(names),
      () => `(${inner()} ${pick("+", "-", "*")} ${simple(names)})`,
      () => `(${inner()} | ${inner()})`,
      () => `(${simple(names)}, ${inner()}, ${simple(names)})[${pick(simple(names), inner())}]`,
      () => `many(${inner()})`,
      () => `first[${inner()}, ${simple(names)}]`,
      () => `${pick("round", "turn")}[${inner()}, ${simple(names)}]`,
      () => `{ ${steps(names, depth - 1)} }`,
      () => `{ ${steps(names, depth - 1)} }`,
      () => `(if (${steps(names, depth - 1)}) then { ${inner()} } else { ${inner()} })`,
      () => `one { ${steps(names, depth - 1)} }`,
      () => `all { ${steps(names, depth - 1)} }[${below(3)}]`,
      () => late(names, depth - 1),
      () => branches(names, depth - 1),
      () => loop(names, depth - 1),
      () => closure(names, depth - 1),
      () => tuples(names, depth - 1),
    )();
  }
  /** Some steps and a value. */
  function steps(names: Names, depth: number): string {
    const lines: string[] = [];
    let known = names;
    for (let left = below(3); left > 0; left--) {
      const name = fresh();
      // A name can be declared once in a block.
      if (lines.some((line) => line.startsWith(`${name} :=`)) || below(3) === 0) {
        const test = `${simple(known)} ${pick("=", "<", ">=")} ${value(known, depth)}`;
        lines.push(pick(test, value(known, depth)));
      } else {
        // The new name means something else in all of the block.
        known = known.filter((each) => each !== name);
        if (lines.length > 0 && names.includes(name)) continue;
        lines.push(`${name} := ${value(known, depth)}`);
        known = [...known, name];
      }
    }
    return [...lines, value(known, depth)].join("; ");
  }
  /** Names that are used before they have a value. */
  function late(names: Names, depth: number): string {
    const [one, other] = pick(["p", "q"], ["r", "s"]);
    if (one === undefined || other === undefined) return "0";
    const both = [...names, one, other];
    // A name that means something else inside, and outside again, while a step waits.
    const [hidden] = names.slice(below(names.length + 1));
    if (hidden !== undefined && below(3) === 0) {
      const given = `${other} = ${value(names, depth)}`;
      return pick(
        `exists ${other} { (exists ${hidden} { ${hidden} = ${other} + 1; ${given}; ${hidden} }) + ${hidden} }`,
        `exists ${other} { ${one} := (exists ${hidden} { ${hidden} = (${other}, 2); ${hidden} }); ${given}; ${one}[0] - ${hidden} }`,
      );
    }
    const use = pick(
      `${one} = ${other} + ${simple(names)}`,
      `${one} = ${pick("twice", "half")}[${other}]`,
      `${one} = (4, 5, 6)[${other}]`,
      `${one} = ${other}`,
      `(${one}, 1) = (${other}, ${simple(names)}${pick("", "", ", 2")})`,
      `${other} > ${simple(names)}; ${one} = 1`,
    );
    const test = pick("", `${one} < ${simple(names)};`, `${one} = ${simple(names)};`);
    return `exists ${one}, ${other} { ${use}; ${test} ${other} = ${value(names, depth)}; ${simple(both)} }`;
  }
  /** Names from outside that get their value in an alternative or a branch. */
  function branches(names: Names, depth: number): string {
    const inner = (): string => value(names, depth);
    const [left, right] = [
      `{ u = ${inner()}; w = ${inner()} }`,
      `{ w = ${inner()}; u = ${inner()} }`,
    ];
    const both = pick(
      `(${left} | ${right})`,
      `(if (${steps(names, depth)}) then ${left} else ${right})`,
    );
    // A name that only one of the two gives a value, and that is given one later.
    const half = `exists u { ({ u = ${simple(names)} } | ${inner()}); u = ${simple(names)}; u }`;
    return pick(half, `exists u, w { ${both}; ${simple([...names, "u", "w"])} + w }`);
  }
  function loop(names: Names, depth: number): string {
    const name = fresh();
    const inner = [...names.filter((each) => each !== name), name];
    const from = pick(
      `${name} := ${value(names, depth)}`,
      `exists i { ${name} := (3, 1, 2)[i] }; i < ${simple(names)}`,
      `${name}: (${simple(names)}, ${simple(names)})`,
    );
    const condition = from.startsWith("exists") ? `${name} := (1 | 2 | 3)` : from;
    return `for (${condition}) { ${pick("", `${name} > ${simple(names)}; `)}${simple(inner)} + ${simple(inner)} }[${below(3)}]`;
  }
  function closure(names: Names, depth: number): string {
    const made = `((m: any) => m ${pick("+", "-")} ${simple(names)})`;
    return `{ h := ${made}; k := (h, twice); k[${below(2)}][${value(names, depth)}] }`;
  }
  function tuples(names: Names, depth: number): string {
    const pair = `(${value(names, depth)}, ${simple(names)})`;
    return pick(
      `exists x, y { (x, y) = ${pair}; x - y }`,
      `exists x, y { ${pair} = (x, y${pick("", ", 1")}); x + y }`,
      `{ t := ${pair}; t = ${pair}${pick("", ` + ${pair}`)}; t[0] }`,
      `{ t := ${pair} + ${pair}; exists i { t[i] = ${simple(names)}; i } }`,
      `{ t := ${pair}; (t, 1) = (${pair}${pick("", " + (1,)")}, 1); t[1] }`,
      `exists i { ${pair}[i]; i }`,
    );
  }
  /** Calls itself at the end, also where other ways are left. */
  const again = (): string => `round[n - 1, ${value(["n", "m"], 0)}${pick("", " + 1")}]`;
  const ends = (): string =>
    pick(value(["n", "m"], 1), `{ m > ${below(4)}; m }`, `{ n = ${below(3)}; m }`);
  return `
  twice(n: any)<decides> := n * 2;
  half(n: any)<decides> := one { m: int; (0, 2, 4)[m] = n; m };
  many(n: any)<iterates> := (n | { n > ${below(3)}; n < 4; n + 1 });
  round(n: any, m: any)<decides> :=
    if (n <= 0) then { one { ${ends()} } } else { one { ${pick(
      again(),
      `(${again()} | ${ends()})`,
      `(if (${ends()} > 1) then { ${again()} } else { ${ends()} })`,
      `{ g := (1 | 2); g > ${below(3)}; ${again()} }`,
      `{ many(n) > ${below(3)}; ${again()} }`,
    )} } };
  turn(n: any, m: any)<decides> :=
    if (n <= 0) then { m > 1; m } else { (turn[n - 1, m] | { m <= 1; n = ${1 + below(2)}; m + 5 }) };
  first(n: any, m: any)<decides> := one { ${steps(["n", "m"], 2)} };
  (all { ${value([], 3)} }, all { ${value([], 2)} }, all { i: int; x := (0, 1, 2)[i]; ${pick("round", "turn")}[x, ${below(5)}] })`;
}
