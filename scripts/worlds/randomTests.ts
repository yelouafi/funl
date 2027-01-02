// Random types that are no more than a test, and functions that take them. What
// is read from such a type has to mean the same as running it, also where it is
// negated: `if (t[x]) then { 1 = 2 } else { x }`.
import type { Random } from "./randomTypes.ts";

const none = "1 = 2";
const kinds = [
  "number",
  "tuple",
  "equal",
  "same",
  "type",
  "type",
  "parts",
  "items",
  "not",
  "not",
  "either",
] as const;
/** `withLetters` has tests for characters too. */
export function testProgram({ chance, one }: Random, withLetters = false): string {
  const builtins = withLetters ? ["tuple", "int", "char", "string"] : ["tuple", "int"];
  /** Names that hold a value, and whether that is surely an integer. */
  type Names = ReadonlyMap<string, boolean>;
  let made = 0;
  const texts = ["upto(n: int) := ((x: any)<decides> => { int[x] <= n; x })"];
  const types: string[] = [];

  const numberIn = (names: Names): string => {
    const numbers = [...names].flatMap(([name, isNumber]) => (isNumber ? name : []));
    const simple = (): string =>
      numbers.length > 0 && chance(0.4) ? one(numbers) : one(["0", "1", "2"]);
    return chance(0.2) ? `${simple()} + ${simple()}` : simple();
  };
  /** What has to hold of a name, and what is known of it after that. */
  function test(of: string, names: Names, depth: number): readonly [string, Names] {
    const isNumber = names.get(of) === true;
    const sure = new Map(names).set(of, true);
    const other = one([...names.keys()]);
    const inner = `v${made++}`;
    if (withLetters && chance(0.3)) {
      const letter = (): string => one(["'a'", "'a'", "'b'"]);
      return one<() => readonly [string, Names]>([
        () => [`char[${of}]`, names],
        () => [`string[${of}]`, names],
        () => [`${of} = ${letter()}`, names],
        () => [`${letter()} = ${of}`, names],
        () => [`${of} = ${one(['"a"', '"ab"', "('a', 1)", "('b',)"])}`, names],
        () => [`${of} = (${letter()} | ${letter()} | 1)`, names],
      ])();
    }
    switch (one(kinds)) {
      case "number":
        return isNumber
          ? [`${of} ${one(["<", "<=", ">", ">="])} ${numberIn(names)}`, names]
          : [`${numberIn(names)} ${one(["<=", ">"])} int[${of}]`, sure];
      case "tuple":
        return [`${one(builtins)}[${of}]`, names];
      case "equal":
        return [`${of} = ${one([numberIn(names), "()", "(1,)", "(0, 1)"])}`, names];
      case "same":
        return [`${of} = ${other}`, names];
      case "type":
        // The name may hold a tuple, for which the maker gives no type at all.
        if (chance(0.5)) return [`upto[${chance(0.6) ? other : numberIn(names)}][${of}]`, names];
        return types.length === 0 ? [`int[${of}]`, sure] : [`${one(types)}[${of}]`, names];
      case "parts": {
        // Such a type is not read, but taken as a relation. So most have none.
        if (depth === 0 || chance(0.7)) return [`tuple[${of}]`, names];
        const parts = [inner, `v${made++}`].slice(0, one([1, 2, 2]));
        const inside = new Map([...names, ...parts.map((part) => [part, false] as const)]);
        const tests = parts.map((part) => test(part, inside, depth - 1)[0]);
        const shape = `(${parts.join(", ")}${parts.length === 1 ? "," : ""})`;
        return [`exists ${parts.join(", ")} { ${of} = ${shape}; ${tests.join("; ")} }`, names];
      }
      case "items": {
        if (depth === 0) return [`tuple[${of}]`, names];
        // Each choice in a loop doubles the cases, so most have none.
        const [each] = test(inner, new Map([...names, [inner, false]]), chance(0.1) ? 1 : 0);
        const last = chance(0.15) ? one(["0", of]) : inner;
        return [`tuple[${of}]; for (${inner}: ${of}) { ${each}; ${last} }`, names];
      }
      case "not":
        return depth === 0
          ? [`int[${of}]`, sure]
          : [`if (${tests(of, names, depth - 1)}) then { ${none} } else { 0 }`, names];
      case "either": {
        if (depth === 0) return [`tuple[${of}]`, names];
        const sides = [tests(of, names, depth - 1), tests(of, names, depth - 1)] as const;
        return chance(0.3)
          ? [`if ((${sides[0]}; 0) | (${sides[1]}; 0)) then { 0 } else { ${none} }`, names]
          : [`if (${test(of, names, 0)[0]}) then { ${sides[0]} } else { ${sides[1]} }`, names];
      }
    }
  }
  function tests(of: string, names: Names, depth: number): string {
    const [first, after] = test(of, names, depth);
    return chance(0.5) ? first : `${first}; ${test(of, after, depth)[0]}`;
  }
  /** Mostly the argument, as a type gives back what it accepts. In the last another x. */
  const given = (): string =>
    chance(0.2) ? one(["0", "(x, x)", "if (x := 7) then { x } else { x }"]) : "x";

  for (const name of chance(0.5) ? ["t"] : ["t", "u"]) {
    texts.push(
      `${name}(x: any)<decides> := { ${tests("x", new Map([["x", false]]), 2)}; ${given()} }`,
    );
    types.push(name);
  }
  // This one depends on a value, that may be no integer.
  const names = new Map([
    ["x", false],
    ["n", chance(0.5)],
  ]);
  const domain = names.get("n") === true ? "int" : "any";
  texts.push(
    `w(n: ${domain}) := ((x: any)<decides> => { ${tests("x", names, 2)}; ${given()} })`,
    `list(p: any) := ((x: any)<decides> => { if (x = ()) then { x } else { exists h, r { x = (h, r); p[h]; list[p][r]; x } } })`,
  );
  const type = (): string =>
    chance(0.15)
      ? one(["list[t]", "list[w[n]]"])
      : one([
          ...types,
          "w[n]",
          "w[n]",
          "w[1]",
          "tuple",
          ...(withLetters ? ["char", "string"] : []),
        ]);
  const body = (): string => {
    if (chance(0.6)) return "x";
    const by = one([...types, "w[n]"]);
    return one([`${by}[x]`, `{ r := for (k: x) { ${by}[k] }; r }`, `for (k: x) { ${by}[k] }`]);
  };
  for (const f of ["f", "g"]) {
    const range = chance(0.5) ? "" : `: ${type()}`;
    texts.push(`${f}(n: ${one(["any", "int", "t"])}, x: ${type()})<decides>${range} := ${body()}`);
  }
  return `${texts.join(";\n")};\n0`;
}
