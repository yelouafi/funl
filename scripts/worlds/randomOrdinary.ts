// Random programs of the kind that people write: small types of their own,
// records, lists, tables, folds and searches. They are right by construction,
// so whatever isn't proved of them is a gap in the checker, not a mistake.
import type { Random } from "./randomTypes.ts";

type Kind =
  | { readonly is: "int" }
  | { readonly is: "nat" }
  | { readonly is: "choice"; readonly from: number; readonly to: number }
  | { readonly is: "record"; readonly fields: readonly Named[] }
  | { readonly is: "list"; readonly item: Named };
/** A type of the program, by its name. */
interface Named {
  readonly name: string;
  readonly kind: Kind;
}
/** An expression that surely has a value of this type. */
interface Known {
  readonly text: string;
  readonly type: Named;
}
interface Callable {
  readonly name: string;
  readonly parameters: readonly Named[];
  readonly result: Named;
  readonly effect: "" | "<decides>" | "<iterates>";
}
interface Scope {
  readonly known: readonly Known[];
  readonly functions: readonly Callable[];
}
const int: Named = { name: "int", kind: { is: "int" } };
const nat: Named = { name: "nat", kind: { is: "nat" } };
const mostInTable = 3;

export function ordinaryProgram({ chance, one }: Random): string {
  let made = 0;
  const fresh = (letter: string): string => `${letter}${made++}`;
  const some = <Item>(length: number, make: (at: number) => Item): readonly Item[] =>
    Array.from({ length }, (_, at) => make(at));

  const natText = one([
    "nat(n: int)<decides> := { n >= 0; n }",
    "nat(n: int)<decides> := { 0 <= n; n }",
    "nat(n: int where 0 <= n) := n",
  ]);
  const from = one([0, 1]);
  const to = from + one([1, 2, 3]);
  const choice: Named = { name: "colour", kind: { is: "choice", from, to } };
  const values = some(to - from + 1, (at) => String(from + at));
  const choiceText = one([
    `colour(c := (${values.join(" | ")})) := c`,
    `colour(c: int)<decides> := { ${from} <= c; c <= ${to}; c }`,
    `colour(c: int)<decides> := { ${values.map((value) => `(c = ${value})`).join(" | ")}; c }`,
  ]);
  const recordOf = (name: string, fields: readonly Named[]): readonly [Named, string] => {
    const names = fields.map((_, at) => `p${at}`);
    const parts = names.join(", ");
    const tests = fields.map((field, at) => `${field.name}[p${at}]`).join("; ");
    const text = one([
      `${name}(${fields.map((field, at) => `p${at}: ${field.name}`).join(", ")}) := (${parts})`,
      `${name}(r: any)<decides> := exists ${parts} { r = (${parts}); ${tests}; r }`,
    ]);
    return [{ name, kind: { is: "record", fields } }, text];
  };
  const listOf = (name: string, item: Named): readonly [Named, string] => [
    { name, kind: { is: "list", item } },
    `${name}(xs: tuple)<decides> := for (x: xs) { ${item.name}[x] }`,
  ];
  const simple = [nat, choice, int];
  const [record, recordText] = recordOf(
    "item",
    some(one([2, 2, 3]), () => one(simple)),
  );
  const [list, listText] = listOf("items", one([record, record, nat, choice]));
  const [holder, holderText] = recordOf("shop", [one(simple), list]);
  const types = [nat, nat, choice, int, record, list, list, holder];

  const fits = (type: Named, wanted: Named): boolean =>
    type.name === wanted.name ||
    (wanted.kind.is === "int" && (type.kind.is === "nat" || type.kind.is === "choice")) ||
    (wanted.kind.is === "nat" && type.kind.is === "choice");
  /** What is known, and the parts of the records in it. */
  function within(each: Known): readonly Known[] {
    if (each.type.kind.is !== "record") return [each];
    const parts = each.type.kind.fields.map((type, at) => ({ text: `${each.text}[${at}]`, type }));
    return [each, ...parts.flatMap(within)];
  }
  const knownAs = (wanted: Named, scope: Scope): readonly string[] =>
    scope.known
      .flatMap(within)
      .filter(({ type }) => fits(type, wanted))
      .map(({ text }) => text);
  const adding = (scope: Scope, ...known: readonly Known[]): Scope => ({
    ...scope,
    known: [...scope.known, ...known],
  });
  const listsIn = (scope: Scope): readonly (readonly [string, Named])[] =>
    scope.known
      .flatMap(within)
      .flatMap(({ text, type }) => (type.kind.is === "list" ? [[text, type.kind.item]] : []));

  function constant({ kind }: Named): string {
    switch (kind.is) {
      case "int":
        return one(["0", "1", "7"]);
      case "nat":
        return one(["0", "1", "2", "10"]);
      case "choice":
        return String(one([kind.from, kind.to]));
      case "record":
        return `(${kind.fields.map(constant).join(", ")})`;
      case "list":
        return one(["()", `(${constant(kind.item)},)`]);
    }
  }
  const callOf = ({ name, parameters, effect }: Callable, scope: Scope, depth: number): string => {
    const args = parameters.map((type) => value(type, scope, depth)).join(", ");
    return effect === "" ? `${name}(${args})` : `${name}[${args}]`;
  };
  /** Something that may fail, and what is known where it doesn't. */
  function condition(scope: Scope, depth: number): readonly [string, Scope] {
    const number = () => value(one([int, nat]), scope, depth - 1);
    const compared = (): readonly [string, Scope] => {
      // About something that is known, and not itself: a test that always fails would hide
      // what comes after it.
      const numbers = knownAs(int, scope);
      const left = numbers.length > 0 ? one(numbers) : number();
      const right = number();
      const other = left === right ? constant(int) : right;
      return [`${left} ${one(["<", "<=", ">", ">=", "="])} ${other}`, scope];
    };
    const lists = listsIn(scope);
    const tests = scope.functions.filter(({ effect }) => effect === "<decides>");
    const ways: (() => readonly [string, Scope])[] = [compared, compared];
    if (lists.length > 0)
      ways.push(() => {
        const [text, type] = one(lists);
        const name = fresh("x");
        return [`${name} := ${text}[${one(["0", "0", "1"])}]`, adding(scope, { text: name, type })];
      });
    if (tests.length > 0)
      ways.push(() => {
        const called = one(tests);
        const name = fresh("y");
        const known = adding(scope, { text: name, type: called.result });
        return [`${name} := ${callOf(called, scope, depth - 1)}`, known];
      });
    return one(ways)();
  }
  /** An expression that has exactly one value, of the type. */
  function value(type: Named, scope: Scope, depth: number): string {
    const known = knownAs(type, scope);
    const leaf = () => (known.length > 0 && chance(0.85) ? one(known) : constant(type));
    if (depth <= 0) return leaf();
    const inner = (of: Named, inside = scope) => value(of, inside, depth - 1);
    const ways: (() => string)[] = [
      leaf,
      () => {
        const [test, inside] = condition(scope, depth - 1);
        return `(if (${test}) then { ${inner(type, inside)} } else { ${inner(type)} })`;
      },
    ];
    const total = scope.functions.filter(
      ({ effect, result }) => effect === "" && fits(result, type),
    );
    if (total.length > 0) {
      ways.push(() => callOf(one(total), scope, depth - 1));
      ways.push(() => callOf(one(total), scope, depth - 1));
    }
    const { kind } = type;
    switch (kind.is) {
      case "int":
        ways.push(() => `(${inner(int)} ${one(["+", "-", "*"])} ${inner(int)})`);
        break;
      case "nat":
        ways.push(
          () => `(${inner(nat)} ${one(["+", "+", "*"])} ${inner(nat)})`,
          () => {
            const [more, less] = [leaf(), leaf()];
            return `(if (${more} >= ${less}) then { ${more} - ${less} } else { 0 })`;
          },
        );
        break;
      case "choice":
        ways.push(
          () => `(${kind.from + kind.to} - ${leaf()})`,
          () => {
            const table = some(kind.to - kind.from + 1, () => constant(type)).join(", ");
            return `(${table})[${leaf()}${kind.from === 0 ? "" : ` - ${kind.from}`}]`;
          },
        );
        break;
      case "record":
        ways.push(() => `(${kind.fields.map((field) => inner(field)).join(", ")})`);
        break;
      case "list": {
        const items = listsIn(scope);
        ways.push(
          () => `(${inner(kind.item)},)`,
          () => `(${inner(type)} + ${inner(type)})`,
        );
        if (items.length > 0)
          ways.push(
            () => {
              const [text, item] = one(items);
              const name = fresh("x");
              return `for (${name}: ${text}) { ${inner(kind.item, adding(scope, { text: name, type: item }))} }`;
            },
            () => {
              const [text, item] = one(items);
              const name = fresh("x");
              const inside = adding(scope, { text: name, type: item });
              const [test, after] = condition(inside, depth - 1);
              const body = inner(kind.item, after);
              return chance(0.5)
                ? `for (${name}: ${text}; ${test}) { ${body} }`
                : `all { ${name}: ${text}; ${test}; ${body} }`;
            },
          );
      }
    }
    return one(ways)();
  }

  function definition(name: string, functions: readonly Callable[]): readonly [string, Callable] {
    const parameters = some(one([1, 2, 2]), () => one(types));
    const result = one(types);
    const names = parameters.map((type, at): Known => ({ text: `a${at}`, type }));
    const scope: Scope = { known: names, functions };
    const head = (extra: readonly string[], effect: string): string => {
      const all = [...names.map(({ text, type }) => `${text}: ${type.name}`), ...extra].join(", ");
      return `${name}(${all})${effect}`;
    };
    const range = `: ${result.name}`;
    const plain = (): readonly [string, Callable] => [
      `${head([], "")}${chance(0.75) ? range : ""} := ${value(result, scope, 3)}`,
      { name, parameters, result, effect: "" },
    ];
    const test = (): readonly [string, Callable] => {
      const [first, inside] = condition(scope, 2);
      return [
        `${head([], "<decides>")}${chance(0.75) ? range : ""} := { ${first}; ${value(result, inside, 2)} }`,
        { name, parameters, result, effect: "<decides>" },
      ];
    };
    const search = (): readonly [string, Callable] => {
      const lists = listsIn(scope);
      const item = one([record, choice, nat]);
      const table = `(${some(mostInTable, () => constant(item)).join(", ")})`;
      const [text, type] = lists.length > 0 && chance(0.6) ? one(lists) : ([table, item] as const);
      const x = fresh("x");
      const inside = adding(scope, { text: x, type });
      const [first, after] = condition(inside, 1);
      const body = `${x}: ${text}; ${first}; ${value(result, after, 1)}`;
      const isOne = chance(0.6);
      const effect = isOne ? "<decides>" : "<iterates>";
      return [
        `${head([], effect)}${range} := ${isOne ? `one { ${body} }` : `{ ${body} }`}`,
        { name, parameters, result, effect },
      ];
    };
    const fold = (): readonly [string, Callable] => {
      const [text, type] = one(listsIn(adding(scope, { text: "xs", type: list })));
      const inside = adding(scope, { text: "x", type }, { text: "i", type: nat });
      const again = `${name}(${[...names.map((each) => each.text), ...(text === "xs" ? ["xs"] : []), "i + 1"].join(", ")})`;
      const own = value(nat, inside, 1);
      const sum = one([
        `${own} + ${again}`,
        `(if (${condition(inside, 1)[0]}) then { 1 + ${again} } else { ${again} })`,
      ]);
      const extra = [...(text === "xs" ? [`xs: ${list.name}`] : []), "i: nat"];
      return [
        `${head(extra, "")}: nat := if (x := ${text}[i]) then { ${sum} } else { 0 }`,
        {
          name,
          parameters: [...parameters, ...(text === "xs" ? [list] : []), nat],
          result: nat,
          effect: "",
        },
      ];
    };
    const repeat = (): readonly [string, Callable] => {
      const inside = adding(scope, { text: "s", type: result });
      const args = names.map((each) => each.text);
      return [
        `${head([`s: ${result.name}`, "n: nat"], "")}${range} := if (n = 0) then { s } else { ${name}(${[...args, value(result, inside, 2), "n - 1"].join(", ")}) }`,
        { name, parameters: [...parameters, result, nat], result, effect: "" },
      ];
    };
    return one([plain, plain, plain, test, search, fold, repeat])();
  }

  let functions: readonly Callable[] = [];
  const texts: string[] = [natText, choiceText, recordText, listText, holderText];
  for (const name of ["f", "g", "h", "k"]) {
    const [text, callable] = definition(name, functions);
    texts.push(text);
    functions = [...functions, callable];
  }
  return `${texts.join(";\n")};\n0`;
}
