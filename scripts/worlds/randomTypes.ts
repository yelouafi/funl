// Random programs over recursive types of their own, for worlds-fuzz.ts.
//
// A value is a tagged tuple, as in (0, 5) and (1, left, right), or for some
// types also a bare integer. The functions take such values apart, to compute
// a number or to build another value. Many get a mistake on purpose.

/** Choices that a seed decides. */
export interface Random {
  readonly chance: (of: number) => boolean;
  readonly one: <T>(choices: readonly T[]) => T;
}
type Field =
  | { readonly kind: "int" }
  | { readonly kind: "natural" }
  | { readonly kind: "type"; readonly of: string }
  | { readonly kind: "list"; readonly of: string }
  /** Nested pairs of integers, in order if the type depends on the one before. */
  | { readonly kind: "chain"; readonly by: "chain[int]" | "rise[0]" };
interface Type {
  readonly name: string;
  /** Whether a bare integer is a value too. */
  readonly hasLeaf: boolean;
  /** The fields after the tag of each kind of tuple. The first has no types. */
  readonly forms: readonly (readonly Field[])[];
  /** How some values come out as another one, as in `t(x: any) := (0, 1)`. */
  readonly changes: "no" | "openly" | "shadowed";
  /** Whether its lists are checked by a function that makes types. */
  readonly usesMaker: boolean;
}
const helpers = `ints(xs: tuple)<decides> := for (x: xs) { int[x] };
sum(xs: ints): int := if (x := xs[0]) then { rest := for (i: int; y := xs[i]; i > 0) { y }; x + sum[rest] } else { 0 };
all_of(p: any) := ((xs: any)<decides> => { tuple[xs]; for (k: xs) { p[k] }; xs });
chain(p: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); p[h]; chain[p][r]; xs } } });
rise(low: int) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); low <= int[h]; rise[h][r]; xs } } });`;
const upTo = (count: number): readonly number[] => Array.from({ length: count }, (_, at) => at);

export function typedProgram(random: Random): string {
  const { chance, one } = random;
  const names = chance(0.4) ? ["t", "u"] : ["t"];
  const fieldOf = (name: string, isFirst: boolean): Field => {
    if (isFirst || chance(0.3))
      return one<Field>([
        { kind: "int" },
        { kind: "int" },
        { kind: "natural" },
        { kind: "chain", by: one(["chain[int]", "rise[0]"]) },
      ]);
    const of = chance(0.7) ? name : one(names);
    return chance(0.25) ? { kind: "list", of } : { kind: "type", of };
  };
  const types = names.map((name): Type => ({
    name,
    hasLeaf: chance(0.3),
    changes: chance(0.35) ? one(["openly", "shadowed"] as const) : "no",
    usesMaker: chance(0.3),
    forms: upTo(one([2, 2, 3])).map((form) =>
      upTo(one(form === 0 ? [0, 1, 1] : [1, 2, 2])).map(() => fieldOf(name, form === 0)),
    ),
  }));
  const texts = types.map((type) => typeText(type));
  const made = upTo(one([1, 2, 2])).flatMap((at) => {
    const toNumber = chance(0.5);
    const extra = chance(0.25);
    return types.map((type) => functionText(`f${at}`, type, toNumber, extra));
  });
  const [first] = types;
  if (first === undefined) throw new Error("No types");
  const main = `f0_t[${valueOf("t", 2)}${made[0]?.includes("n: int") === true ? ", 1" : ""}]`;
  return `${helpers}\n${[...texts, ...made].join(";\n")};\n${main}`;

  /** A function on each type, as those of types in it are called too. */
  function functionText(f: string, type: Type, toNumber: boolean, extra: boolean): string {
    let isWrong = chance(0.25);
    const mistake = (): boolean => {
      const now = isWrong && chance(0.5);
      if (now) isWrong = false;
      return now;
    };
    // A local function finds n outside itself.
    const isLocal = types.length === 1 && chance(0.4);
    const call = (of: string, value: string): string =>
      isLocal ? `go[${value}]` : `${f}_${of}[${value}${extra ? ", n" : ""}]`;
    // What a type gives back is used too, as it may not be what it was given.
    const isReread = (of: string): boolean =>
      chance(types.some(({ name, changes }) => name === of && changes !== "no") ? 0.5 : 0.1);
    const partOf = (field: Field, at: number): string => {
      const part = `a${at}`;
      switch (field.kind) {
        case "int":
          return mistake() ? `${part}[0]` : one([part, `${part} + 1`, `${part} * 2`]);
        case "natural":
          return mistake() ? `${part} - 1` : one([part, `${part} + 1`]);
        case "chain":
          if (toNumber) return mistake() ? part : `(if (h := ${part}[0]) then { h } else { 0 })`;
          return mistake() ? `(${part}, 1)` : one([part, `(0, ${part})`]);
        case "type":
          if (!toNumber && isReread(field.of)) return `${field.of}[${part}]`;
          return mistake() ? one([part, call(field.of, "x")]) : call(field.of, part);
        case "list": {
          if (!toNumber && isReread(field.of)) return `for (k: ${part}) { ${field.of}[k] }`;
          const all = `for (k: ${part}) { ${call(field.of, mistake() ? "x" : "k")} }`;
          return toNumber ? `sum[${mistake() ? part : all}]` : all;
        }
      }
    };
    const body = branches(type, extra ? "x + n" : "x", (fields, form) => {
      const parts = fields.map(partOf);
      if (toNumber) return [String(form), ...parts].join(" + ");
      const tag = String(mistake() ? form + 1 : form);
      return `(${[tag, ...parts].join(", ")}${parts.length === 0 ? "," : ""})`;
    });
    const range = toNumber ? "int" : type.name;
    const head = `${f}_${type.name}(x: ${type.name}${extra ? ", n: int" : ""}): ${range}`;
    return isLocal
      ? `${head} := { go(x: ${type.name}): ${range} := ${body}; go[x] }`
      : `${head} := ${body}`;
  }
  function valueOf(name: string, depth: number): string {
    const type = types.find((each) => each.name === name);
    if (type === undefined) throw new Error(`No type ${name}`);
    if (type.hasLeaf && chance(0.4)) return one(["0", "1", "2"]);
    const form = depth <= 0 ? 0 : one([...type.forms.keys()]);
    const fields = (type.forms[form] ?? []).map((field) => {
      if (field.kind === "int" || field.kind === "natural") return one(["0", "1", "2"]);
      if (field.kind === "chain")
        return one(["()", "(1, ())", field.by === "rise[0]" ? "(0, (2, ()))" : "(2, (0, ()))"]);
      if (field.kind === "type") return valueOf(field.of, depth - 1);
      const items = upTo(one([0, 1, 2])).map(() => valueOf(field.of, depth - 1));
      return `(${items.join(", ")}${items.length === 1 ? "," : ""})`;
    });
    return `(${[String(form), ...fields].join(", ")}${fields.length === 0 ? "," : ""})`;
  }
}

/** One branch for each form, with its fields as a0, a1 and so on. */
function branches(
  { hasLeaf, forms }: Type,
  leaf: string,
  bodyOf: (fields: readonly Field[], form: number) => string,
): string {
  const cases = forms.map((fields, form) => {
    const parts = fields.map((_, at) => `a${at}`);
    const shape = `x = (${[String(form), ...parts].join(", ")}${parts.length === 0 ? "," : ""})`;
    const inside = `${shape}; ${bodyOf(fields, form)}`;
    return parts.length === 0 ? inside : `exists ${parts.join(", ")} { ${inside} }`;
  });
  const [last = "x"] = cases.slice(-1);
  const all = cases
    .slice(0, -1)
    .reduceRight(
      (rest, text, form) => `if (x[0] = ${form}) then { ${text} } else { ${rest} }`,
      last,
    );
  return hasLeaf ? `if (int[x]) then { ${leaf} } else { ${all} }` : all;
}
function typeText(type: Type): string {
  const { name, hasLeaf, changes, usesMaker } = type;
  const test = (field: Field, at: number): string => {
    if (field.kind === "int") return `int[a${at}]; `;
    if (field.kind === "natural") return `0 <= int[a${at}]; `;
    if (field.kind === "chain") return `${field.by}[a${at}]; `;
    if (field.kind === "type") return `${field.of}[a${at}]; `;
    if (usesMaker) return `all_of[${field.of}][a${at}]; `;
    return `tuple[a${at}]; for (k: a${at}) { ${field.of}[k] }; `;
  };
  const body = branches(type, "x", (fields, form) => {
    const tests = fields.map(test).join("");
    if (changes === "no" || form !== 1) return `${tests}x`;
    // The x that the condition declares hides the argument.
    if (changes === "shadowed") return `${tests}if (x := a0) then { x } else { x }`;
    return `${tests}(1, ${fields.map((_, at) => `a${at}`).join(", ")}, 0)`;
  });
  return `${name}(x: any)<decides> := { ${hasLeaf ? "" : "tuple[x]; "}${body} }`;
}
