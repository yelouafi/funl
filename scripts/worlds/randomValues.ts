// Random functions over types that depend on values: `vec[int, n - 1]`, and
// numbers that are only equal, or in range, after a test.
import type { Random } from "./randomTypes.ts";

const makers = `list(t: any) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); t[h]; list[t][r]; xs } } });
vec(t: any, n: int) := ((xs: any)<decides> => { if (xs = ()) then { n = 0; xs } else { n > 0; exists h, r { xs = (h, r); t[h]; vec[t, n - 1][r]; xs } } });
up(low: int) := ((xs: any)<decides> => { if (xs = ()) then { xs } else { exists h, r { xs = (h, r); low <= int[h]; up[h][r]; xs } } });
upto(n: int) := ((x: any)<decides> => { 0 <= int[x]; x <= n; x });
nat(n: any)<decides> := { 0 <= int[n]; n };
under(n: nat) := ((x: any)<decides> => { int[x] <= n; x })`;

/** A type of lists that depends on a number, and how a function goes through one. */
interface Family {
  readonly type: (argument: string) => string;
  /** The number for the rest of a list, from that for the list. */
  readonly rest: (argument: string) => string;
  /** What may stand for its first item. */
  readonly items: readonly string[];
}
const families: readonly Family[] = [
  {
    type: (n) => `vec[int, ${n}]`,
    rest: (n) => `${n} - 1`,
    items: ["h", "h + 1", "0", "n", "m"],
  },
  { type: (n) => `up[${n}]`, rest: () => "h", items: ["h"] },
  { type: (n) => `list[upto[${n}]]`, rest: (n) => n, items: ["h", "0", "n - h"] },
  { type: (n) => `list[under[${n}]]`, rest: (n) => n, items: ["h", "h - 1", "0", "n"] },
];
/** Tests after which another number may stand for n, or often may not. */
const equalities: readonly (readonly [test: string, number: string])[] = [
  ["m = n", "m"],
  ["m <= n; n <= m", "m"],
  ["m <= n", "m"],
  ["m = 0", "n + m"],
  ["m = 0", "n - m"],
  ["m = 0", "m"],
  ["n = m + m", "2 * m"],
  ["m >= 0", "n + m"],
  ["m = 1", "n * m"],
];

/** A few functions with one form, each right or with some mistake. */
export function valueProgram({ chance, one }: Random): string {
  const functions = [0, 1, 2].map((at) => functionText(`f${at}`));
  return `${[makers, ...functions].join(";\n")};\n0`;

  function functionText(f: string): string {
    const mistakes = chance(0.5) ? 0.3 : 0;
    const orWrong = (right: string, wrong: readonly string[]): string =>
      chance(mistakes) ? one(wrong) : right;
    const family = one(families);
    const { type, rest, items } = family;
    const [test, same] = one(equalities);
    const equates = chance(0.6);
    // The list is in the type of one number, the result in that of the other.
    const [given, made] = !equates ? ["n", "n"] : chance(0.5) ? ["n", same] : [same, "n"];
    const outer = chance(mistakes) ? one(families) : family;
    const again = orWrong(rest("n"), ["n", "n - 1", "n + 1", "h", "m"]);
    const item = orWrong(one(items), ["h", "h + 1", "0", "n", "h - 1", "()"]);
    const end = orWrong("()", ["(0, ())", "xs", "0"]);
    // Without a test this goes through the list, with one it may only pass it on.
    const walk = (call: string): string =>
      `if (xs = ()) then { ${end} } else { exists h, r { xs = (h, r); (${item}, ${call}) } }`;
    if (!equates) {
      const asks = chance(0.3) ? `if (${type(orWrong("n", ["m", "n - 1"]))}[xs]) then { ` : "";
      const body = walk(`${f}[${again}, m, r]`);
      const whole = asks === "" ? body : `${asks}${body} } else { ${one(["()", "xs"])} }`;
      return `${f}(n: int, m: int, xs: ${type(given)})<decides>: ${outer.type(made)} := { ${whole} }`;
    }
    const pass = one(["xs", "xs", `${type(orWrong(made, ["n", "m"]))}[xs]`]);
    return chance(0.6)
      ? `${f}(n: int, m: int, xs: ${type(given)})<decides>: ${outer.type(made)} := { ${test}; ${pass} }`
      : `${f}(n: int, m: int, xs: ${type(given)})<decides>: ${outer.type(made)} := if (${test.replace("; ", ", ")}) then { ${pass} } else { ${orWrong("n = 0; m = 0; xs", ["xs", "()"])} }`;
  }
}
