// Change values a little, to find calls that go wrong where small ones don't:
// numbers that the program mentions, and items that occur twice.
import { parse } from "../../src/index.ts";
import { isLetter, itemsOf } from "./core.ts";
import type { Value } from "./core.ts";

export type Random = (below: number) => number;
/** Always the same numbers, so that a message can be seen again. */
export function randomFrom(seed: number): Random {
  let state = seed;
  return (below) => {
    state = (Math.imul(state, 1_103_515_245) + 12_345) & 0x7fffffff;
    return Math.floor((state / 0x80000000) * below);
  };
}

/** With more numbers than these in the text, what they are apart isn't used. */
const mostWritten = 12;
/** The integers in a program's text, what they are apart, and their neighbours. */
export function numbersNear(source: string): readonly bigint[] {
  const written: bigint[] = [];
  JSON.stringify(parse(source), (_, part: unknown) => {
    if (typeof part === "bigint") written.push(part);
    return typeof part === "bigint" ? null : part;
  });
  const own = [...new Set(written)];
  const apart = own.length > mostWritten ? [] : own.flatMap((a) => own.map((b) => a - b));
  const near = [...own, ...apart].flatMap((each) => [each - 1n, each, each + 1n]);
  return [...new Set([0n, 1n, 2n, 3n, ...near])];
}

const [a, b] = [{ letter: "a" }, { letter: "b" }];
const integersIn = (value: Value): readonly bigint[] =>
  typeof value === "bigint" ? [value] : itemsOf(value).flatMap(integersIn);

/** The arguments with one change somewhere in them. */
export function changed(
  args: readonly Value[],
  numbers: readonly bigint[],
  random: Random,
): readonly Value[] {
  const pick = <Item>(all: readonly Item[]): Item | undefined => all[random(all.length)];
  const within = integersIn(args);
  /** A number of the program, or one that is somewhere in the arguments. */
  const number = () => pick(within.length > 0 && random(2) === 0 ? within : numbers) ?? 0n;
  const change = (value: Value): Value => {
    if (typeof value === "bigint") return number();
    if (isLetter(value)) return pick([a, b, number()]) ?? value;
    const at = random(value.length);
    const item = value[at];
    if (item === undefined) return value;
    const [before, after] = [value.slice(0, at), value.slice(at + 1)];
    switch (random(6)) {
      case 0:
        return [...before, item, item, ...after];
      case 1:
        return [...before, ...after];
      case 2:
        return [...before, item, change(item), ...after];
      default:
        return [...before, change(item), ...after];
    }
  };
  const at = random(args.length);
  return args.map((arg, index) => (index === at ? change(arg) : arg));
}

/** The same arguments with one part left out, or one number closer to 0. */
export function smaller(args: readonly Value[]): readonly (readonly Value[])[] {
  const less = (value: Value): readonly Value[] => {
    if (typeof value === "bigint")
      return [0n, 1n, 2n].filter((each) => each < (value < 0n ? -value : value));
    if (isLetter(value)) return [];
    const without = value.map((_, at) => value.filter((_, other) => other !== at));
    return [...without, ...inEach(value)];
  };
  const inEach = (values: readonly Value[]): readonly (readonly Value[])[] =>
    values.flatMap((value, at) =>
      less(value).map((each) => values.map((old, index) => (index === at ? each : old))),
    );
  return inEach(args);
}
