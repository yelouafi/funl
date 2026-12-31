// Random loops that are all items but the first, or nearly that. `restOf` in loops.ts takes one
// exact shape for `rest(xs)`, and nothing proves that it is right. So these loops have what could be
// mistaken: names from outside that get their value before or after, conditions that say nothing
// of the index, the same name in two places, and loops within loops.
import type { Random } from "./randomTypes.ts";

function loop({ chance, one }: Random): string {
  const before: string[] = ["ys := xs"];
  const after: string[] = [];
  const own: string[] = [];
  /** A name for a number, from the loop itself or from outside, mostly with its value first. */
  const named = (name: string, value: string | null): string => {
    const lines = value === null ? [`${name}: int`] : [`${name}: int`, `${name} = ${value}`];
    if (chance(0.75)) own.push(...lines);
    else if (chance(0.5) || value === null) before.push(...lines);
    else {
      // The Machine lets a program use a name before the line that declares it.
      (chance(0.5) ? before : after).push(`${name}: int`);
      after.push(`${name} = ${value}`);
    }
    return name;
  };
  const index = named("i", null);
  // Sometimes its value comes when the loop is over.
  if (before.includes("i: int")) after.push("i = n");
  const zero = chance(0.3) ? named("z", one(["0", "0", "n"])) : one(["0", "0", "0", "0", "1", "n"]);
  const comparison = one([
    `${index} > ${zero}`,
    `${zero} < ${index}`,
    `${index} > ${zero}`,
    `${index} >= ${zero}`,
  ]);
  const from = one(["xs", "xs", "xs", "ys", "(n, m, n)"]);
  const other = chance(0.15) ? named("k", own.includes("i: int") ? "n" : index) : index;
  const lookup = `${from}[${other}]`;
  if (other === "k" && own.includes("i: int") && chance(0.7)) own.push("k = i");
  const extra = [
    "n = m",
    "xs = (n, m)",
    `${index} = n`,
    `${zero} = 0`,
    `int[${index}]`,
    "n = 1",
    "c: int; c = n",
    "c: int; d: int; c = d",
    `${index} > 0`,
  ];
  const results = [
    [lookup],
    [lookup],
    [lookup],
    [`x := ${lookup}`, "x"],
    [`${lookup} = ${one([zero, index, "n", "0"])}`],
    [lookup, index],
    [`(${lookup},)`],
  ];
  const [first = lookup, ...last] = one(results);
  const middle = chance(0.3) ? [comparison, one(extra)] : [comparison];
  const isLate = last.length > 0 && chance(0.3);
  const body = isLate ? [first, ...middle, ...last] : [...middle, first, ...last];
  const all = `all { ${[...own, ...body].join("; ")} }`;
  // The item of the loop around it is one more name from outside.
  const inside = chance(0.15)
    ? `for (o: xs) { ${all.replace(lookup, one([lookup, `${lookup} = o`]))} }`
    : all;
  const whole = chance(0.15) ? "r = (m,)" : null;
  const result = one(["r", "r", "r[0]", "r[1]"]);
  return [...before, `r := ${inside}`, ...(whole === null ? [] : [whole]), ...after, result].join(
    "; ",
  );
}

/** Four functions with such a loop, that may fail and take any tuple. */
export function loopProgram(random: Random): string {
  const names = ["f", "g", "h", "k"];
  const texts = names.map((name) => {
    const effect = random.one(["<decides>", ""]);
    return `${name}0(xs: tuple, n: int, m: int)${effect} := { ${loop(random)} }`;
  });
  return [...texts, "0"].join(";\n");
}
