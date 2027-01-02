// Which functions of a program have one answer at most.
import type { Lambda } from "./program.ts";

/** Whether each function of a program has one answer at most, by its name. */
export type Single = ReadonlyMap<string, boolean>;

/**
 * A proved function that is declared to have one answer at most is believed. Each of the others is taken
 * to have one until `hasOneAnswer` says otherwise, so recursion doesn't count against it.
 */
export function singleFunctions(
  functions: ReadonlyMap<string, Lambda>,
  proved: ReadonlySet<string>,
  hasOneAnswer: (lambda: Lambda, single: Single) => boolean,
): Single {
  /** `f'trusted` is a version of f, and only f says how many answers it has. */
  const original = (name: string): string => {
    const own = name.slice(0, Math.max(0, name.lastIndexOf("'")));
    return functions.has(own) ? own : name;
  };
  const isBelieved = (name: string): boolean => {
    const effect = functions.get(original(name))?.declared?.effect;
    return proved.has(original(name)) && effect !== undefined && effect !== "iterates";
  };
  const single = new Map<string, boolean>();
  for (const name of functions.keys()) single.set(name, true);
  for (let isNew = true; isNew;) {
    isNew = false;
    for (const [name, lambda] of functions) {
      if (single.get(name) === false || isBelieved(name) || hasOneAnswer(lambda, single)) continue;
      single.set(name, false);
      isNew = true;
    }
  }
  return single;
}
