// Which part of a function is not proved. The search asks about a function as a whole and stops at
// the first case that it can't deal with, which is often an easy one that only needs a deeper look.
// So for a message each way through its `if`s is asked about on its own.
import { moveAll } from "./claims.ts";
import { complaint, within, withinShare } from "./core.ts";
import type { CorePromise, Term } from "./core.ts";
import { toLayout } from "./groups.ts";
import type { Conditions } from "./meaning.ts";
import type { Refusal } from "./prove.ts";

interface Part {
  /** When this way is taken. */
  readonly way: Conditions;
  readonly refusal: Refusal;
}
export interface Parts {
  readonly proved: readonly Conditions[];
  /** Those that fail whatever else is found about the function come first. */
  readonly refused: readonly Part[];
  /** For these there is no answer in the time or the number of cases that a message is worth. */
  readonly unknown: readonly Conditions[];
}
/** What can't be proved with a deeper look than this is seldom proved with more. */
const callDepths = [0, 1, 2];

const measuredBy =
  (measure: readonly Term[]) =>
  (promise: CorePromise): CorePromise => ({ ...promise, measure });

/** What is refused with the deepest look that has an answer, or null if there is no answer. */
function askAbout(
  refusal: Refusal,
  promises: readonly CorePromise[],
  asked: CorePromise,
): Refusal | "proved" | null {
  const { code, promise, measures = [] } = refusal;
  const [relation, ...library] = code;
  if (relation === undefined) return null;
  let last: Refusal | null = null;
  for (const callsDepth of callDepths)
    for (const measure of [promise.measure, ...measures]) {
      const by = measuredBy(measure);
      const self = { ...relation, callsDepth, promises: promises.map(by) };
      const said = within(1, () => ({ complaint: complaint(library, self, by(asked)) }));
      if (said === null) return last;
      if (said.complaint === null) return "proved";
      const { reason } = said.complaint;
      // A look that found no end names no case.
      if (reason === "TooDeep") break;
      last = {
        ...refusal,
        complaint: said.complaint,
        code: [self, ...library],
        promise: by(asked),
      };
      if (reason !== "NotSmaller") break;
    }
  return last;
}
/** A function without an `if` has one way through it, which has no conditions. */
export function partsOfRefused(refusal: Refusal): Parts {
  const { code, promise, layout } = refusal;
  const ways = refusal.ways === undefined || refusal.ways.length < 2 ? [[]] : refusal.ways;
  const granted = code[0]?.promises ?? [];
  const proved: Conditions[] = [];
  const certain: Part[] = [];
  const likely: Part[] = [];
  const unknown: Conditions[] = [];
  for (const [at, way] of ways.entries()) {
    const needs = [...promise.needs, ...moveAll(way, toLayout(layout))];
    const asked = { ...promise, needs };
    withinShare(1 / (ways.length - at), () => {
      // The recursive calls may use all that was guessed of the function first. What fails then
      // fails for sure, but only what is proved without the guesses is proved.
      const withGuesses = askAbout(refusal, granted, asked);
      if (withGuesses === null) unknown.push(way);
      else if (withGuesses !== "proved") certain.push({ way, refusal: withGuesses });
      else {
        const without = askAbout(refusal, [promise], asked);
        if (without === "proved") proved.push(way);
        else if (without === null) unknown.push(way);
        else likely.push({ way, refusal: without });
      }
    });
  }
  return { proved, refused: [...certain, ...likely], unknown };
}
