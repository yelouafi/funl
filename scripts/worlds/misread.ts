// Read types wrongly on purpose. A function is proved for what its types are
// said to accept, and proved to give no answer to anything else, so a wrong
// reading may lose a proof but never makes one that is false.
import { atMost, constant, each, integer, length, place } from "./claims.ts";
import type { Claim } from "./core.ts";
import type { Conditions } from "./meaning.ts";
import type { Random } from "./randomTypes.ts";
import type { Misread } from "./translate.ts";

const flip = (claim: Claim): Claim => ({ ...claim, truth: !claim.truth });
/** Every reading that leaves one claim out, or says the opposite. */
export const misreadings = (accepts: Conditions): readonly Conditions[] =>
  accepts.flatMap((claim, at) => [
    accepts.filter((_, other) => other !== at),
    accepts.map((each, other) => (other === at ? flip(claim) : each)),
  ]);

/** Reads about half of the functions wrongly, and counts them. */
export function randomMisread({ chance, one }: Random): {
  readonly misread: Misread;
  readonly count: () => number;
} {
  let changed = 0;
  const misread: Misread = (accepts, arity) => {
    if (chance(0.5) || arity === 0) return accepts;
    changed++;
    const some = place(one(Array.from({ length: arity }, (_, at) => at)));
    const number = constant(one([0n, 1n, 2n]));
    const more = one([
      integer(some),
      atMost(number, some),
      atMost(length(some), number),
      each(some, integer(place(0))),
    ]);
    const added = [...accepts, chance(0.5) ? more : flip(more)];
    return one([added, ...misreadings(accepts)]);
  };
  return { misread, count: () => changed };
}
