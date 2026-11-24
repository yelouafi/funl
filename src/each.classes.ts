/*
 * How the rounds of a for checked per item kind end (docs/verify.md, "How
 * the rounds add up"): each round's class over its cases (S, K, M, F, W,
 * and whether it holds), the cases calls taken by declaration split a round
 * in, and when such a for holds later choices back. src/each.ts combines
 * them into the for's ending.
 */
import { mayChoose, mayUseReferences } from "./evaluator.ts";
import type { Branch, Round, SearchState, Task } from "./machine.state.ts";
import type { SearchRequest, SkolemId } from "./runtime.ts";
import { pendingIn, waitingWork } from "./verify.worlds.ts";
import type { Waiting } from "./verify.worlds.ts";

export type EachRequest = Extract<SearchRequest, { readonly kind: "each" }>;

/** The round a branch of an each search runs: its kind, item and cell. */
export function roundOf(state: SearchState, branch: Branch): Round {
  const round = state.each?.rounds[branch.choices[0]?.alternative ?? -1];
  if (round === undefined) throw new Error("Each branch of an each search runs one round.");
  return round;
}

/**
 * Whether a task runs a for checked per item kind whose body may choose,
 * and its rounds may still fork where a run's rounds fork this branch, so
 * later choices wait for it, as for any work that may still choose: until
 * the for ends, and after it is stuck for good (K), while a stuck round's
 * leftover work may still choose (in a run that work is the branch's own:
 * `c + 'a'` stuck lets a later choice fire, a `one{…}` waiting does not).
 */
export function eachMayChoose(branch: Branch, task: Task): boolean {
  const entry = branch.searches.get(task.id);
  if (entry?.request.kind !== "each" || !entry.request.chooses || entry.decidedAt !== null) {
    return false;
  }
  const ended = task.waiting?.blocker.reason;
  if (ended !== "unsupported" && ended !== "broken") return true;
  // Stuck for good: its K cases agree here, or the for waits instead (eachInto).
  return stuckCases(cellEndings(entry.state)).some((found) => found.holds);
}

/**
 * How a for checked per item kind that ended stuck for good answers the
 * effect gate (stepBranch in src/machine.ts): whether later reference
 * operations, and searches that may use references, wait for it. Null for
 * any other work, which answers by its operation (mayUseReferences).
 *
 * In a run, the for's own task waits by effect order while its generator
 * is open (its condition may run code), and so does a stuck round's
 * leftover work that may still use references; leftover arithmetic stuck
 * on `() + 1` holds nothing, and once every item is delivered the
 * generator is exhausted. Verify's rounds do not say which item a run
 * reaches, nor, in a filtering for, whether an item's filter or its body
 * is what is stuck (the filter holds the generator open, the body lets it
 * go on). So:
 *
 * - "no": no stuck round's leftover work may use references, and no stuck
 *   round's filter is still open (gap 7 of docs/verify.md: a run's
 *   generator is exhausted, and nothing it left holds). A filtering for's
 *   round runs the filter and the body as a for of its own (eachOver in
 *   src/each.ts): its filter is done once that for is decided, and a round
 *   speaks for every item of its cell, so a run's filter passes or drops
 *   each of them and the generator goes on to the next;
 * - "yes": every stuck round's leftover work may use references, so every
 *   run that is stuck there holds, as the for's ending says every run is
 *   (EachState.ended);
 * - "doubtful" otherwise: the runs it stands for disagree. The gate lets
 *   work through, and the for counts as unresolved (liveApproximation in
 *   src/verify.doubt.ts), so a world that goes on past it says nothing.
 *
 * Every stuck round counts, also one of a cell no item lies in: that only
 * gives "doubtful" more often.
 */
export function eachMayUseReferences(branch: Branch, task: Task): EffectAnswer | null {
  const entry = branch.searches.get(task.id);
  if (entry?.request.kind !== "each" || entry.decidedAt !== null) return null;
  const ended = task.waiting?.blocker.reason;
  if (ended !== "unsupported" && ended !== "broken") return null;
  const stuck = stuckCases(cellEndings(entry.state));
  const answers = stuck.map((found) => leftoverEffect(found.branch));
  if (answers.length > 0 && answers.every((answer) => answer === "yes")) return "yes";
  const filtersDone =
    !entry.request.filtered || stuck.every((found) => !undecidedFor(found.branch));
  if (filtersDone && answers.every((answer) => answer === "no")) return "no";
  return "doubtful";
}

/**
 * Whether a round's alternative still runs a for whose condition is not
 * done: its filter (or a for in its body, which only makes "no" rarer).
 */
function undecidedFor(round: Branch): boolean {
  return round.work.some((task) => {
    const entry = round.searches.get(task.id);
    return entry?.request.kind === "for" && entry.decidedAt === null;
  });
}

/** An effect gate's answer for work verify summarises: see eachMayUseReferences. */
export type EffectAnswer = "no" | "yes" | "doubtful";

/** How a stuck alternative's leftover work answers the effect gate, as a run's would. */
function leftoverEffect(round: Branch): EffectAnswer {
  const answers = round.work.map(
    (task) =>
      eachMayUseReferences(round, task) ??
      (mayUseReferences(round.store, task.operation) ? "yes" : "no"),
  );
  if (answers.includes("yes")) return "yes";
  return answers.includes("doubtful") ? "doubtful" : "no";
}

/** Whether an alternative's work that waits may still choose, as a run's leftover work would. */
function leftoverMayChoose(round: Branch): boolean {
  return round.work.some(
    (task) =>
      task.waiting !== null &&
      (mayChoose(task.operation, round.store) || eachMayChoose(round, task)),
  );
}

/**
 * How the round of one kind ended: what the body does on every item of that
 * kind. A round's body may choose, so the round may hold several
 * alternatives (its branches); the failed ones are gone, as in a run.
 *
 * - F: no alternative left: the body fails on such an item.
 * - S: exactly one, with its result: one result per such item.
 * - K: exactly one, stuck for good (a check broken, `c + 1` on a
 *   character), whatever else it waits on: stuck on such an item, as a
 *   run is (what comes may only fail it, and the round runs again then).
 * - M: several left, whatever they are (two results, or a result beside a
 *   stuck alternative, where a one{…} around the for would take the
 *   result): not modelled.
 * - W: an alternative waits only on what the program may still bind.
 *
 * K, M and W also say whether the round holds: whether an alternative left
 * stuck has work that may still choose (a `one{…}` waiting, not `c + 'a'`
 * stuck). In a run that work is the for's branch's own, before the rounds
 * of later items, whose choices then wait behind it, as do the choices
 * after the for. A K round also says whether it goes on: whether its
 * alternative has one of verify's own approximations unresolved (pendingIn
 * in src/verify.worlds.ts), which a run may fail or get past.
 */
export type RoundClass =
  | { readonly kind: "S"; readonly branch: Branch }
  | {
      readonly kind: "K";
      readonly branch: Branch;
      readonly reason: "unsupported" | "broken";
      readonly message: string;
      readonly holds: boolean;
      readonly goesOn: boolean;
    }
  | { readonly kind: "M" | "W"; readonly holds: boolean }
  | { readonly kind: "F" };

/**
 * How a for over items of several kinds ends, from its rounds' classes: as
 * its most severe item, along S < K < M < F (a failure fails the for's
 * branch whatever else is stuck or gives several results; one stuck for
 * good leaves it stuck whatever the others give), with W making the for
 * wait. Except where a holding round meets a failing one: the failure may
 * never come, behind the holding work, so the for's ending is unknown
 * (verify's own wait, for-waits). And once the for ends stuck for good (K),
 * later choices wait for it only if its K kinds hold; where they disagree
 * the ending is unknown too.
 *
 * | the other items' rounds | no item's round fails | some item's round fails  |
 * | ----------------------- | --------------------- | ------------------------ |
 * | one waits (W)           | the for waits         | fails; unknown if one holds |
 * | none waits              | the max of S, K and M | fails; unknown if one holds |
 *
 * Where it ends K, it is stuck; later choices wait for it if its K kinds
 * hold, and its ending is unknown if they disagree.
 *
 * (An M round holds too where a stuck alternative of it does: the failure
 * may never come behind it.)
 */
export const severity = { S: 0, K: 1, M: 2, F: 3 } as const;
export type Ending = keyof typeof severity;

function classOf(alternatives: readonly Branch[]): RoundClass {
  const live = alternatives.filter((branch) => branch.status !== "failed");
  const [only] = live;
  if (only === undefined) return { kind: "F" };
  const holds = live.some((branch) => branch.status === "stuck" && leftoverMayChoose(branch));
  /**
   * What a stuck alternative waits on for good, or null where all it waits
   * on may still come. One step stuck for good is enough: the alternative
   * gives no result whatever comes, and what comes can only fail it (the
   * round is retried then, as the program binds what it waits on).
   */
  const forGood = (branch: Branch): Waiting | null =>
    waitingWork(branch).find((work) => work.reason === "unsupported" || work.reason === "broken") ??
    null;
  if (live.some((branch) => branch.status === "stuck" && forGood(branch) === null)) {
    return { kind: "W", holds };
  }
  if (live.length > 1) return { kind: "M", holds };
  if (only.status === "succeeded") return { kind: "S", branch: only };
  const stuck = forGood(only);
  if (stuck === null) return { kind: "W", holds };
  return {
    kind: "K",
    branch: only,
    reason: stuck.reason === "broken" ? "broken" : "unsupported",
    message: stuck.message,
    holds,
    // An alternative that failed beside such work counts: in a run it may
    // not have failed, and the round not be stuck.
    goesOn:
      pendingIn(only) ||
      alternatives.some((branch) => branch.status === "failed" && branch.tainted),
  };
}

/**
 * How one kind's round ends, over its cases. A call taken by its <decides>
 * declaration in a round splits it in two cases (src/machine.ts): one goes
 * on with the call's result, the other fails there. Each case is classed
 * (classOf); the kind ends as its most severe case but F, and straddles
 * where some case is F: whether its round fails on an item then depends on
 * how the calls go on it (the "noFailingCase" question, eachInto). It waits
 * where a case waits, and holds where a case holds.
 */
export type KindEnding =
  | { readonly kind: "W"; readonly holds: boolean }
  | { readonly kind: "F" }
  | {
      readonly kind: "S" | "K" | "M";
      /** Its cases but the failing ones. */
      readonly cases: readonly RoundClass[];
      readonly straddles: boolean;
      readonly holds: boolean;
    };

/**
 * The most calls taken by <decides> declaration one round of a for splits
 * its cases on (splitRound in src/machine.ts, which abandons the world
 * past it): casesOf enumerates 2 ** calls cases. A call is counted by its
 * result, so one written once but reached in two alternatives of a round
 * (`(d[c]; 1) | (d[c]; 2)`, after the fork) counts twice; so do the calls an
 * enclosing round split on, which a nested for's rounds inherit.
 */
export const ROUND_CALLS = 6;

/**
 * The cases of one round: for each way its calls may go (each call
 * returning or failing), the alternatives that go that way. A branch is in
 * every case its own answers (Store.round) do not contradict: one that has
 * not made a call yet is in the cases of both answers to it.
 */
function casesOf(round: readonly Branch[]): Branch[][] {
  const answers = (branch: Branch): ReadonlyMap<SkolemId, boolean> =>
    branch.store.round ?? new Map<SkolemId, boolean>();
  // A call answered alike in every branch (one an enclosing round split
  // on) is no case of this round.
  const calls = [...new Set(round.flatMap((branch) => [...answers(branch).keys()]))].filter(
    (call) => new Set(round.map((branch) => answers(branch).get(call))).size > 1,
  );
  if (calls.length > ROUND_CALLS) throw new Error("A round splits on at most ROUND_CALLS calls.");
  const cases: Branch[][] = [];
  for (let assignment = 0; assignment < 2 ** calls.length; assignment++) {
    const answer = (index: number): boolean => (assignment & (1 << index)) === 0;
    cases.push(
      round.filter((branch) =>
        calls.every((call, index) => {
          const taken = branch.store.round?.get(call);
          return taken === undefined || taken === answer(index);
        }),
      ),
    );
  }
  return cases;
}

/** Each live round (a kind, and a cell of it), over its cases (KindEnding), by its number. */
export function cellEndings(state: SearchState): Map<number, KindEnding> {
  const endings = new Map<number, KindEnding>();
  for (const [index, round] of (state.each?.rounds ?? []).entries()) {
    if (!round.live) continue;
    const alternatives = state.branches.filter(
      (branch) => branch.choices[0]?.alternative === index,
    );
    const cases = casesOf(alternatives).map(classOf);
    const holds = cases.some((found) => found.kind !== "S" && found.kind !== "F" && found.holds);
    if (cases.some((found) => found.kind === "W")) {
      endings.set(index, { kind: "W", holds });
      continue;
    }
    const rest = cases.filter((found) => found.kind !== "F");
    const most = rest.reduce<"S" | "K" | "M" | null>((worst, found) => {
      if (found.kind === "W") return worst;
      return worst === null || severity[found.kind] > severity[worst] ? found.kind : worst;
    }, null);
    endings.set(
      index,
      most === null
        ? { kind: "F" }
        : { kind: most, cases: rest, straddles: rest.length < cases.length, holds },
    );
  }
  return endings;
}

/**
 * Whether a kind that ends stuck for good (K) is stuck only as a "may": it
 * has a case that gives a result (S beside K: a call taken by declaration
 * returns there, and an item may land in that case), or a K case that
 * waits on verify's own approximation of some work (goesOn). A run on such
 * an item may get past it: a for stuck so is stuck only as a "may"
 * (EachState.ended, eachInto).
 */
export function goesOn(ending: KindEnding): boolean {
  return (
    ending.kind === "K" &&
    ending.cases.some((found) => found.kind === "S" || (found.kind === "K" && found.goesOn))
  );
}

/** The K cases of the cells that end K. */
export function stuckCases(
  endings: ReadonlyMap<number, KindEnding>,
): Extract<RoundClass, { kind: "K" }>[] {
  return [...endings.values()].flatMap((ending) =>
    ending.kind === "K" ? ending.cases.flatMap((found) => (found.kind === "K" ? [found] : [])) : [],
  );
}
