/*
 * Replay, the first oracle for verify's machine mode (docs/verify.md):
 * a world claims how every argument its path condition allows runs, so such
 * arguments, run on the ordinary machine, must end the same way. A mismatch
 * means a symbolic step disagrees with the concrete one it stands for. Used
 * by the tests; it is not part of verify.
 *
 * Several witnesses are drawn from each world (src/world.witnesses.ts): near zero, at
 * the ends of its bounds and inside them, and, where the assumptions leave a
 * value open, of each kind. A finished world that is not replayed is listed
 * with the reason, so a test can say which worlds it leaves to the second
 * oracle (src/testing/grid.oracle.ts). A witness run cut short (by steps,
 * the size of a step's text, or nesting) is neither agreement nor a
 * mismatch: it is listed apart (`cut`), with what its world says.
 */
import type { Expression } from "../ast.ts";
import type { WorldOutcome } from "../verify.worlds.ts";
import { parse } from "../parser.ts";
import type { Lambda } from "../runtime.ts";
import { heldEnding, stuckBy, verify } from "../verify.ts";
import type { FunctionReport, VerifyOptions } from "../verify.ts";
import { witnesses } from "../world.witnesses.ts";
import { RERUN_STEPS, RERUN_TEXT_LIMIT, cutShort, runBounded } from "./runs.ts";

/** How a call ends: its number of results, or the way it does not finish. */
export type Ending = number | "stuck" | "limited";

export interface Replay {
  readonly report: FunctionReport;
  /** Finished worlds compared with at least one witness run that was not cut. */
  readonly replayed: number;
  /** Witness runs compared with their world, over those worlds: cut runs are not counted. */
  readonly runs: number;
  /** Witnesses that ran differently from their world, described. */
  readonly mismatches: readonly string[];
  /** Finished worlds that were not run again, each with the reason. */
  readonly skipped: readonly { readonly world: string; readonly reason: string }[];
  /**
   * Witness runs cut short (by the step budget, the size of a step's text,
   * or the machine's nesting limit): neither agreement nor a mismatch, each
   * with what its world says.
   */
  readonly cut: readonly { readonly argument: string; readonly endings: readonly Ending[] }[];
}

/**
 * Verify `definitions`, then run the function they define as `name` on
 * witnesses of each of its finished worlds.
 */
export function replay(definitions: string, name: string, options: VerifyOptions = {}): Replay {
  const program = parse(`${definitions}; 0`);
  const lambda = definitionOf(program, name);
  const report = lambda === null ? undefined : verify(program, options).of(lambda);
  if (report === undefined) throw new Error(`${name} is not a function with a declared effect.`);
  let replayed = 0;
  let runs = 0;
  const mismatches: string[] = [];
  const skipped: { world: string; reason: string }[] = [];
  const cut: { argument: string; endings: readonly Ending[] }[] = [];
  for (const world of report.worlds) {
    const claimed = claim(world);
    if (claimed.kind === "unfinished") continue;
    const skip = (reason: string): void => {
      skipped.push({ world: `${world.id} (${world.assumptions.join(", ")})`, reason });
    };
    if (claimed.kind === "none") {
      skip(claimed.reason);
      continue;
    }
    if (world.world === null) continue;
    const found = witnesses(world.world);
    if (found.kind === "none") {
      skip(found.reason);
      continue;
    }
    let compared = false;
    for (const argument of found.arguments) {
      const real = run(`${definitions}; all{${name}[${argument}]}`);
      // A cut run is no comparison: it neither agrees nor disagrees.
      if (real.includes("limited") && !claimed.endings.includes("limited")) {
        cut.push({ argument, endings: claimed.endings });
        continue;
      }
      runs++;
      compared = true;
      // A program that chooses before it defines the function makes one
      // closure per branch, each called on its own: the world is one
      // closure's, and agrees with the run where some branch's call does.
      if (!real.some((ending) => claimed.endings.includes(ending))) {
        mismatches.push(
          `${name}[${argument}] (${world.assumptions.join(", ")}): the world says ${claimed.endings.join(" or ")}, the run ${real.join(" and ")}`,
        );
      }
    }
    if (compared) replayed++;
  }
  return { report, replayed, runs, mismatches, skipped, cut };
}

type Claim =
  | { readonly kind: "unfinished" }
  | { readonly kind: "none"; readonly reason: string }
  /** The run ends in one of these ways. */
  | { readonly kind: "ending"; readonly endings: readonly Ending[] };

const ending = (...endings: Ending[]): Claim => ({ kind: "ending", endings });

/** What a finished world says of its arguments, if it says something a run can be held to. */
function claim(world: WorldOutcome): Claim {
  if (world.status === "pruned" || world.status === "running") return { kind: "unfinished" };
  if (world.forked) {
    // The effect is checked per alternative of the parameter's matches
    // (the authors' `u ⇝ at` stays outside the check), but a call runs them
    // all: its count is the sum over them, which one world does not say.
    // That it is stuck it does say: the call runs them head-first, as
    // iter ALL does, so it is stuck from the first alternative that is.
    const alone = claimAlone(world);
    const endings = alone.kind === "ending" ? alone.endings : [];
    if (endings.includes("stuck")) return ending("stuck");
    return {
      kind: "none",
      reason:
        "the parameter's matches made a choice: a call's count is the sum over its alternatives",
    };
  }
  return claimAlone(world);
}

const UNRESOLVED = "it ends with an approximation of verify's own unresolved";

const HELD = "its check ended with no result while a match never finishes: no ending is read";

/** The claim of a world whose argument has no other world. */
function claimAlone(world: WorldOutcome): Claim {
  if (world.bindsAcrossCheck) {
    return {
      kind: "none",
      reason: "its body waits to bind an unknown the matches made, which a run binds",
    };
  }
  if (world.relies.length > 0) {
    return { kind: "none", reason: "its path takes a call by its declaration" };
  }
  if (world.callsType) {
    return { kind: "none", reason: "its path takes a call to an unknown type as <decides>" };
  }
  if (world.readsOpenCapture) {
    return { kind: "none", reason: "it read a capture the program had not bound" };
  }
  switch (world.status) {
    case "stuck":
      if (stuckBy(world) === "declaration") {
        return { kind: "none", reason: "it waits on a call taken by its declaration" };
      }
      if (stuckBy(world) === "for") {
        return { kind: "none", reason: "it waits on a for checked per item kind" };
      }
      if (world.unresolved) return { kind: "none", reason: UNRESOLVED };
      // A held check is verify's: only results that wait on the matches
      // are read from such a world (heldEnding).
      if (heldEnding(world) === "inconclusive") return { kind: "none", reason: HELD };
      return ending("stuck");
    case "failed":
      if (world.unresolved) return { kind: "none", reason: UNRESOLVED };
      if (heldEnding(world) === "inconclusive") return { kind: "none", reason: HELD };
      // In the parameter's matches, or as a check<decides> or <fails> with no result.
      return ending(0);
    case "succeeded":
      if (world.unresolved) return { kind: "none", reason: UNRESOLVED };
      return world.check === null
        ? { kind: "none", reason: "it has no check to count" }
        : ending(world.check.results);
    case "error":
      if (world.unresolved) return { kind: "none", reason: UNRESOLVED };
      // Only the function's own check ends a world with an error: its count,
      // which breaks no check at run time.
      return world.check === null
        ? { kind: "none", reason: "it has no check to count" }
        : ending(world.check.results);
    case "pruned":
    case "running":
      return { kind: "unfinished" };
  }
}

/** How each branch of the program ends the call: stuck, cut, or its number of results. */
function run(source: string): readonly Ending[] {
  // Bounded as an example's run is, then, where that cuts it, with larger
  // bounds: a run the host cannot hold, or the machine's nesting limit
  // (its one error), counts as cut.
  const program = parse(source);
  const first = runBounded(program, 50_000);
  const result = cutShort(first) ? runBounded(program, RERUN_STEPS, RERUN_TEXT_LIMIT) : first;
  if (result === null || cutShort(result)) return ["limited"];
  // A stuck run publishes only the branches before the first unresolved one.
  const counts = result.answers.map((answer) =>
    answer.value.kind === "tuple" ? answer.value.items.length : 0,
  );
  if (result.status === "stuck") return [...counts, "stuck"];
  return counts.length === 0 ? [0] : counts;
}

/** The function term a program's top-level `name := …` defines. */
export function definitionOf(program: Expression, name: string): Lambda | null {
  let node = program;
  for (;;) {
    if (node.kind === "exists") node = node.body;
    else if (node.kind === "sequence") {
      const { first } = node;
      if (
        first.kind === "equal" &&
        first.left.kind === "variable" &&
        first.left.name === name &&
        first.right.kind === "lambda"
      ) {
        return first.right;
      }
      node = node.second;
    } else return null;
  }
}
