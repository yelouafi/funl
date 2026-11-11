/*
 * Replay, the first oracle for verify's machine mode (docs/verify-machine.md):
 * a world claims how every argument its path condition allows runs, so such
 * arguments, run on the ordinary machine, must end the same way. A mismatch
 * means a symbolic step disagrees with the concrete one it stands for. Used
 * by the tests; it is not part of verify.
 *
 * Several witnesses are drawn from each world (src/world.ts): near zero, at
 * the ends of its bounds and inside them, and, where the assumptions leave a
 * value open, of each kind. A finished world that is not replayed is listed
 * with the reason, so a test can say which worlds it leaves to the second
 * oracle (src/testing/grid.oracle.ts).
 */
import type { Expression } from "../ast.ts";
import type { WorldOutcome } from "../verify.worlds.ts";
import { parse } from "../parser.ts";
import type { Lambda } from "../runtime.ts";
import { boundedRun } from "../verify.examples.ts";
import { stuckBy, verify } from "../verify.ts";
import type { FunctionReport, VerifyOptions } from "../verify.ts";
import { witnesses } from "../world.ts";

/** How a call ends: its number of results, or the way it does not finish. */
type Ending = number | "stuck" | "error" | "limited";

export interface Replay {
  readonly report: FunctionReport;
  /** Finished worlds that were run again on at least one witness. */
  readonly replayed: number;
  /** Witness runs, over those worlds. */
  readonly runs: number;
  /** Witnesses that ran differently from their world, described. */
  readonly mismatches: readonly string[];
  /** Finished worlds that were not run again, each with the reason. */
  readonly skipped: readonly { readonly world: string; readonly reason: string }[];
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
    replayed++;
    for (const argument of found.arguments) {
      runs++;
      const real = run(`${definitions}; all{${name}[${argument}]}`);
      if (real !== claimed.ending) {
        mismatches.push(
          `${name}[${argument}] (${world.assumptions.join(", ")}): the world says ${claimed.ending}, the run ${real}`,
        );
      }
    }
  }
  return { report, replayed, runs, mismatches, skipped };
}

type Claim =
  | { readonly kind: "unfinished" }
  | { readonly kind: "none"; readonly reason: string }
  | { readonly kind: "ending"; readonly ending: Ending };

/** What a finished world says of its arguments, if it says something a run can be held to. */
function claim(world: WorldOutcome): Claim {
  if (world.status === "pruned" || world.status === "running") return { kind: "unfinished" };
  if (world.forked) {
    // The effect is checked per alternative of the parameter's matches
    // (the authors' `u ⇝ at` stays outside the check), but a call runs them all.
    return {
      kind: "none",
      reason:
        "the parameter's matches made a choice: a call's count is the sum over its alternatives",
    };
  }
  if (world.relies.length > 0) {
    return { kind: "none", reason: "its path takes a call by its declaration" };
  }
  switch (world.status) {
    case "stuck":
      return stuckBy(world) === "declaration"
        ? { kind: "none", reason: "it waits on a call taken by its declaration" }
        : { kind: "ending", ending: "stuck" };
    case "failed":
      // In the parameter's matches, or as a check<decides> or <fails> with no result.
      return { kind: "ending", ending: 0 };
    case "succeeded":
      return world.check === null
        ? { kind: "none", reason: "it has no check to count" }
        : { kind: "ending", ending: world.check.results };
    case "error":
      // The function's own count breaks no check at run time; a check inside does.
      return {
        kind: "ending",
        ending: world.check?.finished === true ? world.check.results : "error",
      };
  }
}

function run(source: string): Ending {
  // Bounded as an example's run is: a run the host cannot hold counts as cut.
  const result = boundedRun(parse(source), 50_000);
  if (result === null) return "limited";
  if (result.status === "stuck" || result.status === "error" || result.status === "limited") {
    return result.status;
  }
  const results = result.answers[0]?.value;
  return results?.kind === "tuple" ? results.items.length : 0;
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
