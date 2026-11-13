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
import { heldEnding, stuckBy, verify } from "../verify.ts";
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
      if (!claimed.endings.includes(real)) {
        mismatches.push(
          `${name}[${argument}] (${world.assumptions.join(", ")}): the world says ${claimed.endings.join(" or ")}, the run ${real}`,
        );
      }
    }
  }
  return { report, replayed, runs, mismatches, skipped };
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
    // How the call ends otherwise it does say. An alternative that breaks
    // a check is the call's error; one that is stuck leaves the call
    // stuck, unless another breaks a check.
    const alone = claimAlone(world);
    const [only] = alone.kind === "ending" ? alone.endings : [];
    if (only === "error") return alone;
    if (only === "stuck") return ending("stuck", "error");
    return {
      kind: "none",
      reason:
        "the parameter's matches made a choice: a call's count is the sum over its alternatives",
    };
  }
  return claimAlone(world);
}

const HELD =
  "its check ended with no result or a broken check while a match never finishes: no ending is read";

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
  switch (world.status) {
    case "stuck":
      if (stuckBy(world) === "declaration") {
        return { kind: "none", reason: "it waits on a call taken by its declaration" };
      }
      // A held check is verify's: the run has none, and does as the body
      // does. Results wait on the matches; no result fails the run; a
      // check that broke inside the body is the run's error.
      // A held check is verify's: only results that wait on the matches
      // are read from such a world (heldEnding).
      if (heldEnding(world) === "inconclusive") return { kind: "none", reason: HELD };
      return ending("stuck");
    case "failed":
      if (heldEnding(world) === "inconclusive") return { kind: "none", reason: HELD };
      // In the parameter's matches, or as a check<decides> or <fails> with no result.
      return ending(0);
    case "succeeded":
      return world.check === null
        ? { kind: "none", reason: "it has no check to count" }
        : ending(world.check.results);
    case "error":
      if (world.errorBesideBody) {
        return {
          kind: "none",
          reason: "its matches end with an error that a body failing first forestalls in a run",
        };
      }
      // The function's own count breaks no check at run time; a check
      // inside the body or the parameter's matches does.
      if (world.errorIn === "check" && world.check?.finished === true) {
        return ending(world.check.results);
      }
      // A check broken in the body past a choice of the matches: a call
      // whose body fails later skips the choice, and ends with no result.
      return world.forked && world.errorIn !== "matches" ? ending("error", 0) : ending("error");
    case "pruned":
    case "running":
      return { kind: "unfinished" };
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
