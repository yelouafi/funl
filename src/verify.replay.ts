/*
 * Replay, the oracle for verify's machine mode (docs/verify-machine.md): a
 * world claims how every argument its path condition allows runs, so one
 * such argument, run on the ordinary machine, must end the same way. A
 * mismatch means a symbolic step disagrees with the concrete one it stands
 * for. Used by the tests; it is not part of verify.
 */
import type { Expression } from "./ast.ts";
import { Machine } from "./machine.ts";
import type { WorldOutcome } from "./machine.ts";
import { parse } from "./parser.ts";
import { verify } from "./verify.ts";
import type { FunctionReport, VerifyOptions } from "./verify.ts";

/** How a call ends: its number of results, or the way it does not finish. */
type Ending = number | "stuck" | "error" | "limited";

export interface Replay {
  readonly report: FunctionReport;
  /** Worlds with a witness that were run again. */
  readonly replayed: number;
  /** Worlds whose witness ran differently, described. */
  readonly mismatches: readonly string[];
}

/**
 * Verify `definitions`, then run the function they define as `name` on a
 * witness of each of its finished worlds.
 */
export function replay(definitions: string, name: string, options: VerifyOptions = {}): Replay {
  const program = parse(`${definitions}; 0`);
  const lambda = definitionOf(program, name);
  const report = lambda === null ? undefined : verify(program, options).of(lambda);
  if (report === undefined) throw new Error(`${name} is not a function with a declared effect.`);
  let replayed = 0;
  const mismatches: string[] = [];
  for (const world of report.worlds) {
    const claimed = claim(world);
    if (claimed === null || world.witness === null) continue;
    replayed++;
    const real = run(`${definitions}; all{${name}[${world.witness}]}`);
    if (real !== claimed) {
      mismatches.push(
        `${name}[${world.witness}] (${world.assumptions.join(", ")}): the world says ${claimed}, the run ${real}`,
      );
    }
  }
  return { report, replayed, mismatches };
}

/** What a finished world says of its arguments; null for one dropped or still running. */
function claim(world: WorldOutcome): Ending | null {
  switch (world.status) {
    case "pruned":
    case "running":
      return null;
    case "stuck":
      return "stuck";
    case "failed":
      // In the parameter's matches, or as a check<decides> or <fails> with no result.
      return 0;
    case "succeeded":
      return world.check?.results ?? null;
    case "error":
      // The function's own count breaks no check at run time; a check inside does.
      return world.check?.finished === true ? world.check.results : "error";
  }
}

function run(source: string): Ending {
  const result = new Machine(parse(source)).run(50_000);
  if (result.status === "stuck" || result.status === "error" || result.status === "limited") {
    return result.status;
  }
  const results = result.answers[0]?.value;
  return results?.kind === "tuple" ? results.items.length : 0;
}

/** The function term a program's top-level `name := …` defines. */
function definitionOf(
  program: Expression,
  name: string,
): Extract<Expression, { kind: "lambda" }> | null {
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
