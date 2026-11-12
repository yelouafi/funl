import { Machine } from "../machine.ts";
import { parse } from "../parser.ts";
import { ParseError } from "../source.ts";
import type { SourceRange } from "../source.ts";
import { verdicts } from "../verdicts.ts";
import type { VerdictDiagnostic } from "../verdicts.ts";

/** What a guide example shows after a run: printable data only, so it can cross a worker. */
export interface RunOutcome {
  /** rejected: the source did not parse or broke a scope rule, so nothing ran. */
  readonly status: "complete" | "stuck" | "error" | "limited" | "rejected";
  readonly answers: readonly string[];
  readonly steps: number;
  /** Top-level branches that did not succeed, with the machine's reason. */
  readonly branches: readonly { readonly status: string; readonly reason: string }[];
  /**
   * What verify found; the program ran regardless. A finding of the machine
   * mode also says on which arguments (`when`, `witness`); one marked
   * `fallback` is the analysis's, where the machine mode had no verdict.
   */
  readonly diagnostics: readonly VerdictDiagnostic[];
  /**
   * Declared functions with no verdict of the machine mode and no finding,
   * with the reasons the mode gave. `analysed`: the analysis looked and
   * found nothing, which is not a proof (it does not look for a stuck run);
   * otherwise neither verifier looked. Not diagnostics: nothing was found.
   */
  readonly unchecked: readonly {
    readonly name: string;
    readonly reasons: readonly string[];
    readonly analysed: boolean;
  }[];
  /** False when verify stopped on a budget: no finding then means "not checked". */
  readonly verified: boolean;
  /**
   * For a stuck run, the message of an operation that has no rule for the
   * value it was given (`>=` on a tuple), which no binding can unblock; null
   * when the run is only waiting on unknowns.
   */
  readonly stuckOn: string | null;
  /** Why the source was rejected, and where. */
  readonly rejection: { readonly message: string; readonly range: SourceRange | null } | null;
}

export const RUN_BUDGET = 5_000;

/** Parse, run with a step budget, and verify. Never throws: a bad source is `rejected`. */
export function runProgram(source: string, budget = RUN_BUDGET): RunOutcome {
  try {
    const program = parse(source);
    const result = new Machine(program).run(budget);
    const found = verdicts(program, { source });
    return {
      status: result.status,
      answers: result.answers.map((answer) => answer.text),
      steps: result.snapshot.steps,
      branches: result.snapshot.branches.flatMap((branch) =>
        branch.status === "succeeded" || branch.diagnostic === null
          ? []
          : [{ status: branch.status, reason: branch.diagnostic }],
      ),
      diagnostics: found.diagnostics,
      unchecked: found.functions.flatMap((verdict) =>
        verdict.verdict === "unknown" || verdict.verdict === "unrefuted"
          ? [
              {
                name: verdict.name,
                reasons: verdict.unknown,
                analysed: verdict.verdict === "unrefuted",
              },
            ]
          : [],
      ),
      verified: found.complete,
      stuckOn: result.status === "stuck" ? unsupportedBlocker(result.snapshot.branches) : null,
      rejection: null,
    };
  } catch (error) {
    return {
      status: "rejected",
      answers: [],
      steps: 0,
      branches: [],
      diagnostics: [],
      unchecked: [],
      verified: true,
      stuckOn: null,
      rejection: {
        message: error instanceof Error ? error.message : "The program could not run.",
        range: error instanceof ParseError ? error.range : null,
      },
    };
  }
}

/** The first operation of a stuck branch that waits on no unknown but on a value it can't take. */
function unsupportedBlocker(
  branches: readonly {
    readonly status: string;
    readonly work: readonly {
      readonly waiting: { readonly reason: string; readonly message: string } | null;
    }[];
  }[],
): string | null {
  for (const branch of branches) {
    if (branch.status !== "stuck") continue;
    for (const task of branch.work) {
      if (task.waiting?.reason === "unsupported") return task.waiting.message;
    }
  }
  return null;
}
