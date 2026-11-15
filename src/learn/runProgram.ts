import { Machine } from "../machine.ts";
import { parse } from "../parser.ts";
import { ParseError, ScopeError } from "../source.ts";
import type { SourceRange } from "../source.ts";
import { VERDICT_LIMITS, verdicts } from "../verdicts.ts";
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
   * What verify found; the program ran regardless. A finding also says on
   * which arguments (`when`, `witness`).
   */
  readonly diagnostics: readonly VerdictDiagnostic[];
  /**
   * Functions whose verdict is inconclusive, with the reasons running
   * gave. Not diagnostics: nothing was found.
   */
  readonly inconclusive: readonly {
    readonly name: string;
    readonly reasons: readonly string[];
  }[];
  /** False when a budget left a function inconclusive: no finding then proves nothing. */
  readonly verified: boolean;
  /**
   * For a stuck run, the message of an operation that has no rule for the
   * value it was given (`>=` on a tuple), or of a check with the wrong
   * count, which no binding can unblock; null when the run is only waiting
   * on unknowns.
   */
  readonly stuckOn: string | null;
  /** Why the source was rejected, and where. */
  readonly rejection: { readonly message: string; readonly range: SourceRange | null } | null;
}

export const RUN_BUDGET = 5_000;

/** How an example is verified: as always, or unfolding recursion (VerifyLimits.unfoldRecursion). */
export interface RunOptions {
  readonly unfoldRecursion?: boolean;
}

/** Parse, run with a step budget, and verify. Never throws: a bad source is `rejected`. */
export function runProgram(
  source: string,
  options: RunOptions = {},
  budget = RUN_BUDGET,
): RunOutcome {
  try {
    const program = parse(source);
    const result = new Machine(program).run(budget);
    const found = verdicts(program, {
      source,
      limits: { ...VERDICT_LIMITS, unfoldRecursion: options.unfoldRecursion === true },
    });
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
      inconclusive: found.functions.flatMap((verdict) =>
        verdict.verdict === "inconclusive"
          ? [{ name: verdict.name, reasons: verdict.inconclusive }]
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
      inconclusive: [],
      verified: true,
      stuckOn: null,
      rejection: {
        message: error instanceof Error ? error.message : "The program could not run.",
        range: error instanceof ParseError || error instanceof ScopeError ? error.range : null,
      },
    };
  }
}

/**
 * What a stuck branch waits on when it is not an unknown: a value it can't
 * take, or a check with the wrong count (named in the branch's diagnostic,
 * from wherever it is under the branch).
 */
function unsupportedBlocker(
  branches: readonly {
    readonly status: string;
    readonly diagnostic: string | null;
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
    const broken = branch.diagnostic?.match(/^No runnable work remains: (.*)$/)?.[1];
    if (broken !== undefined) return broken;
  }
  return null;
}
