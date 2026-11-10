import { infer } from "../infer.ts";
import { Machine } from "../machine.ts";
import { parse } from "../parser.ts";
import { ParseError } from "../source.ts";
import type { SourceRange } from "../source.ts";

/** What a guide example shows after a run: printable data only, so it can cross a worker. */
export interface RunOutcome {
  /** rejected: the source did not parse or broke a scope rule, so nothing ran. */
  readonly status: "complete" | "stuck" | "error" | "limited" | "rejected";
  readonly answers: readonly string[];
  readonly steps: number;
  /** Top-level branches that did not succeed, with the machine's reason. */
  readonly branches: readonly { readonly status: string; readonly reason: string }[];
  /** What verify found; the program ran regardless. */
  readonly diagnostics: readonly {
    readonly message: string;
    readonly range: SourceRange | null;
    readonly culprits: readonly SourceRange[];
  }[];
  /** False when verify stopped on its budget: no finding then means "not checked". */
  readonly verified: boolean;
  /** Why the source was rejected, and where. */
  readonly rejection: { readonly message: string; readonly range: SourceRange | null } | null;
}

export const RUN_BUDGET = 5_000;

/** Parse, run with a step budget, and verify. Never throws: a bad source is `rejected`. */
export function runProgram(source: string, budget = RUN_BUDGET): RunOutcome {
  try {
    const program = parse(source);
    const result = new Machine(program).run(budget);
    const inference = infer(program);
    return {
      status: result.status,
      answers: result.answers.map((answer) => answer.text),
      steps: result.snapshot.steps,
      branches: result.snapshot.branches.flatMap((branch) =>
        branch.status === "succeeded" || branch.diagnostic === null
          ? []
          : [{ status: branch.status, reason: branch.diagnostic }],
      ),
      diagnostics: inference.diagnostics.map((diagnostic) => ({
        message: diagnostic.message,
        range: diagnostic.node.source ?? null,
        // One node may be blamed twice, as a var read on both sides of a set.
        culprits: [
          ...new Map(
            diagnostic.culprits.flatMap((node) =>
              node.source === undefined
                ? []
                : [[`${node.source.start}:${node.source.end}`, node.source] as const],
            ),
          ).values(),
        ],
      })),
      verified: inference.complete,
      rejection: null,
    };
  } catch (error) {
    return {
      status: "rejected",
      answers: [],
      steps: 0,
      branches: [],
      diagnostics: [],
      verified: true,
      rejection: {
        message: error instanceof Error ? error.message : "The program could not run.",
        range: error instanceof ParseError ? error.range : null,
      },
    };
  }
}
