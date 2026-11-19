/*
 * How the differential oracle (src/testing/differential.oracle.ts) reads a
 * call of f: run on the Machine as the program would run it, at the end of
 * the program (`plainCallOf` in src/verify.examples.ts), and read per branch
 * of the program (a top-level choice, `c := 0 | 1`, makes two closures of f,
 * each called on its own): whether it is stuck, and on what; how many
 * results it published; and the body's count in each alternative of the
 * parameter's matches. Used by the tests; it is not part of verify.
 */
import { bodySpine, exists, freeVariables } from "../ast.ts";
import type { Expression } from "../ast.ts";
import type { BranchSnapshot, RunResult } from "../machine.ts";
import type { Lambda } from "../runtime.ts";
import type { SourceRange } from "../source.ts";
import { plainCallOf } from "../verify.examples.ts";
import { cutShort, runBounded } from "./runs.ts";

/** A program as the Machine runs it, with f's definition in it. */
export interface Runnable {
  readonly program: Expression;
  readonly lambda: Lambda;
}

/**
 * One piece of work a stuck call waits on: where it is written, the fors
 * and searches it waits inside, and its blocker.
 */
export interface WaitRecord {
  readonly source: SourceRange | null;
  readonly inside: readonly (SourceRange | null)[];
  readonly reason: string;
  readonly message: string;
}

/** The call in one branch of the program. */
export interface BranchCall {
  /** What it waits on, where some alternative of it is stuck; null where none is. */
  readonly stuck: readonly WaitRecord[] | null;
  /** The results it published, from the alternatives that ended. */
  readonly total: number;
  /**
   * The body's count in each alternative of the matches that entered it;
   * null where the counting run could not say (it is stuck, or cut, where
   * the call is not, as when the body binds what a match waits on).
   */
  readonly counts: readonly number[] | null;
}

/** How a call of f ends. */
export type Observed =
  /** Cut short, even with the larger budget. */
  | { readonly kind: "cut" }
  /** No branch of the program got to the call. */
  | { readonly kind: "none" }
  | { readonly kind: "ran"; readonly branches: readonly BranchCall[] };

/** Observe a call of f within these bounds. */
export function observe(
  runner: Runnable,
  argument: string,
  steps: number,
  textLimit: number,
): Observed {
  const plain = plainCallOf(runner.program, runner.lambda, argument);
  if (plain === null) throw new Error("f is not defined at top level");
  const result = runBounded(plain, steps, textLimit);
  if (result === null || cutShort(result)) return { kind: "cut" };
  // The counting run, made only where some branch's call ended.
  let counted: RunResult | null | undefined;
  const countsOf = (branchId: string): readonly number[] | null => {
    if (counted === undefined) {
      counted = runBounded(countingCall(runner, argument), steps, textLimit);
    }
    if (counted === null) return null;
    const answer = counted.answers.find((found) => found.branchId === branchId)?.value;
    if (answer?.kind !== "tuple") return null;
    return answer.items.flatMap((item) => (item.kind === "tuple" ? [item.items.length] : []));
  };
  const branches: BranchCall[] = [];
  for (const branch of result.snapshot.branches) {
    const calls = callBranchesOf(branch);
    if (calls.length === 0) continue;
    // The only error is the machine's nesting limit: a run cut short.
    if (calls.some((call) => call.status === "error")) return { kind: "cut" };
    const total = calls.filter((call) => call.status === "succeeded").length;
    if (calls.some((call) => call.status === "stuck")) {
      branches.push({ stuck: waitRecords(calls), total, counts: null });
    } else if (calls.every((call) => call.status === "succeeded" || call.status === "failed")) {
      branches.push({ stuck: null, total, counts: countsOf(branch.id) });
    } else {
      return { kind: "cut" };
    }
  }
  return branches.length === 0 ? { kind: "none" } : { kind: "ran", branches };
}

/** A name no source can write, for the counting closure. */
const COUNTING_NAME = "'counted";

/**
 * The program with a counting closure of f defined right after f, and
 * called at the end: f's body after the parameter's matches collected in
 * an `all` (the matches outside it, as `check<fx>` has them in the checked
 * form), unchecked and with no range, so each alternative of the matches
 * that enters the body gives one tuple of its results. A check with f's
 * own effect would stop at the first wrong count, and hold the
 * alternatives after it. Only the observed call is the counting closure:
 * f's own calls inside it stay f's.
 */
function countingCall({ program, lambda }: Runnable, argument: string): Expression {
  const { declared, range: _range, ...unchecked } = lambda;
  if (declared === undefined) throw new Error("f has no declared effect");
  const { names, matches, rest } = bodySpine(lambda.body, declared.domain);
  const matched = new Set(matches.flatMap((match) => [...freeVariables(match)]));
  const inside = names.filter((name) => !matched.has(name));
  const collect: Expression = { kind: "all", body: exists(inside, rest) };
  const counting: Lambda = {
    ...unchecked,
    body: exists(
      names.filter((name) => matched.has(name)),
      matches.reduceRight<Expression>(
        (second, first) => ({ kind: "sequence", first, second }),
        collect,
      ),
    ),
  };
  const call = plainCallOf(withDefinitionAfter(program, lambda, counting), counting, argument);
  if (call === null) throw new Error("f is not defined at top level");
  return call;
}

/** The program with `'counted := counting` right after the definition of `after`. */
function withDefinitionAfter(program: Expression, after: Lambda, counting: Lambda): Expression {
  const name: Expression & { readonly kind: "variable" } = {
    kind: "variable",
    name: COUNTING_NAME,
  };
  const insert = (node: Expression): Expression => {
    switch (node.kind) {
      case "exists":
        return { ...node, body: insert(node.body) };
      case "sequence": {
        const { first } = node;
        const second = insert(node.second);
        return first.kind === "equal" && first.right === after
          ? {
              ...node,
              second: {
                kind: "sequence",
                first: { kind: "equal", left: name, right: counting },
                second,
              },
            }
          : { ...node, second };
      }
      default:
        return node;
    }
  };
  return { kind: "exists", name: COUNTING_NAME, body: insert(program) };
}

/** The branches that run the injected call in one branch of the program (marked by an empty source). */
function callBranchesOf(branch: BranchSnapshot): BranchSnapshot[] {
  return (branch.searches ?? [])
    .filter(
      (search) => search.kind === "all" && search.source?.start === -1 && search.source.end === -1,
    )
    .flatMap((search) => search.snapshot.branches);
}

/**
 * Every piece of work the stuck branches wait on, with what it waits
 * inside: the fors whose rounds it belongs to, and the searches around it.
 * A search's task is a record as well as the work inside it, and the work
 * beside a search is kept. A round whose for has no result task yet (its
 * generator still runs: `for-next`) belongs to the fors of that branch.
 */
function waitRecords(
  branches: readonly BranchSnapshot[],
  around: readonly (SourceRange | null)[] = [],
): WaitRecord[] {
  return branches
    .filter((branch) => branch.status === "stuck")
    .flatMap((branch) => {
      const owners = branch.work.filter((work) => work.waiting !== null && work.owns.length > 0);
      const generators = branch.work.filter((work) => work.operation === "for-next");
      const inside = (work: BranchSnapshot["work"][number]): (SourceRange | null)[] => {
        const owned = owners.filter((owner) =>
          owner.owns.some((round) => work.rounds.includes(round)),
        );
        const fors = owned.length > 0 || work.rounds.length === 0 ? owned : generators;
        return [...around, ...fors.map((owner) => owner.source)];
      };
      const own = branch.work.flatMap((work) =>
        work.waiting === null
          ? []
          : [
              {
                source: work.source,
                inside: inside(work),
                reason: work.waiting.reason,
                message: work.waiting.message,
              },
            ],
      );
      const inner = (branch.searches ?? []).flatMap((search) => {
        const task = branch.work.find((work) => work.id === search.taskId);
        const base = task === undefined ? [...around] : inside(task);
        return waitRecords(search.snapshot.branches, [...base, search.source]);
      });
      return [...own, ...inner];
    });
}

export function observedText(observed: Observed): string {
  switch (observed.kind) {
    case "cut":
      return "cut";
    case "none":
      return "never called";
    case "ran":
      return observed.branches
        .map((branch) => {
          const stuck =
            branch.stuck === null
              ? ""
              : `stuck: ${[...new Set(branch.stuck.map((record) => record.message))].join(" ")}; `;
          const counts =
            branch.counts === null
              ? "unestablished"
              : branch.counts.join(", ") || "none (rejected by the matches)";
          return `${stuck}${branch.total} results; the body's counts ${counts}`;
        })
        .join(" | ");
  }
}
