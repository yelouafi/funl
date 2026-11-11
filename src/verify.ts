/*
 * Verify as a mode of the machine (docs/verify-machine.md): the program runs
 * on the real machine, and each function with a declared count effect is
 * also run, where it is made, on a skolem argument, splitting into worlds
 * where the body asks something of it. This module starts that run and
 * reads its worlds as verdicts.
 *
 * It stands beside `infer` (src/infer.ts), which remains the verifier the
 * UI shows; the two are compared in src/verify.table.test.ts.
 */
import { effectsText, unreachable } from "./ast.ts";
import type { Expression } from "./ast.ts";
import { DEFAULT_VERIFY_LIMITS, Machine } from "./machine.ts";
import type { Verification, VerifyLimits, WorldOutcome } from "./machine.ts";
import type { Lambda } from "./runtime.ts";
import type { SourceRange } from "./source.ts";

/**
 * proved: every world keeps the effect, given the declared effects and
 * ranges of the functions it treats as opaque. violated: some world breaks
 * it. stuck: none breaks it, but some world cannot finish. unknown: a budget
 * ran out or the body does something verify does not model; never a guess.
 */
export type Verdict = "proved" | "violated" | "stuck" | "unknown";

export interface Finding {
  readonly kind: "violation" | "stuck";
  /** As `infer` words its diagnostics: "declared <succeeds>, but this function may fail". */
  readonly message: string;
  readonly culprits: readonly SourceRange[];
  /** The path condition of one world that shows it: a description of the arguments. */
  readonly assumptions: readonly string[];
  /** One such argument, as source, when one was found. */
  readonly witness: string | null;
}

export interface FunctionReport {
  readonly lambda: Lambda;
  readonly verdict: Verdict;
  readonly findings: readonly Finding[];
  /** Why the verdict is not definite, when a world was abandoned or never ended. */
  readonly unknown: readonly string[];
  /**
   * What does not count against the effect but is worth saying: arguments on
   * which the parameter's own matches get stuck, so the body never decides.
   */
  readonly notes: readonly string[];
  /** The worlds of every closure the run made of the function. */
  readonly worlds: readonly WorldOutcome[];
}

export interface VerifyReport {
  /** One report per function term with a declared count effect, in source order. */
  readonly functions: readonly FunctionReport[];
  of(lambda: Expression): FunctionReport | undefined;
}

export interface VerifyOptions {
  /** Machine steps for the whole run, the program's own included. */
  readonly steps?: number;
  readonly limits?: VerifyLimits;
}

/** Steps for a whole verifying run by default: several verifications' worth. */
export const VERIFY_RUN_STEPS = 100_000;

export function verify(program: Expression, options: VerifyOptions = {}): VerifyReport {
  const machine = new Machine(program, { verify: options.limits ?? DEFAULT_VERIFY_LIMITS });
  machine.run(options.steps ?? VERIFY_RUN_STEPS);
  const verifications = machine.verifications();
  const functions = declaredFunctions(program).map((lambda) =>
    report(
      lambda,
      verifications.filter((verification) => verification.lambda === lambda),
    ),
  );
  return {
    functions,
    of: (lambda) => functions.find((found) => found.lambda === lambda),
  };
}

function report(lambda: Lambda, verifications: readonly Verification[]): FunctionReport {
  const effect = lambda.declared?.effect;
  if (effect === undefined) throw new Error("Only a function with a count effect is verified.");
  const subject = lambda.declared?.contract === true ? "a function of this type" : "this function";
  const declared = `declared ${effectsText({ effect })}, but ${subject}`;
  const worlds = verifications.flatMap((verification) => verification.worlds);
  const unknown = new Set<string>();
  if (verifications.length === 0) unknown.add("The run made no closure of this function.");

  // Worlds that are calls with a counted body, and those among them with a wrong count.
  const calls: WorldOutcome[] = [];
  const miscounted: WorldOutcome[] = [];
  const broken: WorldOutcome[] = [];
  const stuck: WorldOutcome[] = [];
  const notes = new Set<string>();
  for (const world of worlds) {
    switch (world.status) {
      case "pruned":
        // A discharged world stands for no argument; an abandoned one for unknown ones.
        if (world.dropped !== "discharged") unknown.add(world.diagnostic ?? "A world was dropped.");
        break;
      case "running":
        unknown.add("The run's step budget ended before the verification did.");
        break;
      case "stuck":
        // Stuck in the parameter's matches: no call was made, as when they fail.
        if (world.matched) stuck.push(world);
        else notes.add(`The parameter's matches may get stuck: ${waits(world)}`);
        break;
      case "error":
        if (world.check?.finished === true) {
          calls.push(world);
          miscounted.push(world);
        } else {
          broken.push(world);
        }
        break;
      case "succeeded":
      case "failed":
        // Failing in the parameter's matches is not a call; past them, the check passed.
        if (world.check?.finished === true) calls.push(world);
        break;
      default:
        unreachable(world.status);
    }
  }

  const findings: Finding[] = [];
  const add = (
    kind: Finding["kind"],
    message: string,
    shown: readonly WorldOutcome[],
    culprits: readonly (SourceRange | null)[],
  ): void => {
    const [first] = shown;
    if (first === undefined) return;
    findings.push({
      kind,
      message,
      culprits: distinct(culprits),
      assumptions: first.assumptions,
      witness: first.witness,
    });
  };
  // "fails" and "succeeds" claim every call does; they need every world's count.
  const every = (wrong: readonly WorldOutcome[]): boolean =>
    unknown.size === 0 &&
    stuck.length === 0 &&
    broken.length === 0 &&
    wrong.length === calls.length;
  const results = (world: WorldOutcome): number => world.check?.results ?? 0;
  const none = miscounted.filter((world) => results(world) === 0);
  const several = miscounted.filter((world) => results(world) > 1);
  const some = miscounted.filter((world) => results(world) > 0);
  switch (effect) {
    case "succeeds":
      add(
        "violation",
        `${declared} ${every(none) ? "fails" : "may fail"}`,
        none,
        none.flatMap((world) => world.check?.failures ?? []),
      );
      break;
    case "decides":
      break;
    case "fails":
      add(
        "violation",
        `${declared} ${every(some) ? "succeeds" : "may succeed"}`,
        some,
        some.flatMap((world) => world.check?.successes ?? []),
      );
      break;
    default:
      unreachable(effect);
  }
  if (effect !== "fails") {
    add(
      "violation",
      `${declared} may give several results`,
      several,
      several.flatMap((world) => world.check?.successes ?? []),
    );
  }
  for (const message of new Set(broken.map((world) => world.broken?.message ?? ""))) {
    const shown = broken.filter((world) => (world.broken?.message ?? "") === message);
    add(
      "violation",
      `${declared} may error: ${message}`,
      shown,
      shown.map((world) => world.broken?.source ?? null),
    );
  }
  for (const message of new Set(stuck.map(waits))) {
    const shown = stuck.filter((world) => waits(world) === message);
    add(
      "stuck",
      `${declared} may get stuck: ${message}`,
      shown,
      shown.flatMap((world) => world.waiting.map((work) => work.source)),
    );
  }

  const verdict: Verdict = findings.some((finding) => finding.kind === "violation")
    ? "violated"
    : findings.length > 0
      ? "stuck"
      : unknown.size > 0
        ? "unknown"
        : "proved";
  return { lambda, verdict, findings, unknown: [...unknown], notes: [...notes], worlds };
}

/** Why a stuck world waits, in the machine's words. */
function waits(world: WorldOutcome): string {
  return world.waiting.map((work) => work.message).join(" ") || (world.diagnostic ?? "");
}

function distinct(ranges: readonly (SourceRange | null)[]): SourceRange[] {
  const found = new Map<string, SourceRange>();
  for (const range of ranges) {
    if (range !== null) found.set(`${range.start}:${range.end}`, range);
  }
  return [...found.values()];
}

/** Every function term with a declared count effect, in source order. */
function declaredFunctions(program: Expression): Lambda[] {
  const found: Lambda[] = [];
  const visit = (node: Expression): void => {
    if (node.kind === "lambda" && node.declared?.effect !== undefined) found.push(node);
    for (const part of parts(node)) visit(part);
  };
  visit(program);
  return found;
}

function parts(node: Expression): readonly Expression[] {
  switch (node.kind) {
    case "integer":
    case "variable":
    case "builtin":
    case "current":
    case "fail":
      return [];
    case "tuple":
      return node.items;
    case "lambda":
    case "exists":
    case "all":
    case "one":
    case "check":
      return [node.body];
    case "var":
      return [node.value, node.body];
    case "set":
      return [node.value];
    case "equal":
    case "choice":
    case "arithmetic":
    case "compare":
      return [node.left, node.right];
    case "sequence":
      return [node.first, node.second];
    case "if":
      return [node.condition, node.thenBody, node.elseBody];
    case "for":
      return [node.condition, node.body];
    case "apply":
      return [node.callee, node.argument];
    default:
      return unreachable(node);
  }
}
