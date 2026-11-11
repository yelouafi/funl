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
import { infer } from "./infer.ts";
import type { Summary } from "./infer.ts";
import { DEFAULT_VERIFY_LIMITS, Machine } from "./machine.ts";
import type { Verification, VerifyLimits, WorldOutcome } from "./machine.ts";
import type { Lambda } from "./runtime.ts";
import type { SourceRange } from "./source.ts";
import { everyKind } from "./world.ts";
import type { Kind } from "./world.ts";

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
  /**
   * The function terms whose declared effect and range a world took for
   * granted at a call: "proved" holds if their declarations do, which their
   * own reports say. A contract's wrapper here stands for a parameter's
   * function type, which the argument is assumed to keep.
   */
  readonly relies: readonly Lambda[];
  /**
   * Whether every result is a known value. One that holds an unknown (as
   * `exists y { y }`) keeps the count, but a caller cannot take the call by
   * its declaration: that gives it a known result.
   */
  readonly knownResults: boolean;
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
  // The analysis supplies what a recursive call returns: verify does not unfold recursion.
  const inference = infer(program);
  const machine = new Machine(program, {
    verify: options.limits ?? DEFAULT_VERIFY_LIMITS,
    summaries: (lambda) => resultKinds(inference.summary(lambda)),
  });
  machine.run(options.steps ?? VERIFY_RUN_STEPS);
  const verifications = machine.verifications();
  const functions = declaredFunctions(program).flatMap((lambda) => {
    const made = verifications.filter((verification) => verification.lambda === lambda);
    // A contract's wrapper stands for a function type: where the run matched
    // no function against the type, there is nothing to hold to it.
    return made.length === 0 && lambda.declared?.contract === true ? [] : [report(lambda, made)];
  });
  relative(functions);
  return {
    functions,
    of: (lambda) => functions.find((found) => found.lambda === lambda),
  };
}

/**
 * "Proved" takes for granted the declaration of each callee a world relied
 * on. A callee that breaks its declaration is reported itself, and the
 * caller stays proved relative to it. But where nothing is reported of the
 * callee, because its own verdict is unknown, or its results may hold
 * unknowns (which its count effect does not forbid, and a caller's world
 * took for known), the caller's proof rests on nothing: it is unknown too.
 * Repeated until stable, since that makes more verdicts unknown.
 */
function relative(functions: FunctionReport[]): void {
  for (let changed = true; changed;) {
    changed = false;
    for (const [index, current] of functions.entries()) {
      if (current.verdict !== "proved") continue;
      const reasons = current.relies.flatMap((callee) => {
        const relied = functions.find((found) => found.lambda === callee);
        // A function type no value was matched against: the argument is assumed to keep it.
        if (relied === undefined) return callee.declared?.contract === true ? [] : [unverified];
        if (!relied.knownResults) return [openResults];
        return relied.verdict === "unknown" ? [unverified] : [];
      });
      if (reasons.length === 0) continue;
      functions[index] = { ...current, verdict: "unknown", unknown: [...new Set(reasons)] };
      changed = true;
    }
  }
}

const unverified = "It takes a call by a declaration that no verification establishes.";
const openResults =
  "It takes a call by the declaration of a function whose results may hold unknowns.";

/**
 * The kinds of value a summary's results may be: all that crosses from the
 * analysis to the machine mode. None when the analysis finds no result at
 * all; null without a summary.
 */
function resultKinds(summary: Summary | undefined): ReadonlySet<Kind> | null {
  if (summary === undefined) return null;
  if (summary.count === null || summary.count.max === 0) return new Set();
  const shape = summary.range;
  if (shape.kind === "any") return everyKind;
  const kinds = new Set<Kind>();
  if (shape.int) kinds.add("int");
  if (shape.tuples.length > 0 || shape.array !== null) kinds.add("tuple");
  if (shape.functions !== null) kinds.add("function");
  if (shape.reference !== null) kinds.add("reference");
  return kinds;
}

/**
 * Why a stuck world is stuck. "matches": a parameter's match still waits, so
 * no call was made. "declaration": a call taken by its declaration, or its
 * range, waits, and nothing waits for good; a real run, with the callee's
 * body, may not wait there at all, so this says nothing of runs. "run": as a
 * run on such an argument would be.
 */
export function stuckBy(world: WorldOutcome): "matches" | "declaration" | "run" {
  if (!world.matched) return "matches";
  const forGood = world.waiting.some((work) => work.reason === "unsupported");
  return world.waiting.some((work) => work.declared) && !forGood ? "declaration" : "run";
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
    if (world.trustsOpenResult) {
      unknown.add(
        "It takes for a known value the result of a function argument whose type allows a tuple or a function, which may hold unknowns.",
      );
    }
    switch (world.status) {
      case "pruned":
        // A discharged world stands for no argument; an abandoned one for unknown ones.
        if (world.dropped !== "discharged") unknown.add(world.diagnostic ?? "A world was dropped.");
        break;
      case "running":
        unknown.add("The run's step budget ended before the verification did.");
        break;
      case "stuck":
        switch (stuckBy(world)) {
          case "matches":
            // No call was made, as when the matches fail.
            notes.add(`The parameter's matches may get stuck: ${waits(world)}`);
            break;
          case "declaration":
            unknown.add(`A call taken by its declaration waits: ${waits(world)}`);
            break;
          case "run":
            stuck.push(world);
            break;
        }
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

  if (worlds.some((world) => world.forked)) {
    notes.add(
      "The parameter's matches make a choice: the effect is checked for each alternative, so a call gives the body's results once per alternative.",
    );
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
  const relies = [...new Set(worlds.flatMap((world) => world.relies))];
  return {
    lambda,
    verdict,
    findings,
    unknown: [...unknown],
    notes: [...notes],
    worlds,
    relies,
    knownResults: !worlds.some((world) => world.check?.open === true),
  };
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
