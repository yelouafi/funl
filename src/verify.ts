/*
 * Verify as a mode of the machine (docs/verify-machine.md): the program runs
 * on the real machine, and each function with a declared count effect is
 * also run, where it is made, on a skolem argument, splitting into worlds
 * where the body asks something of it. This module starts that run and
 * reads its worlds as verdicts.
 *
 * It stands beside `infer` (src/infer.ts): the product shows this mode's
 * verdict, and the analysis's where this one is unknown (src/verdicts.ts).
 * The two are compared in src/verify.table.test.ts.
 */
import { bodySpine, effectsText, freeVariables, subexpressions, unreachable } from "./ast.ts";
import type { CheckEffect, Expression, Pattern } from "./ast.ts";
import { holdsContract } from "./declaration.ts";
import { infer } from "./infer.ts";
import type { Inference, Summary } from "./infer.ts";
import { DEFAULT_VERIFY_LIMITS, Machine } from "./machine.ts";
import type { AbandonCause, VerifyLimits } from "./machine.state.ts";
import type { Verification, WorldOutcome } from "./verify.worlds.ts";
import type { Lambda } from "./runtime.ts";
import type { SourceRange } from "./source.ts";
import { EXAMPLE_STEPS, exampleSearch, noExamples } from "./verify.examples.ts";
import type { ExampleSearch, Shown } from "./verify.examples.ts";
import { everyKind, minimalCondition, partName, readerText } from "./world.ts";
import type { Kind, ParameterFacts } from "./world.ts";

/**
 * proved: every world keeps the effect, given the declared effects and
 * ranges of the functions it treats as opaque, with captures as the program
 * finally binds them; and the run calls the function only once they are so
 * bound (proviso 2, the "early-call" reason). violated: some world breaks
 * it. stuck: none breaks it, but some world cannot finish. unknown: a budget
 * ran out, the body does something verify does not model, or the run calls
 * the function while a capture is still unknown; never a guess.
 */
export type Verdict = "proved" | "violated" | "stuck" | "unknown";

/**
 * How a function breaks its declared effect, as data: the wording is made
 * from it where it is shown (`claimText`, `Finding.message`).
 */
export type Problem =
  /** A call has no result. `always`: every call, where that may be claimed. */
  | { readonly kind: "fails"; readonly always: boolean }
  /** A call has a result, against `<fails>`. */
  | { readonly kind: "succeeds"; readonly always: boolean }
  | { readonly kind: "several" }
  /** A check inside the body breaks, with the machine's message for it. */
  | { readonly kind: "errors"; readonly detail: string }
  /** The body cannot finish, with what it waits on. */
  | { readonly kind: "stuck"; readonly detail: string };

/** A problem as a claim about the function, without its detail: "may fail", "fails". */
export function claimText(problem: Problem): string {
  switch (problem.kind) {
    case "fails":
      return problem.always ? "fails" : "may fail";
    case "succeeds":
      return problem.always ? "succeeds" : "may succeed";
    case "several":
      return "may give several results";
    case "errors":
      return "may error";
    case "stuck":
      return "may get stuck";
  }
}

export interface Finding {
  readonly kind: "violation" | "stuck";
  readonly problem: Problem;
  /** As `infer` words its diagnostics: "declared <succeeds>, but this function may fail". */
  readonly message: string;
  readonly culprits: readonly SourceRange[];
  /** The path condition of one world that shows it: a description of the arguments. */
  readonly assumptions: readonly string[];
  /**
   * The same condition as it is worth showing: without the assumptions the
   * others imply, or the parameter says of every argument (minimalCondition).
   */
  readonly condition: readonly string[];
  /**
   * An argument that shows it, as source, when one was found. Always one
   * the ordinary machine was run on and seen to show the finding: drawn
   * from a world's path condition and then run, or, where that gives none,
   * found by running the function over a grid of arguments (`searched`).
   */
  readonly witness: string | null;
  /**
   * The witness comes from the search over the grid, not from the path
   * condition: its run shows the finding, on a path that need not be the
   * one `assumptions` describes.
   */
  readonly searched: boolean;
  /**
   * No argument was found that shows it. The world may stand for no
   * argument at all (the facts know only bounds of a product, so `x * x < 0`
   * is a path), so the finding is a "may" nothing confirms: sound, never
   * dropped, and worded "may … (no example found)".
   */
  readonly unconfirmed: boolean;
}

/**
 * Why the machine mode has no verdict of a function, as data: what kind of
 * reason it is decides how it is shown (a budget is not a limit of the
 * mode), and `unknownText` words it.
 */
export type Unknown =
  /**
   * The run's step budget cut the run. A cut run proves nothing, of any
   * function (see `report`).
   */
  | { readonly kind: "run-cut" }
  /**
   * The run made no closure of the function: it is made only inside another
   * function's body, where nothing is verified (as the authors'), or the
   * run never reached it.
   */
  | { readonly kind: "no-closure" }
  /** The run calls it before its captures are known values (proviso 2: noteEarlyCall in src/machine.ts). */
  | { readonly kind: "early-call" }
  /** A world took a call by a declaration that no verification establishes. */
  | { readonly kind: "unverified-callee" }
  /** A world took a call by the declaration of a function whose results may hold unknowns. */
  | { readonly kind: "open-callee-results" }
  /** A world took the result of a function argument for a known value (trustsOpenResult). */
  | { readonly kind: "open-argument-result" }
  /**
   * A check ended with a wrong count, or broke, while a parameter's match
   * still waited for a value the program binds: whether it is a call's is
   * not known.
   */
  | { readonly kind: "match-pending" }
  /** Verify gave up on a world: a budget of the verification, or a step it does not model. */
  | { readonly kind: "abandoned"; readonly cause: AbandonCause; readonly message: string }
  /** A call taken by its declaration waits, which says nothing of the run (stuckBy). */
  | { readonly kind: "declaration-waits"; readonly message: string };

export function unknownText(reason: Unknown): string {
  switch (reason.kind) {
    case "run-cut":
      return "The run's step budget ended it: a run that is cut proves nothing.";
    case "no-closure":
      return "The run made no closure of this function.";
    case "early-call":
      return "It captures an unknown that is bound later, if at all: the run calls it before then, and that call may bind the unknown itself.";
    case "unverified-callee":
      return "It takes a call by a declaration that no verification establishes.";
    case "open-callee-results":
      return "It takes a call by the declaration of a function whose results may hold unknowns.";
    case "open-argument-result":
      return "It takes for a known value the result of a function argument whose type allows a tuple or a function, which may hold unknowns.";
    case "match-pending":
      return "Its check ended while a parameter's match still waited for a value the program binds: whether that is a call is not known.";
    case "abandoned":
      return reason.message;
    case "declaration-waits":
      return `A call taken by its declaration waits: ${reason.message}`;
  }
}

/** Whether more budget could still give a verdict: the run's own ran out, or a verification's. */
export function isBudget(reason: Unknown): boolean {
  return reason.kind === "run-cut" || (reason.kind === "abandoned" && reason.cause === "budget");
}

export interface FunctionReport {
  readonly lambda: Lambda;
  readonly verdict: Verdict;
  readonly findings: readonly Finding[];
  /** Why the verdict is not definite, when a world was abandoned or never ended. */
  readonly unknown: readonly Unknown[];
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
   * The same functions, each with the verdict of its own report, for
   * showing next to this one: "proved" is relative to them, and stays
   * proved when one is violated or stuck (that one is reported itself).
   * "assumed" for a function type no value was matched against: nothing is
   * verified of it, the argument is assumed to keep it.
   */
  readonly reliedOn: readonly { readonly callee: Lambda; readonly verdict: Verdict | "assumed" }[];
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
  /**
   * The run's step budget ended it before the program did. Every function
   * is then unknown ("run-cut"): a cut run proves nothing.
   */
  readonly cut: boolean;
  of(lambda: Expression): FunctionReport | undefined;
}

export interface VerifyOptions {
  /** Machine steps for the whole run, the program's own included. */
  readonly steps?: number;
  readonly limits?: VerifyLimits;
  /** The analysis of the same program, when the caller already ran it. */
  readonly inference?: Inference;
  /**
   * Machine steps for each run of the search for an example of a finding
   * whose world gave no witness (src/verify.examples.ts); 0 for no search.
   */
  readonly exampleSteps?: number;
}

/** Steps for a whole verifying run by default: several verifications' worth. */
export const VERIFY_RUN_STEPS = 100_000;

export function verify(program: Expression, options: VerifyOptions = {}): VerifyReport {
  // The analysis supplies what a recursive call returns: verify does not unfold recursion.
  const inference = options.inference ?? infer(program);
  const machine = verifyingMachine(program, inference, options.limits);
  const cut = machine.run(options.steps ?? VERIFY_RUN_STEPS).status === "limited";
  const verifications = machine.verifications();
  const early = machine.calledEarly();
  const made = declaredFunctions(program).flatMap((lambda): Made[] => {
    const found = verifications.filter((verification) => verification.lambda === lambda);
    // A contract's wrapper stands for a function type: where the run matched
    // no function against the type, there is nothing to hold to it.
    return found.length === 0 && lambda.declared?.contract === true
      ? []
      : [{ lambda, verifications: found, early: early.has(lambda) }];
  });
  const exampleSteps = options.exampleSteps ?? EXAMPLE_STEPS;
  const examples: ExampleSearch =
    exampleSteps > 0 ? exampleSearch(program, exampleSteps) : noExamples;
  const functions = relative(made, { program, cut, examples });
  return {
    functions,
    cut,
    of: (lambda) => functions.find((found) => found.lambda === lambda),
  };
}

/**
 * A machine in verify mode as `verify` runs it, with the analysis's
 * summaries of recursive functions: also what the debugger steps, so a
 * verification seen there is the one a verdict was read from.
 */
export function verifyingMachine(
  program: Expression,
  inference: Inference,
  limits: VerifyLimits = DEFAULT_VERIFY_LIMITS,
): Machine {
  return new Machine(program, {
    verify: limits,
    summaries: (lambda) => resultKinds(inference.summary(lambda)),
  });
}

/** The witnesses of one finding's worlds that are run to confirm one as its example. */
const WITNESSES_TRIED = 4;

/** A declared function term with the verifications the run started of it. */
interface Made {
  readonly lambda: Lambda;
  readonly verifications: readonly Verification[];
  /**
   * The run called the function while something it captures was still
   * unknown (Machine.calledEarly): its worlds saw the captures as finally
   * bound, which that call did not, so they prove nothing of it.
   */
  readonly early: boolean;
}

/** What every report is read from, beside the function's own verifications. */
interface Run {
  readonly program: Expression;
  /** The run's step budget ended it: see `report`. */
  readonly cut: boolean;
  readonly examples: ExampleSearch;
}

/** What a report needs of the reports of the functions its worlds relied on. */
interface Standing {
  /** Why a world of `caller` that relied on `callee` rests on nothing; null when it stands. */
  baseless(callee: Lambda, caller: Lambda): Unknown | null;
  /** The callee's own verdict; "assumed" for a function type nothing was matched against. */
  verdictOf(callee: Lambda): Verdict | "assumed";
}

/** Before any report exists: every callee is taken to keep its declaration. */
const optimistic: Standing = { baseless: () => null, verdictOf: () => "proved" };

/**
 * A world that took a call by a declaration holds only as far as the
 * declaration does. A callee that breaks its declaration is reported itself,
 * and what the caller's world found stands relative to it. But where nothing
 * is reported of the callee, because its own verdict is unknown, or its
 * results may hold unknowns (which its count effect does not forbid, and the
 * caller's world took for known), the world rests on nothing: it shows
 * neither that the caller keeps its effect nor that it breaks it, and the
 * caller's verdict is unknown as far as it depends on that world.
 *
 * Repeated until stable, since that makes more verdicts unknown. Worlds are
 * only ever taken away, so findings shrink and it ends.
 */
function relative(made: readonly Made[], run: Run): FunctionReport[] {
  let reports = made.map((function_) => report(function_, run, optimistic));
  for (;;) {
    const known = reports;
    const standing: Standing = {
      baseless: (callee, caller) => {
        const relied = known.find((found) => found.lambda === callee);
        // A function type no value was matched against: the argument is assumed to keep it.
        if (relied === undefined) {
          return callee.declared?.contract === true ? null : { kind: "unverified-callee" };
        }
        if (!relied.knownResults) return { kind: "open-callee-results" };
        // Its own recursive calls it takes by induction, whatever else is unknown of it.
        return relied.verdict === "unknown" && callee !== caller
          ? { kind: "unverified-callee" }
          : null;
      },
      verdictOf: (callee) => {
        const relied = known.find((found) => found.lambda === callee);
        if (relied !== undefined) return relied.verdict;
        return callee.declared?.contract === true ? "assumed" : "unknown";
      },
    };
    const next = made.map((function_) => report(function_, run, standing));
    const stable = next.every((found, index) => found.verdict === known[index]?.verdict);
    reports = next;
    if (stable) return reports;
  }
}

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
 * no call was made. "declaration": a call taken by its declaration waits, or
 * its range does. The step taken for such a call is not the body's: it
 * waits for the parameter's matches and wherever a body may wait to fork,
 * while the body itself starts at once and may fail the run or not wait at
 * all. So the run may be stuck, fail or go on, and the world says nothing.
 * "run": as a run on such an argument would be.
 */
export function stuckBy(world: WorldOutcome): "matches" | "declaration" | "run" {
  if (!world.matched) return "matches";
  return world.waiting.some((work) => work.declared) ? "declaration" : "run";
}

/**
 * One function's report, read from the worlds of its verifications.
 *
 * A cut run proves nothing. This is the one place that says so, and it says
 * it of every function, before anything is read. When the run's step budget
 * ends it, some branch of the program is still running, and whatever a
 * report reads may still change: the branch may make another closure of the
 * function, with other captures and so other worlds (`c := (1 | 0)`, cut
 * after the first alternative made a closure that keeps the effect); it may
 * call the function while a capture is unknown, which takes back every
 * world of it (Made.early); it may bind what a stuck world waits on; and
 * the same holds of every callee a world relied on. No function's closures
 * are known to be all made, so none has a verdict, and no finding is read
 * either: a world of a cut run is not yet what the program makes of it.
 */
function report(made: Made, run: Run, standing: Standing): FunctionReport {
  const { lambda } = made;
  const effect = lambda.declared?.effect;
  if (effect === undefined) throw new Error("Only a function with a count effect is verified.");
  const worlds = made.verifications.flatMap((verification) => verification.worlds);
  if (run.cut) {
    return {
      lambda,
      verdict: "unknown",
      findings: [],
      unknown: [{ kind: "run-cut" }],
      notes: [],
      worlds,
      relies: [],
      reliedOn: [],
      knownResults: false,
    };
  }
  const reading = readWorlds(made, worlds, standing);
  const relies = [...new Set(worlds.flatMap((world) => world.relies))];
  const reliedOn = relies.map((callee) => ({ callee, verdict: standing.verdictOf(callee) }));
  const subject: Subject = {
    lambda,
    effect,
    // An argument of a function type is assumed to keep it, which integers
    // and tuples do not: a run on one of those shows nothing of the function.
    searchable:
      !relies.some((callee) => callee.declared?.contract === true) &&
      !mayTakeFunctionType(run.program, lambda),
    parameter: parameterFacts(lambda),
  };
  const findings = evidenceIn(effect, reading, mayClaimEvery(reading, reliedOn)).flatMap(
    (evidence) => finding(evidence, subject, run.examples) ?? [],
  );
  return {
    lambda,
    verdict: verdictOf(findings, reading.unknown),
    findings,
    unknown: reading.unknown,
    notes: reading.notes,
    worlds,
    relies,
    reliedOn,
    knownResults: !worlds.some((world) => world.check?.open === true),
  };
}

function verdictOf(findings: readonly Finding[], unknown: readonly Unknown[]): Verdict {
  if (findings.some((finding) => finding.kind === "violation")) return "violated";
  if (findings.length > 0) return "stuck";
  return unknown.length > 0 ? "unknown" : "proved";
}

/** A function's worlds, sorted by what each says of it. */
interface Reading {
  /** Worlds that are calls with a counted body. */
  readonly calls: readonly WorldOutcome[];
  /** Those among the calls with a count the effect does not allow. */
  readonly miscounted: readonly WorldOutcome[];
  /** Calls in which a check inside the body broke. */
  readonly broken: readonly WorldOutcome[];
  /** Calls stuck as a run on such an argument would be. */
  readonly stuck: readonly WorldOutcome[];
  readonly unknown: readonly Unknown[];
  readonly notes: readonly string[];
}

const MATCHES_CHOOSE_NOTE =
  "The parameter's matches make a choice: the effect is checked for each alternative, so a call gives the body's results once per alternative.";

function readWorlds(made: Made, worlds: readonly WorldOutcome[], standing: Standing): Reading {
  const calls: WorldOutcome[] = [];
  const miscounted: WorldOutcome[] = [];
  const broken: WorldOutcome[] = [];
  const stuck: WorldOutcome[] = [];
  // One reason is listed once, however many worlds give it.
  const unknown = new Map<string, Unknown>();
  const unknownFor = (reason: Unknown): void => {
    unknown.set(unknownText(reason), reason);
  };
  const notes = new Set<string>();
  const matchesStuck = (world: WorldOutcome): void => {
    notes.add(`The parameter's matches may get stuck: ${waits(world)}`);
  };
  if (made.verifications.length === 0) unknownFor({ kind: "no-closure" });
  // No world is the early call's: a world holds the unknown rigid and waits
  // for the program to bind it, where that call may bind it itself. So the
  // worlds neither add up to "proved" nor show what the function does (a
  // world stuck on the unknown is a call that went on), and none is read.
  if (made.early) unknownFor({ kind: "early-call" });

  for (const world of made.early ? [] : worlds) {
    const baseless = world.relies.flatMap((callee) => standing.baseless(callee, made.lambda) ?? []);
    if (baseless.length > 0) {
      // Whatever this world found, or was discharged for, rests on a callee
      // that is not as the world took it.
      for (const reason of baseless) unknownFor(reason);
      continue;
    }
    if (world.trustsOpenResult) unknownFor({ kind: "open-argument-result" });
    switch (world.status) {
      case "pruned":
        // A discharged world stands for no argument; an abandoned one for unknown ones.
        if (world.dropped !== "discharged") {
          unknownFor({
            kind: "abandoned",
            cause: world.abandonedFor ?? "unmodelled",
            message: readerText(world.diagnostic ?? "A world was dropped."),
          });
        }
        break;
      case "running":
        // Only a cut run leaves a world running, and `report` reads none of those.
        unknownFor({ kind: "run-cut" });
        break;
      case "stuck":
        switch (stuckBy(world)) {
          case "matches":
            // No call was made, as when the matches fail.
            matchesStuck(world);
            break;
          case "declaration":
            unknownFor({ kind: "declaration-waits", message: waits(world) });
            break;
          case "run":
            stuck.push(world);
            break;
        }
        break;
      case "error":
        if (world.errorIn !== "check") {
          // A check broke inside the parameter's matches: a run errors there too.
          broken.push(world);
        } else if (world.matchesWait === "for-good") {
          // The check ended, with a wrong count or a broken check inside,
          // while a parameter's match still waits: the world is not a call
          // either, though it is not stuck. `x: nat` waits for good on a
          // tuple, whatever the body gives for it, and a run on one is
          // stuck in the match.
          matchesStuck(world);
        } else if (world.matchesWait === "for-now") {
          unknownFor({ kind: "match-pending" });
        } else if (world.check?.finished === true) {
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
  if (worlds.some((world) => world.forked)) notes.add(MATCHES_CHOOSE_NOTE);
  return { calls, miscounted, broken, stuck, unknown: [...unknown.values()], notes: [...notes] };
}

/**
 * Whether a finding may say "every call does". "fails" and "succeeds" claim
 * that of every call, so they need every world's count, and every world
 * discharged to be no run at all.
 *
 * A world relative to a callee that does not keep its declaration speaks
 * only of the runs where the callee behaves as declared, and a world its
 * range discharged may be a real run (`g := (n: int)<succeeds>: (r => { n
 * > 0; r }) => n` returns on no n <= 0, as declared; it does in a run).
 * The function itself is such a callee where it calls itself: a recursive
 * call is taken by induction, which holds only of a function that keeps
 * its declaration. One with a finding does not, so its own range may have
 * discharged a real run, and no finding of it is definite (round 4, A′).
 * The verdict asked is the one of the round before, as for any callee. A
 * function type is the argument's to keep.
 */
function mayClaimEvery(
  reading: Reading,
  reliedOn: FunctionReport["reliedOn"],
): (wrong: readonly WorldOutcome[]) => boolean {
  const conditional = reliedOn.some(({ verdict }) => verdict !== "proved" && verdict !== "assumed");
  return (wrong) =>
    !conditional &&
    reading.unknown.length === 0 &&
    reading.stuck.length === 0 &&
    reading.broken.length === 0 &&
    wrong.length === reading.calls.length;
}

/** What one finding is read from: the worlds that show it, and which concrete run is an example of it. */
interface Evidence {
  readonly kind: Finding["kind"];
  /** With `always` set where every call may be claimed to; an example is still needed to say so. */
  readonly problem: Problem;
  readonly shown: readonly WorldOutcome[];
  readonly culprits: readonly (SourceRange | null)[];
  readonly shows: (run: Shown) => boolean;
}

/** The problems the worlds show against the effect, each with its worlds; those with none are dropped later. */
function evidenceIn(
  effect: CheckEffect,
  { miscounted, broken, stuck }: Reading,
  every: (wrong: readonly WorldOutcome[]) => boolean,
): Evidence[] {
  const results = (world: WorldOutcome): number => world.check?.results ?? 0;
  const counts = (allowed: (results: number) => boolean) => (run: Shown) =>
    run.kind === "count" && allowed(run.results);
  const found: Evidence[] = [];
  switch (effect) {
    case "succeeds": {
      const none = miscounted.filter((world) => results(world) === 0);
      found.push({
        kind: "violation",
        problem: { kind: "fails", always: every(none) },
        shown: none,
        culprits: none.flatMap((world) => world.check?.failures ?? []),
        shows: counts((count) => count === 0),
      });
      break;
    }
    case "decides":
      break;
    case "fails": {
      const some = miscounted.filter((world) => results(world) > 0);
      found.push({
        kind: "violation",
        problem: { kind: "succeeds", always: every(some) },
        shown: some,
        culprits: some.flatMap((world) => world.check?.successes ?? []),
        shows: counts((count) => count > 0),
      });
      break;
    }
    default:
      unreachable(effect);
  }
  if (effect !== "fails") {
    const several = miscounted.filter((world) => results(world) > 1);
    found.push({
      kind: "violation",
      problem: { kind: "several" },
      shown: several,
      culprits: several.flatMap((world) => world.check?.successes ?? []),
      shows: counts((count) => count > 1),
    });
  }
  const breaks = (world: WorldOutcome): string => readerText(world.broken?.message ?? "");
  for (const detail of new Set(broken.map(breaks))) {
    const shown = broken.filter((world) => breaks(world) === detail);
    found.push({
      kind: "violation",
      problem: { kind: "errors", detail },
      shown,
      culprits: shown.map((world) => world.broken?.source ?? null),
      shows: (run) => run.kind === "broken",
    });
  }
  for (const detail of new Set(stuck.map(waits))) {
    const shown = stuck.filter((world) => waits(world) === detail);
    found.push({
      kind: "stuck",
      problem: { kind: "stuck", detail },
      shown,
      culprits: shown.flatMap((world) => world.waiting.map((work) => work.source)),
      shows: (run) => run.kind === "stuck",
    });
  }
  return found;
}

/** The function a finding is about, as far as wording it and looking for its example go. */
interface Subject {
  readonly lambda: Lambda;
  readonly effect: CheckEffect;
  /** Whether a run on an integer or a tuple shows something of the function. */
  readonly searchable: boolean;
  readonly parameter: ParameterFacts;
}

/**
 * One finding, from the worlds that show it; null when none does.
 *
 * An example is a call the ordinary machine was seen to end this way, never
 * a path condition's word alone: a world's witness is run before it is
 * shown, and where none of them shows the finding, the grid is searched. (A
 * world that took a call by a declaration has no witness at all: see
 * `witnesses`.) Without an example the finding is a "may", whatever the
 * worlds add up to.
 */
function finding(
  { kind, problem, shown, culprits, shows }: Evidence,
  { lambda, effect, searchable, parameter }: Subject,
  examples: ExampleSearch,
): Finding | null {
  const drawn = [...new Set(shown.flatMap((world) => world.witness ?? []))].slice(
    0,
    WITNESSES_TRIED,
  );
  const confirmed = searchable
    ? drawn.find((argument) => examples.confirms(lambda, argument, shows))
    : undefined;
  // The world to show: the one whose witness is the example; else one with a witness.
  const first =
    shown.find((world) => world.witness !== null && world.witness === confirmed) ??
    shown.find((world) => world.witness !== null) ??
    shown[0];
  if (first === undefined) return null;
  const searched = confirmed === undefined && searchable ? examples.find(lambda, shows) : null;
  const witness = confirmed ?? searched;
  const claimed: Problem =
    witness === null && (problem.kind === "fails" || problem.kind === "succeeds")
      ? { ...problem, always: false }
      : problem;
  return {
    kind,
    problem: claimed,
    message: findingMessage(lambda, effect, claimed, witness !== null),
    culprits: distinct(culprits),
    assumptions: first.assumptions,
    condition: first.world === null ? first.assumptions : minimalCondition(first.world, parameter),
    witness,
    searched: searched !== null,
    unconfirmed: witness === null,
  };
}

/** "declared <succeeds>, but this function may fail (no example found)", or with a detail after a colon. */
function findingMessage(
  lambda: Lambda,
  effect: CheckEffect,
  problem: Problem,
  confirmed: boolean,
): string {
  const subject = lambda.declared?.contract === true ? "a function of this type" : "this function";
  const claim = `${claimText(problem)}${confirmed ? "" : " (no example found)"}`;
  const detail = problem.kind === "errors" || problem.kind === "stuck" ? `: ${problem.detail}` : "";
  return `declared ${effectsText({ effect })}, but ${subject} ${claim}${detail}`;
}

/**
 * Whether the parameter's matches may match part of the argument against a
 * function type, which verify assumes the argument keeps: then no integer
 * or tuple is an argument of the function, and none is an example of what
 * it does (`(h: type{(:int)<succeeds> => :int}, n: int)` is not called as
 * `f[(0, 0)]`). Read from the code the matches can name, through the
 * program's definitions (a type may be named): an over-approximation, which
 * costs only an example.
 */
function mayTakeFunctionType(program: Expression, lambda: Lambda): boolean {
  const defined = new Map<string, Expression[]>();
  const collect = (node: Expression): void => {
    if (node.kind === "equal" && node.left.kind === "variable") {
      defined.set(node.left.name, [...(defined.get(node.left.name) ?? []), node.right]);
    }
    for (const part of subexpressions(node)) collect(part);
  };
  collect(program);
  const seen = new Set<string>();
  const reaches = (expression: Expression): boolean =>
    holdsContract(expression) ||
    [...freeVariables(expression)].some((name) => {
      if (seen.has(name)) return false;
      seen.add(name);
      return (defined.get(name) ?? []).some(reaches);
    });
  const { matches } = bodySpine(lambda.body, lambda.declared?.domain ?? 0);
  return matches.some(reaches);
}

/**
 * What the parameter says of every argument the function takes: the parts
 * its matches check with `int` (`x = int[x']`, from `x: int`), and the
 * length of its tuple pattern.
 */
function parameterFacts(lambda: Lambda): ParameterFacts {
  // Each part of the pattern as a world names it: by the source's name, or by its place.
  const shown = new Map<string, string>();
  const visit = (pattern: Pattern, place: string): void => {
    if (pattern.kind === "tuple") {
      pattern.items.forEach((item, index) => visit(item, `${place}.${index}`));
    } else {
      shown.set(pattern.name, partName(pattern.name) ?? place);
    }
  };
  visit(lambda.parameter, "argument");
  const integers = new Set<string>();
  const { matches } = bodySpine(lambda.body, lambda.declared?.domain ?? 0);
  for (const match of matches) {
    const check = match.kind === "equal" ? match.right : match;
    if (
      check.kind === "apply" &&
      check.typeCheck === true &&
      check.callee.kind === "builtin" &&
      check.callee.name === "int" &&
      check.argument.kind === "variable"
    ) {
      const name = shown.get(check.argument.name);
      if (name !== undefined) integers.add(name);
    }
  }
  const { parameter } = lambda;
  return { integers, length: parameter.kind === "tuple" ? parameter.items.length : null };
}

/** Why a world waits, in the machine's words. */
function waits(world: WorldOutcome): string {
  // A diagnostic names skolems plainly, as the path condition beside it does.
  return readerText(
    world.waiting.map((work) => work.message).join(" ") || (world.diagnostic ?? ""),
  );
}

function distinct(ranges: readonly (SourceRange | null)[]): SourceRange[] {
  const found = new Map<string, SourceRange>();
  for (const range of ranges) {
    if (range !== null) found.set(`${range.start}:${range.end}`, range);
  }
  return [...found.values()];
}

/** Every function term with a declared count effect, in source order. */
export function declaredFunctions(program: Expression): Lambda[] {
  const found: Lambda[] = [];
  const visit = (node: Expression): void => {
    if (node.kind === "lambda" && node.declared?.effect !== undefined) found.push(node);
    for (const part of subexpressions(node)) visit(part);
  };
  visit(program);
  return found;
}
