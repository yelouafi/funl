/*
 * Verify as a mode of the machine (docs/verify.md): the program runs
 * on the real machine, and each function with a count effect (every function
 * term the parser reads: none written is <succeeds>) is also run, where it is made, on a skolem argument, splitting into worlds
 * where the body asks something of it. This module starts that run and
 * reads its worlds as verdicts.
 *
 * Every verdict the product shows comes from here (src/verdicts.ts): a
 * function this run cannot decide is inconclusive, as a verify block that does
 * not reduce is rejected in the authors' design. The analysis (src/infer.ts)
 * is a separate tool and feeds no verdict; src/verify.table.test.ts compares
 * the two.
 */
import {
  bodySpine,
  countFindingText,
  freeVariables,
  parameterPattern,
  subexpressions,
  unreachable,
} from "./ast.ts";
import type { CheckEffect, Expression, Pattern } from "./ast.ts";
import { holdsContract } from "./declaration.ts";
import { DEFAULT_VERIFY_LIMITS, Machine } from "./machine.ts";
import type { AbandonCause, VerifyLimits } from "./machine.state.ts";
import type { Unclean, Verification, WorldOutcome } from "./verify.worlds.ts";
import type { Lambda } from "./runtime.ts";
import type { SourceRange } from "./source.ts";
import { EXAMPLE_STEPS, exampleSearch, noExamples } from "./verify.examples.ts";
import type { ExampleSearch, Shown } from "./verify.examples.ts";
import { minimalCondition, partName, readerText } from "./world.ts";
import type { ParameterFacts } from "./world.ts";

/**
 * proved: every world is clean and keeps the effect, and every function
 * whose declaration a world took at a call is proved too (docs/verify.md,
 * "What "proved" claims"). violated: some world breaks it. stuck: none
 * breaks it, but a run was found that cannot finish. inconclusive: a
 * budget ran out, the body does something verify does not model, a world
 * is not clean, or a finding of one that is not clean has no run to show
 * it; never a guess.
 */
export type Verdict = "proved" | "violated" | "stuck" | "inconclusive";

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
  /**
   * The body cannot finish, with what it waits on: an unknown no binding
   * supplies, or a check inside it with the wrong count, which is stuck.
   */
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
    case "stuck":
      return "may get stuck";
  }
}

export interface Finding {
  readonly kind: "violation" | "stuck";
  readonly problem: Problem;
  /** How the finding is shown: "declared <succeeds>, but this function may fail". */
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
 * mode), and `inconclusiveText` words it.
 */
export type InconclusiveReason =
  /**
   * The run's step budget cut the run. A cut run proves nothing, of any
   * function (see `report`).
   */
  | { readonly kind: "run-cut" }
  /**
   * The run created no closure of the function: its definition is evaluated
   * only inside another function's verification, where nothing is verified
   * (as the authors'), or the run never reached it.
   */
  | { readonly kind: "no-closure" }
  /** The run calls it before its captures are known values (noteEarlyCall in src/machine.ts), a backstop of "open-capture". */
  | { readonly kind: "early-call" }
  /**
   * The run made a closure of it whose verification never started: too deep
   * in nested searches, or in a branch that ended first (Machine.neverVerified).
   */
  | { readonly kind: "never-verified" }
  /** A world that keeps the effect is not clean (WorldOutcome.unclean), so it proves nothing. */
  | { readonly kind: "waited" }
  | { readonly kind: "open-capture" }
  | { readonly kind: "open-results" }
  /**
   * A finding shown only by worlds that are not clean, and no run was
   * found to show it: such a world need not be a run (docs/verify.md,
   * "Clean worlds").
   */
  | {
      readonly kind: "unconfirmed";
      readonly problem: Problem;
      readonly unclean: readonly Unclean[];
    }
  /** A world took a call by a declaration that no verification establishes: its function is not proved. */
  | { readonly kind: "unverified-callee" }
  /** A world took a call by the declaration of a function whose results may hold unknowns. */
  | { readonly kind: "open-callee-results" }
  /** A world took the result of a function argument, or of a type in it, for a known value (trustsOpenResult). */
  | { readonly kind: "open-argument-result" }
  /** Verify gave up on a world: a budget of the verification, or a step it does not model. */
  | { readonly kind: "abandoned"; readonly cause: AbandonCause; readonly message: string }
  /** A call taken by its declaration waits, which says nothing of the run (stuckBy). */
  | {
      readonly kind: "declaration-waits";
      readonly message: string;
      /** Every call that waits is a call to an unknown type, not one taken by declaration. */
      readonly typeCall: boolean;
    }
  /** The body waits to bind an unknown the parameter's type made, which only verify's check forbids (WorldOutcome.bindsAcrossCheck). */
  | { readonly kind: "binds-across-check" }
  /** The check ended with no result while a parameter's match never finishes (heldEnding). */
  | { readonly kind: "held-ending" };

export function inconclusiveText(reason: InconclusiveReason): string {
  switch (reason.kind) {
    case "run-cut":
      return "The run's step budget ended it: a run that is cut proves nothing.";
    case "no-closure":
      return "The run created no closure of this function.";
    case "never-verified":
      return "The run made a closure of it that was never verified (its branch ended first, or searches nested too deep there), and nothing is known of that closure.";
    case "waited":
      return "Part of its verification waited before going on, and verify proves only functions whose verification never waits.";
    case "open-capture":
      return "It captures something still unknown when it is made (defined later, or a function defined after it), and verify proves only functions whose captures are known by then.";
    case "open-results":
      return "A result may hold an unknown, and verify proves only functions whose results are known values.";
    case "unconfirmed":
      return `It ${claimText(reason.problem)}, but only where ${reason.unclean.map(uncleanText).join(" and ")}, and no run was found that shows it.`;
    case "early-call":
      return "It captures an unknown that is bound later, if at all: the run calls it before then, and that call may bind the unknown itself.";
    case "unverified-callee":
      return "It takes a call by a declaration that no verification establishes.";
    case "open-callee-results":
      return "It takes a call by the declaration of a function whose results may hold unknowns.";
    case "open-argument-result":
      return "It takes for a known value the result of a function argument that may be a tuple or a function, which may hold unknowns: its function type allows one, or it is known only to be a type.";
    case "abandoned":
      return reason.message;
    case "declaration-waits":
      return reason.typeCall
        ? `A call to an unknown type, which verify does not run, waits: ${reason.message}`
        : `A call taken by its declaration waits: ${reason.message}`;
    case "held-ending":
      return "Its parameter's match never finishes on some argument, and how such a call then ends cannot be read from the verification.";
    case "binds-across-check":
      return "Its body binds an unknown that its parameter's type made. Verify runs the body inside a check, which cannot bind it, so it cannot follow such a call.";
  }
}

/** Where a world that is not clean went its own way, completing "only where …". */
function uncleanText(condition: Unclean): string {
  switch (condition) {
    case "waited":
      return "its verification waited";
    case "open-capture":
      return "its captures were still unknown";
    case "open-results":
      return "a result held an unknown";
  }
}

/** Whether more budget could still give a verdict: the run's own ran out, or a verification's. */
export function isBudget(reason: InconclusiveReason): boolean {
  return reason.kind === "run-cut" || (reason.kind === "abandoned" && reason.cause === "budget");
}

export interface FunctionReport {
  readonly lambda: Lambda;
  readonly verdict: Verdict;
  readonly findings: readonly Finding[];
  /** Why the verdict is not definite, when a world was abandoned or never ended. */
  readonly inconclusive: readonly InconclusiveReason[];
  /**
   * What does not count against the effect but is worth saying: a choice
   * made by the parameter's matches.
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
   * showing next to this one. "Proved" needs each to be proved, but for a
   * function type, which the argument is assumed to keep: a function
   * matched against it that breaks it is reported itself. A finding stays
   * relative to a broken one (`restsOn`).
   * "assumed" for a function type no value was matched against: nothing is
   * verified of it, the argument is assumed to keep it.
   */
  readonly reliedOn: readonly { readonly callee: Lambda; readonly verdict: Verdict | "assumed" }[];
  /**
   * Whether every result is a known value. One that holds an unknown (as
   * `exists y { y }`) is not clean, so the function is not proved, and a
   * caller cannot take the call by its declaration: that gives it a known
   * result.
   */
  readonly knownResults: boolean;
}

export interface VerifyReport {
  /** One report per function term with a declared count effect, in source order. */
  readonly functions: readonly FunctionReport[];
  /**
   * The run's step budget ended it before the program did. Every function
   * is then inconclusive ("run-cut"): a cut run proves nothing.
   */
  readonly cut: boolean;
  of(lambda: Expression): FunctionReport | undefined;
}

export interface VerifyOptions {
  /** Machine steps for the whole run, the program's own included. */
  readonly steps?: number;
  readonly limits?: VerifyLimits;
  /**
   * Machine steps for each run of the search for an example of a finding
   * whose world gave no witness (src/verify.examples.ts); 0 for no search.
   */
  readonly exampleSteps?: number;
}

/** Steps for a whole verifying run by default: several verifications' worth. */
export const VERIFY_RUN_STEPS = 100_000;

export function verify(program: Expression, options: VerifyOptions = {}): VerifyReport {
  const machine = verifyingMachine(program, options.limits);
  const cut = machine.run(options.steps ?? VERIFY_RUN_STEPS).status === "limited";
  const verifications = machine.verifications();
  const early = machine.calledEarly();
  const unverified = machine.neverVerified();
  const made = declaredFunctions(program).flatMap((lambda): Made[] => {
    const found = verifications.filter((verification) => verification.lambda === lambda);
    // A contract's wrapper stands for a function type: where the run matched
    // no function against the type, there is nothing to hold to it.
    return found.length === 0 && lambda.declared?.contract === true
      ? []
      : [
          {
            lambda,
            verifications: found,
            early: early.has(lambda),
            neverVerified: unverified.has(lambda),
          },
        ];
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
 * A machine in verify mode as `verify` runs it: also what the debugger
 * steps, so a verification seen there is the one a verdict was read from.
 */
export function verifyingMachine(
  program: Expression,
  limits: VerifyLimits = DEFAULT_VERIFY_LIMITS,
): Machine {
  return new Machine(program, { verify: limits });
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
   * bound, which that call did not, so they prove nothing of it. Mostly a
   * closure that is not clean ("open-capture") says it first; this also
   * covers a call made before the closure's verification started.
   */
  readonly early: boolean;
  /** The run made a closure of it whose verification never started (Machine.neverVerified). */
  readonly neverVerified: boolean;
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
  baseless(callee: Lambda, caller: Lambda): InconclusiveReason | null;
  /**
   * Whether `callee` is reported broken (violated or stuck), so a world of
   * `caller` that relied on it shows nothing is proved: what it finds
   * stands relative to the callee, but it is no evidence for "proved".
   */
  broken(callee: Lambda, caller: Lambda): boolean;
  /** The callee's own verdict; "assumed" for a function type nothing was matched against. */
  verdictOf(callee: Lambda): Verdict | "assumed";
  /** The functions the callee's own worlds relied on (FunctionReport.relies). */
  reliesOf(callee: Lambda): readonly Lambda[];
}

/** Before any report exists: every callee is taken to keep its declaration. */
const optimistic: Standing = {
  baseless: () => null,
  broken: () => false,
  verdictOf: () => "proved",
  reliesOf: () => [],
};

/**
 * Every function a verdict rests on: those its worlds relied on (`direct`),
 * and those these rely on in turn, each once, the direct ones first. A
 * callee's verdict is itself relative to its callees, so a verdict that
 * rests on it rests on them too: with `t` stuck and `u` relying on `t`, a
 * finding of a function through `u` stands relative to `t`. `through` is
 * the direct callee that leads to it (itself, for a direct one).
 * Recursion makes cycles, and each function is visited once.
 */
export function restsOn(
  direct: readonly Lambda[],
  reliesOf: (callee: Lambda) => readonly Lambda[],
): { readonly callee: Lambda; readonly through: Lambda }[] {
  const found = new Map<Lambda, Lambda>();
  const pending: { readonly callee: Lambda; readonly through: Lambda }[] = direct.map((callee) => ({
    callee,
    through: callee,
  }));
  // A queue, so a function reached both ways is listed as the direct one it is.
  for (let at = 0; at < pending.length; at++) {
    const next = pending[at];
    if (next === undefined || found.has(next.callee)) continue;
    found.set(next.callee, next.through);
    for (const callee of reliesOf(next.callee)) pending.push({ callee, through: next.through });
  }
  return [...found].map(([callee, through]) => ({ callee, through }));
}

/**
 * A world that took a call by a declaration holds only as far as the
 * declaration does. A callee that breaks its declaration is reported itself,
 * and what the caller's world found against the effect stands relative to
 * it; but the world is no evidence that the caller keeps its effect, so the
 * caller is not proved (`Standing.broken`). Where nothing is reported of the
 * callee, because its own verdict is inconclusive, or its results may hold
 * unknowns (which its count effect does not forbid, and the caller's world
 * took for known), the world rests on nothing: it shows neither that the
 * caller keeps its effect nor that it breaks it, and the caller's verdict is
 * inconclusive as far as it depends on that world. So a function is proved
 * only through callees proved by the same claim (docs/verify.md, "What
 * "proved" claims"). Two exceptions: the function's own recursive calls,
 * taken by induction, and a function type, which the argument is assumed to
 * keep (proviso 1).
 *
 * Repeated until stable, since that makes more verdicts inconclusive. Worlds are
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
        return relied.verdict === "inconclusive" && callee !== caller
          ? { kind: "unverified-callee" }
          : null;
      },
      broken: (callee, caller) => {
        const relied = known.find((found) => found.lambda === callee);
        // A function type is the argument's to keep (proviso 1): a function
        // matched against it that breaks it is reported itself. And its own
        // recursive calls a function takes by induction.
        return (
          relied !== undefined &&
          callee !== caller &&
          callee.declared?.contract !== true &&
          (relied.verdict === "violated" || relied.verdict === "stuck")
        );
      },
      verdictOf: (callee) => {
        const relied = known.find((found) => found.lambda === callee);
        if (relied !== undefined) return relied.verdict;
        return callee.declared?.contract === true ? "assumed" : "inconclusive";
      },
      reliesOf: (callee) => known.find((found) => found.lambda === callee)?.relies ?? [],
    };
    const next = made.map((function_) => report(function_, run, standing));
    const stable = next.every((found, index) => found.verdict === known[index]?.verdict);
    reports = next;
    if (stable) return reports;
  }
}

/**
 * Why a stuck world is stuck. "declaration": a call taken by its
 * declaration waits, or its range does, wherever that is (a parameter's
 * type that declares its effect and range is such a call). The step taken
 * for such a call is not the body's: it waits for the parameter's matches
 * and wherever a body may wait to fork, while the body itself starts at
 * once and may fail the run or not wait at all. So the run may be stuck,
 * fail or go on, and the world says nothing. It is asked first: a world
 * that says nothing is neither a finding nor a note, whatever else waits.
 * "matches": a parameter's match still waits, and all that waits is the
 * run's own work (a type with no declaration to take it by is run inline).
 * "run": the matches are done, and the body is stuck as a run on such an
 * argument would be.
 */
export function stuckBy(world: WorldOutcome): "matches" | "declaration" | "run" {
  if (world.waiting.some((work) => work.declared)) return "declaration";
  return world.matched ? "run" : "matches";
}

/**
 * How a world is read whose check has ended while a parameter's match is
 * not done: stuck with the check held (checkHeld), or failed by the check
 * itself (a `check<decides>` or `<fails>` with no result fails the world at
 * once). No match rejected the argument, so the world is a call. But its
 * check is not the run's, which has none, and the check changes how such a
 * run ends: the body's choices run freely inside it where a pending match
 * holds them back in a call, a failure after a fork is not tried ahead
 * across it, and it may not bind what the matches made. So only one ending
 * is read from such a world:
 *
 * - "stuck": the body counted results. Each waits on the matches in a run,
 *   whatever else the run does, and the matches never finish: stuck.
 * - "inconclusive": the body gave no result. The verification
 *   does not say how a call then ends (`t(n) := if (n >= 0) then { (1 |
 *   2) } else { 0 }`, `f(x: t)<decides> := (fail | fail)`: the world
 *   fails, and `f[()]` is stuck before the body's choice).
 *
 * Null for any other world.
 */
export function heldEnding(world: WorldOutcome): "stuck" | "inconclusive" | null {
  if (world.matched || world.check === null) return null;
  const held = world.status === "stuck" && world.checkHeld;
  const failedByCheck = world.status === "failed" && world.failedIn === "check";
  if (!held && !failedByCheck) return null;
  return held && world.check.finished && world.check.results > 0 ? "stuck" : "inconclusive";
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
      verdict: "inconclusive",
      findings: [],
      inconclusive: [{ kind: "run-cut" }],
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
  // What "every call does" would rest on: each callee, and theirs in turn.
  const conditional = restsOn(relies, (callee) => standing.reliesOf(callee)).some(({ callee }) => {
    const verdict = standing.verdictOf(callee);
    return verdict !== "proved" && verdict !== "assumed";
  });
  const inconclusive = [...reading.inconclusive];
  const findings = evidenceIn(effect, reading, mayClaimEvery(reading, conditional)).flatMap(
    (evidence) => {
      const found = finding(evidence, subject, run.examples);
      if (found === null) return [];
      // A world that is not clean need not be a run: only a run shows
      // what it found ("stuck" always comes from one, since it waits).
      const unclean = uncleanEvidence(evidence);
      if (unclean.length > 0 && found.witness === null) {
        inconclusive.push({ kind: "unconfirmed", problem: found.problem, unclean });
        return [];
      }
      return [found];
    },
  );
  return {
    lambda,
    verdict: verdictOf(findings, inconclusive),
    findings,
    inconclusive,
    notes: reading.notes,
    worlds,
    relies,
    reliedOn,
    knownResults: !worlds.some((world) => world.check?.open === true),
  };
}

function verdictOf(
  findings: readonly Finding[],
  inconclusive: readonly InconclusiveReason[],
): Verdict {
  if (findings.some((finding) => finding.kind === "violation")) return "violated";
  if (findings.length > 0) return "stuck";
  return inconclusive.length > 0 ? "inconclusive" : "proved";
}

/** A function's worlds, sorted by what each says of it. */
interface Reading {
  /** Worlds that are calls with a counted body. */
  readonly calls: readonly WorldOutcome[];
  /** Those among the calls with a count the effect does not allow. */
  readonly miscounted: readonly WorldOutcome[];
  /**
   * Calls stuck as a run on such an argument would be, a check with the
   * wrong count inside the body or the matches among them.
   */
  readonly stuck: readonly WorldOutcome[];
  readonly inconclusive: readonly InconclusiveReason[];
  readonly notes: readonly string[];
}

const MATCHES_CHOOSE_NOTE =
  "The parameter's matches make a choice: the effect is checked for each alternative, so a call gives the body's results once per alternative.";

function readWorlds(made: Made, worlds: readonly WorldOutcome[], standing: Standing): Reading {
  const calls: WorldOutcome[] = [];
  const miscounted: WorldOutcome[] = [];
  const stuck: WorldOutcome[] = [];
  // One reason is listed once, however many worlds give it.
  const inconclusive = new Map<string, InconclusiveReason>();
  const inconclusiveFor = (reason: InconclusiveReason): void => {
    inconclusive.set(inconclusiveText(reason), reason);
  };
  const notes = new Set<string>();
  // A parameter's type is run where the call is, like a callee with no
  // declaration that verify runs inline: a run on an argument the matches
  // get stuck on is stuck in the call, so the world is the function's, as
  // the authors read it (their `u ⇝ at` is inside the `verify` block). A
  // type that declares its effect and range is taken by its declaration and
  // answers for itself instead (stuckBy says "declaration").
  // Where the check ended meanwhile, only results that wait on the matches
  // are read from the world (heldEnding).
  const matchesStuck = (world: WorldOutcome): void => {
    if (heldEnding(world) === "inconclusive") inconclusiveFor({ kind: "held-ending" });
    else stuck.push(world);
  };
  // A closure made and never verified is not "no closure": that reason is
  // given below instead.
  if (made.verifications.length === 0 && !made.neverVerified) {
    inconclusiveFor({ kind: "no-closure" });
  }
  // No world is the early call's: a world holds the unknown rigid and waits
  // for the program to bind it, where that call may bind it itself. So the
  // worlds neither add up to "proved" nor show what the function does (a
  // world stuck on the unknown is a call that went on), and none is read.
  // Kept beside "open-capture", which says the same of a closure whose
  // captures were unknown as its verification started, and is shown instead
  // where both hold: this one also catches a call made before that start.
  const openCapture = worlds.some((world) => world.unclean.includes("open-capture"));
  if (made.early && !openCapture) inconclusiveFor({ kind: "early-call" });
  // A closure the run made but never verified may be one no other closure's
  // worlds describe: its captures differ, and the run may have called it
  // (docs/verify.md, "Which functions are verified").
  if (made.neverVerified) inconclusiveFor({ kind: "never-verified" });
  // Asked of every world, a discharged one too: a closure whose captures
  // were unknown as it was made proves nothing, whatever its worlds did.
  if (openCapture) inconclusiveFor({ kind: "open-capture" });
  // A world that is not clean is no evidence of a proof: it may hang on an
  // order of work that a run need not take, or on captures or results that
  // a run sees otherwise. What it finds against the effect stands only
  // with a run that shows it (`report`).
  // And a world that took the declaration of a broken callee is no
  // evidence either: the callee need not behave as declared (docs/verify.md,
  // "What "proved" claims"), though what the world finds stands relative to it.
  const unclean = (world: WorldOutcome): void => {
    for (const condition of world.unclean) inconclusiveFor({ kind: condition });
    if (world.relies.some((callee) => standing.broken(callee, made.lambda))) {
      inconclusiveFor({ kind: "unverified-callee" });
    }
  };

  for (const world of made.early ? [] : worlds) {
    const baseless = world.relies.flatMap((callee) => standing.baseless(callee, made.lambda) ?? []);
    if (baseless.length > 0) {
      // Whatever this world found, or was discharged for, rests on a callee
      // that is not as the world took it.
      for (const reason of baseless) inconclusiveFor(reason);
      continue;
    }
    // The world ran without a binding every call makes: the wait is the
    // verification's own layout, and whatever came of it (stuck, a count,
    // a check) is not known to be a call's. Discharged or abandoned
    // worlds say what they say all the same.
    if (world.bindsAcrossCheck && world.status !== "pruned") {
      inconclusiveFor({ kind: "binds-across-check" });
      continue;
    }
    if (world.trustsOpenResult) inconclusiveFor({ kind: "open-argument-result" });
    switch (world.status) {
      case "pruned":
        // A discharged world stands for no argument; an abandoned one for
        // unknown ones. A world discharged after a wait is not shown to
        // stand for none: the wait may be on a skolem where a value goes on
        // (a range "stuck for good" on `+` of a tuple skolem).
        if (world.dropped === "discharged") unclean(world);
        else {
          inconclusiveFor({
            kind: "abandoned",
            cause: world.abandonedFor ?? "unmodelled",
            message: readerText(world.diagnostic ?? "A world was dropped."),
          });
        }
        break;
      case "running":
        // Only a cut run leaves a world running, and `report` reads none of those.
        inconclusiveFor({ kind: "run-cut" });
        break;
      case "stuck":
        switch (stuckBy(world)) {
          case "matches":
            matchesStuck(world);
            break;
          case "declaration":
            inconclusiveFor({
              kind: "declaration-waits",
              message: waits(world),
              typeCall: world.waiting.every((work) => !work.declared || work.typeCall),
            });
            break;
          case "run":
            stuck.push(world);
            break;
        }
        break;
      case "error":
        // Only the function's own check ends a world with an error, on a
        // count its effect does not allow (checkInto in src/machine.ts: a
        // check of the body's own is stuck instead). The machine holds it
        // back until the matches are done, so a world that ends with it is
        // a call, and its check finished counting.
        calls.push(world);
        miscounted.push(world);
        break;
      case "succeeded":
      case "failed":
        // Failing in the parameter's matches is not a call; past them, the
        // check passed. A check that failed the world before the matches
        // were done says nothing of a call (heldEnding).
        if (heldEnding(world) === "inconclusive") inconclusiveFor({ kind: "held-ending" });
        else {
          if (world.check?.finished === true) calls.push(world);
          // A world the matches failed is not a call only if it is clean: a
          // match that waited and then failed may be stuck in a run.
          unclean(world);
        }
        break;
      default:
        unreachable(world.status);
    }
  }
  if (worlds.some((world) => world.forked)) notes.add(MATCHES_CHOOSE_NOTE);
  return {
    calls,
    miscounted,
    stuck,
    inconclusive: [...inconclusive.values()],
    notes: [...notes],
  };
}

/**
 * Whether a finding may say "every call does". "fails" and "succeeds" claim
 * that of every call, so they need every world's count, from clean worlds,
 * and every world discharged to be no run at all.
 *
 * A world relative to a callee that does not keep its declaration speaks
 * only of the runs where the callee behaves as declared, and a world its
 * range discharged may be a real run (`g(n: int)<succeeds>: (r => { n
 * > 0; r }) := n` returns on no n <= 0, as declared; it does in a run).
 * The function itself is such a callee where it calls itself: a recursive
 * call is taken by induction, which holds only of a function that keeps
 * its declaration. One with a finding does not, so its own range may have
 * discharged a real run, and no finding of it is definite.
 * The verdict asked is the one of the round before, as for any callee. A
 * function type is the argument's to keep.
 *
 * A callee speaks the same way of its own callees: with
 * `u(n: int)<succeeds>: (r => { n > 0; r }) := g[n]`, u's worlds rest on
 * that `g`, and u returns on n <= 0 as `g` does. So `conditional` asks
 * every function the worlds rest on, through their callees (`restsOn`),
 * and one that does not keep its declaration anywhere down there takes
 * "every" away.
 */
function mayClaimEvery(
  reading: Reading,
  conditional: boolean,
): (wrong: readonly WorldOutcome[]) => boolean {
  return (wrong) =>
    !conditional &&
    reading.inconclusive.length === 0 &&
    reading.stuck.length === 0 &&
    reading.calls.every((world) => world.unclean.length === 0) &&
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

/**
 * Why a finding needs a run to show it: every world that shows it is not
 * clean, each condition once, in order. Empty where a clean world shows
 * it, which stands as a "may" without one.
 */
function uncleanEvidence({ shown }: Evidence): Unclean[] {
  if (shown.some((world) => world.unclean.length === 0)) return [];
  const found = new Set(shown.flatMap((world) => world.unclean));
  return (["waited", "open-capture", "open-results"] as const).filter((condition) =>
    found.has(condition),
  );
}

/** The problems the worlds show against the effect, each with its worlds; those with none are dropped later. */
function evidenceIn(
  effect: CheckEffect,
  { miscounted, stuck }: Reading,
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
    // Any count: only a stuck run is a finding (a broken check inside is one).
    case "iterates":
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
  if (effect === "succeeds" || effect === "decides") {
    const several = miscounted.filter((world) => results(world) > 1);
    found.push({
      kind: "violation",
      problem: { kind: "several" },
      shown: several,
      culprits: several.flatMap((world) => world.check?.successes ?? []),
      shows: counts((count) => count > 1),
    });
  }
  for (const detail of new Set(stuck.map(waits))) {
    const shown = stuck.filter((world) => waits(world) === detail);
    found.push({
      kind: "stuck",
      problem: { kind: "stuck", detail },
      shown,
      culprits: shown.flatMap((world) => world.waiting.map((work) => work.source)),
      // A call is an example of where it is stuck, not of any other place
      // the function may get stuck in: the run waits where a world does.
      shows: (run) =>
        run.kind === "stuck" &&
        run.at.some((at) =>
          shown.some((world) => world.waiting.some((work) => sameRange(work.source, at))),
        ),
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

/**
 * "declared <decides>, but this function may give several results", or
 * with a detail after a colon; for a function with no effect written,
 * "a function with no effect is <succeeds>, but this one may fail (no
 * example found)" (countFindingText).
 */
function findingMessage(
  lambda: Lambda,
  effect: CheckEffect,
  problem: Problem,
  confirmed: boolean,
): string {
  const claim = `${claimText(problem)}${confirmed ? "" : " (no example found)"}`;
  const detail = problem.kind === "stuck" ? `: ${problem.detail}` : "";
  return countFindingText(lambda.declared ?? { effect, domain: 0 }, `${claim}${detail}`);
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
  // A tuple parameter's parts are split by its MTup equations.
  const parameter = parameterPattern(lambda);
  visit(parameter, "argument");
  const integers = new Set<string>();
  const chars = new Set<string>();
  const types = new Set<string>();
  const { matches } = bodySpine(lambda.body, lambda.declared?.domain ?? 0);
  for (const match of matches) {
    const check = match.kind === "equal" ? match.right : match;
    if (
      check.kind === "apply" &&
      check.typeCheck === true &&
      check.callee.kind === "builtin" &&
      (check.callee.name === "int" ||
        check.callee.name === "char" ||
        check.callee.name === "type") &&
      check.argument.kind === "variable"
    ) {
      const name = shown.get(check.argument.name);
      const annotated =
        check.callee.name === "int" ? integers : check.callee.name === "char" ? chars : types;
      if (name !== undefined) annotated.add(name);
    }
  }
  return {
    integers,
    chars,
    types,
    length: parameter.kind === "tuple" ? parameter.items.length : null,
  };
}

/** Why a world waits, in the machine's words. */
function waits(world: WorldOutcome): string {
  // A diagnostic names skolems plainly, as the path condition beside it does.
  return readerText(
    world.waiting.map((work) => work.message).join(" ") || (world.diagnostic ?? ""),
  );
}

function sameRange(left: SourceRange | null, right: SourceRange | null): boolean {
  return left === null || right === null
    ? left === right
    : left.start === right.start && left.end === right.end;
}

function distinct(ranges: readonly (SourceRange | null)[]): SourceRange[] {
  const found = new Map<string, SourceRange>();
  for (const range of ranges) {
    if (range !== null) found.set(`${range.start}:${range.end}`, range);
  }
  return [...found.values()];
}

/**
 * Every function term with a count effect, in source order: every one the
 * parser reads, since a function with none written is <succeeds>. Only a
 * term built by hand without `declared` (a type's predicate) is left out.
 */
export function declaredFunctions(program: Expression): Lambda[] {
  const found: Lambda[] = [];
  const visit = (node: Expression): void => {
    if (node.kind === "lambda" && node.declared?.effect !== undefined) found.push(node);
    for (const part of subexpressions(node)) visit(part);
  };
  visit(program);
  return found;
}
