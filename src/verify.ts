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
import { bodySpine, effectsText, subexpressions, unreachable } from "./ast.ts";
import type { Expression, Pattern } from "./ast.ts";
import { infer } from "./infer.ts";
import type { Inference, Summary } from "./infer.ts";
import { DEFAULT_VERIFY_LIMITS, Machine } from "./machine.ts";
import type { VerifyLimits } from "./machine.ts";
import type { Verification, WorldOutcome } from "./verify.worlds.ts";
import type { Lambda } from "./runtime.ts";
import type { SourceRange } from "./source.ts";
import { EXAMPLE_STEPS, exampleSearch, noExamples } from "./verify.examples.ts";
import type { ExampleSearch, Shown } from "./verify.examples.ts";
import { everyKind, minimalCondition, partName, unmarked } from "./world.ts";
import type { Kind, ParameterFacts } from "./world.ts";

/**
 * proved: every world keeps the effect, given the declared effects and
 * ranges of the functions it treats as opaque, with captures as the program
 * finally binds them; and the run calls the function only once they are so
 * bound (proviso 2, EARLY_CALL_REASON). violated: some world breaks it.
 * stuck: none breaks it, but some world cannot finish. unknown: a budget ran
 * out, the body does something verify does not model, or the run calls the
 * function while a capture is still unknown; never a guess.
 */
export type Verdict = "proved" | "violated" | "stuck" | "unknown";

export interface Finding {
  readonly kind: "violation" | "stuck";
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
  // A run cut by its budget may not have reached a function it would make.
  const cut = machine.run(options.steps ?? VERIFY_RUN_STEPS).status === "limited";
  const verifications = machine.verifications();
  const early = machine.calledEarly();
  const made = declaredFunctions(program).flatMap((lambda) => {
    const found = verifications.filter((verification) => verification.lambda === lambda);
    // A contract's wrapper stands for a function type: where the run matched
    // no function against the type, there is nothing to hold to it.
    return found.length === 0 && lambda.declared?.contract === true
      ? []
      : [{ lambda, verifications: found, cut, early: early.has(lambda) }];
  });
  const exampleSteps = options.exampleSteps ?? EXAMPLE_STEPS;
  const examples: ExampleSearch =
    exampleSteps > 0 ? exampleSearch(program, exampleSteps) : noExamples;
  const functions = relative(made, examples);
  return {
    functions,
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
  /** The run's step budget ended it: a function with no verification may only not have been reached. */
  readonly cut: boolean;
  /**
   * The run called the function while something it captures was still
   * unknown (Machine.calledEarly): its worlds saw the captures as finally
   * bound, which that call did not, so they prove nothing of it.
   */
  readonly early: boolean;
}

/** What a report needs of the reports of the functions its worlds relied on. */
interface Standing {
  /** Why a world of `caller` that relied on `callee` rests on nothing; null when it stands. */
  baseless(callee: Lambda, caller: Lambda): string | null;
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
function relative(made: readonly Made[], examples: ExampleSearch): FunctionReport[] {
  let reports = made.map((function_) => report(function_, optimistic, examples));
  for (;;) {
    const known = reports;
    const standing: Standing = {
      baseless: (callee, caller) => {
        const relied = known.find((found) => found.lambda === callee);
        // A function type no value was matched against: the argument is assumed to keep it.
        if (relied === undefined) return callee.declared?.contract === true ? null : unverified;
        if (!relied.knownResults) return openResults;
        // Its own recursive calls it takes by induction, whatever else is unknown of it.
        return relied.verdict === "unknown" && callee !== caller ? unverified : null;
      },
      verdictOf: (callee) => {
        const relied = known.find((found) => found.lambda === callee);
        if (relied !== undefined) return relied.verdict;
        return callee.declared?.contract === true ? "assumed" : "unknown";
      },
    };
    const next = made.map((function_) => report(function_, standing, examples));
    const stable = next.every((found, index) => found.verdict === known[index]?.verdict);
    reports = next;
    if (stable) return reports;
  }
}

/**
 * The unknown reason of a function the program's run made no closure of: one
 * made only inside another function's body, where nothing is verified (as
 * the authors'), or one the run never reached.
 */
export const NO_CLOSURE_REASON = "The run made no closure of this function.";

/** The unknown reason of a world still running when the whole run's steps ended. */
export const RUN_BUDGET_REASON = "The run's step budget ended before the verification did.";

/**
 * The unknown reason of a function the run calls before its captures are
 * known values (proviso 2: see noteEarlyCall in src/machine.ts).
 */
export const EARLY_CALL_REASON =
  "It captures an unknown that is bound later, if at all: the run calls it before then, and that call may bind the unknown itself.";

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

function report(
  { lambda, verifications, cut, early }: Made,
  standing: Standing,
  examples: ExampleSearch,
): FunctionReport {
  const effect = lambda.declared?.effect;
  if (effect === undefined) throw new Error("Only a function with a count effect is verified.");
  const subject = lambda.declared?.contract === true ? "a function of this type" : "this function";
  const declared = `declared ${effectsText({ effect })}, but ${subject}`;
  const worlds = verifications.flatMap((verification) => verification.worlds);
  const unknown = new Set<string>();
  if (verifications.length === 0) unknown.add(cut ? RUN_BUDGET_REASON : NO_CLOSURE_REASON);
  // No world is the early call's: a world holds the unknown rigid and waits
  // for the program to bind it, where that call may bind it itself. So the
  // worlds neither add up to "proved" nor show what the function does (a
  // world stuck on the unknown is a call that went on), and none is read.
  if (early) unknown.add(EARLY_CALL_REASON);

  // Worlds that are calls with a counted body, and those among them with a wrong count.
  const calls: WorldOutcome[] = [];
  const miscounted: WorldOutcome[] = [];
  const broken: WorldOutcome[] = [];
  const stuck: WorldOutcome[] = [];
  const notes = new Set<string>();
  for (const world of early ? [] : worlds) {
    const baseless = world.relies.flatMap((callee) => standing.baseless(callee, lambda) ?? []);
    if (baseless.length > 0) {
      // Whatever this world found, or was discharged for, rests on a callee
      // that is not as the world took it.
      for (const reason of baseless) unknown.add(reason);
      continue;
    }
    if (world.trustsOpenResult) {
      unknown.add(
        "It takes for a known value the result of a function argument whose type allows a tuple or a function, which may hold unknowns.",
      );
    }
    switch (world.status) {
      case "pruned":
        // A discharged world stands for no argument; an abandoned one for unknown ones.
        if (world.dropped !== "discharged") {
          unknown.add(unmarked(world.diagnostic ?? "A world was dropped."));
        }
        break;
      case "running":
        unknown.add(RUN_BUDGET_REASON);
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
  const relies = [...new Set(worlds.flatMap((world) => world.relies))];
  const reliedOn = relies.map((callee) => ({ callee, verdict: standing.verdictOf(callee) }));
  // An argument of a function type is assumed to keep it, which integers
  // and tuples do not: a run on one of those shows nothing of the function.
  const searchable = !relies.some((callee) => callee.declared?.contract === true);
  const parameter = parameterFacts(lambda);
  const findings: Finding[] = [];
  /**
   * One finding, from the worlds that show it. `problem.definite` is the
   * wording for "every call does", where that may be claimed; `shows` says
   * which concrete run is an example of it.
   */
  const add = (
    kind: Finding["kind"],
    problem: { readonly may: string; readonly definite?: string; readonly detail?: string },
    shown: readonly WorldOutcome[],
    culprits: readonly (SourceRange | null)[],
    shows: (run: Shown) => boolean,
  ): void => {
    // An example is a call the ordinary machine was seen to end this way,
    // never a path condition's word alone: a world's witness is run before
    // it is shown, and where none of them shows the finding, the grid is
    // searched. (A world that took a call by a declaration has no witness
    // at all: see `witnesses`.)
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
    if (first === undefined) return;
    const searched = confirmed === undefined && searchable ? examples.find(lambda, shows) : null;
    const witness = confirmed ?? searched;
    const says =
      witness === null ? `${problem.may} (no example found)` : (problem.definite ?? problem.may);
    findings.push({
      kind,
      message: `${declared} ${says}${problem.detail === undefined ? "" : `: ${problem.detail}`}`,
      culprits: distinct(culprits),
      assumptions: first.assumptions,
      condition:
        first.world === null ? first.assumptions : minimalCondition(first.world, parameter),
      witness,
      searched: searched !== null,
      unconfirmed: witness === null,
    });
  };
  // A world relative to a callee that does not keep its declaration speaks
  // only of the runs where the callee behaves as declared, and a world its
  // range discharged may be a real run (`g := (n: int)<succeeds>: (r => { n
  // > 0; r }) => n` returns on no n <= 0, as declared; it does in a run).
  // The function itself is such a callee where it calls itself: a recursive
  // call is taken by induction, which holds only of a function that keeps
  // its declaration. One with a finding does not, so its own range may have
  // discharged a real run, and no finding of it is definite (round 4, A′).
  // The verdict asked is the one of the round before, as for any callee. A
  // function type is the argument's to keep.
  const conditional = reliedOn.some(({ verdict }) => verdict !== "proved" && verdict !== "assumed");
  // "fails" and "succeeds" claim every call does; they need every world's
  // count, and every world discharged to be no run at all.
  const every = (wrong: readonly WorldOutcome[]): boolean =>
    !conditional &&
    unknown.size === 0 &&
    stuck.length === 0 &&
    broken.length === 0 &&
    wrong.length === calls.length;
  const results = (world: WorldOutcome): number => world.check?.results ?? 0;
  const none = miscounted.filter((world) => results(world) === 0);
  const several = miscounted.filter((world) => results(world) > 1);
  const some = miscounted.filter((world) => results(world) > 0);
  const counts = (allowed: (results: number) => boolean) => (run: Shown) =>
    run.kind === "count" && allowed(run.results);
  switch (effect) {
    case "succeeds":
      add(
        "violation",
        every(none) ? { may: "may fail", definite: "fails" } : { may: "may fail" },
        none,
        none.flatMap((world) => world.check?.failures ?? []),
        counts((found) => found === 0),
      );
      break;
    case "decides":
      break;
    case "fails":
      add(
        "violation",
        every(some) ? { may: "may succeed", definite: "succeeds" } : { may: "may succeed" },
        some,
        some.flatMap((world) => world.check?.successes ?? []),
        counts((found) => found > 0),
      );
      break;
    default:
      unreachable(effect);
  }
  if (effect !== "fails") {
    add(
      "violation",
      { may: "may give several results" },
      several,
      several.flatMap((world) => world.check?.successes ?? []),
      counts((found) => found > 1),
    );
  }
  const breaks = (world: WorldOutcome): string => unmarked(world.broken?.message ?? "");
  for (const message of new Set(broken.map(breaks))) {
    const shown = broken.filter((world) => breaks(world) === message);
    add(
      "violation",
      { may: "may error", detail: message },
      shown,
      shown.map((world) => world.broken?.source ?? null),
      (run) => run.kind === "broken",
    );
  }
  for (const message of new Set(stuck.map(waits))) {
    const shown = stuck.filter((world) => waits(world) === message);
    add(
      "stuck",
      { may: "may get stuck", detail: message },
      shown,
      shown.flatMap((world) => world.waiting.map((work) => work.source)),
      (run) => run.kind === "stuck",
    );
  }

  const verdict: Verdict = findings.some((finding) => finding.kind === "violation")
    ? "violated"
    : findings.length > 0
      ? "stuck"
      : unknown.size > 0
        ? "unknown"
        : "proved";
  return {
    lambda,
    verdict,
    findings,
    unknown: [...unknown],
    notes: [...notes],
    worlds,
    relies,
    reliedOn,
    knownResults: !worlds.some((world) => world.check?.open === true),
  };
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

/** Why a stuck world waits, in the machine's words. */
function waits(world: WorldOutcome): string {
  // A diagnostic names skolems plainly, as the path condition beside it does.
  return unmarked(world.waiting.map((work) => work.message).join(" ") || (world.diagnostic ?? ""));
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
