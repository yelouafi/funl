/*
 * The verdicts the product shows. Two verifiers stand behind them: the
 * machine mode (src/verify.ts), which runs each declared function on an
 * unknown argument and splits into worlds, and the analysis (src/infer.ts).
 * The machine's verdict is shown where it has one; where it says unknown (a
 * reference, a budget, something it does not model), what the analysis found
 * is shown instead, marked as such. The analysis keeps what only it does:
 * heap effects, and the checks and calls outside any verified function.
 *
 * "proved" is the machine mode's word alone. It claims that no call on a
 * ground argument breaks the effect or gets stuck (docs/verify-machine.md,
 * the soundness statement). The analysis claims less, and with gaps of its
 * own: it never looks for a stuck run (`(x: tuple)<decides> => { x = x; 1 }`
 * and `(h)<decides> => { one{ h[1] } }` wait for good on the machine), and it
 * is silent on some calls that error. So where the machine mode has no
 * verdict and the analysis no finding, the row says exactly that,
 * `unrefuted`: nothing was found, and nothing was proved.
 *
 * Everything returned is plain data, so it can cross a worker boundary.
 */
import { subexpressions } from "./ast.ts";
import type { Expression } from "./ast.ts";
import { codeSnippet } from "./describe.ts";
import { infer } from "./infer.ts";
import type { Diagnostic, Inference } from "./infer.ts";
import type { VerifyLimits } from "./machine.ts";
import type { Lambda } from "./runtime.ts";
import type { SourceRange } from "./source.ts";
import { claimText, declaredFunctions, isBudget, restsOn, unknownText, verify } from "./verify.ts";
import type { FunctionReport, Verdict } from "./verify.ts";

export type { Verdict } from "./verify.ts";

/**
 * What a row shows: the machine mode's verdict, or, where that is unknown,
 * the analysis's finding (violated), its lack of one (unrefuted), or
 * nothing at all (unknown: neither verifier looked at the function).
 */
export type ShownVerdict = Verdict | "unrefuted";

/** What `unrefuted` claims, and what it leaves out, as every page words it. */
export const UNREFUTED_TEXT = "by analysis: no finding; getting stuck is not checked";

/**
 * One thing found, in the shape the debugger and the guide list: a message,
 * the code it is about, and the code to blame. A finding of the machine mode
 * also says on which arguments.
 */
export interface VerdictDiagnostic {
  readonly message: string;
  readonly range: SourceRange | null;
  readonly culprits: readonly SourceRange[];
  /** violation and stuck are about a declared function's effect; note is anything else the analysis lists. */
  readonly kind: "violation" | "stuck" | "note";
  /** Which verifier found it. */
  readonly via: "machine" | "analysis";
  /** Found by the analysis because the machine mode had no verdict for the function. */
  readonly fallback: boolean;
  /**
   * The path condition of a world that shows it, without what its other
   * assumptions or the parameter's annotations imply: `x ≤ 0`. Empty for
   * the analysis, and where the parameter alone describes the arguments.
   */
  readonly when: readonly string[];
  /** A call that shows it, as source: `f[0]`. Null when none was found. */
  readonly witness: string | null;
  /**
   * The witness was found by running the function over a grid of
   * arguments, the path condition giving none: its run shows the finding,
   * on a path that need not be the one `when` describes.
   */
  readonly searched: boolean;
  /**
   * A finding of the machine mode for which no argument was found: its path
   * may be one no argument takes. The message says "(no example found)".
   */
  readonly unconfirmed: boolean;
  /** The declared function it is about, as its row names it; null for a note. */
  readonly subject: string | null;
}

/** A callee whose declaration a verdict rests on, with that callee's own verdict. */
export interface ReliedOn {
  readonly name: string;
  /** assumed: a function type the argument is taken to keep. */
  readonly verdict: Verdict | "assumed";
  /** The function's own recursive calls, taken by induction. */
  readonly self: boolean;
}

export interface FunctionVerdict {
  /** The function's position among the program's declared functions, in source order. */
  readonly id: number;
  /** The name it is bound to, or its code. */
  readonly name: string;
  readonly range: SourceRange | null;
  /** proved, stuck: only ever the machine mode's. unrefuted, unknown: only ever a fallback's. */
  readonly verdict: ShownVerdict;
  /** analysis: the machine mode said unknown, and this is what the analysis found. */
  readonly via: "machine" | "analysis";
  readonly findings: readonly VerdictDiagnostic[];
  readonly reliedOn: readonly ReliedOn[];
  /**
   * For a verdict that holds only as far as a callee's declaration does,
   * though that callee does not keep it: "relative to g, which may fail".
   */
  readonly relative: string | null;
  /** Why the machine mode had no verdict; empty when it had one. */
  readonly unknown: readonly string[];
  /**
   * The program's run makes no closure of the function (it is made only
   * inside another function's body, or never), so no verification of it
   * exists to report or to step.
   */
  readonly unmade: boolean;
  /** Whether one of those reasons is a budget, not something the mode cannot model. */
  readonly budget: boolean;
  /** What does not count against the effect but is worth saying. */
  readonly notes: readonly string[];
}

export interface Verdicts {
  /** One per function term with a declared count effect that the run could meet, in source order. */
  readonly functions: readonly FunctionVerdict[];
  /** Every finding, and what else the analysis lists, in source order. */
  readonly diagnostics: readonly VerdictDiagnostic[];
  /**
   * False when a budget left something unchecked: the analysis's own, the
   * run's (a cut run proves nothing, so every row is then the analysis's),
   * or one of a verification's that left a function with no finding and no
   * proof (unrefuted or unknown). No finding then means "not checked".
   */
  readonly complete: boolean;
}

/**
 * Budgets that keep a page responsive: a verification here is a few hundred
 * steps, and one that needs many times that is not worth a frozen editor.
 * Running out is reported (`FunctionVerdict.budget`), never guessed around.
 */
export const VERDICT_LIMITS: VerifyLimits = { steps: 4_000, worlds: 48, assumptions: 24 };
export const VERDICT_RUN_STEPS = 20_000;

export interface VerdictOptions {
  /** The program's text, to name each function as it is written. */
  readonly source?: string;
  readonly limits?: VerifyLimits;
  readonly steps?: number;
  readonly inference?: Inference;
}

export function verdicts(program: Expression, options: VerdictOptions = {}): Verdicts {
  const inference = options.inference ?? infer(program);
  const report = verify(program, {
    inference,
    limits: options.limits ?? VERDICT_LIMITS,
    steps: options.steps ?? VERDICT_RUN_STEPS,
  });
  const declared = declaredFunctions(program);
  const nameOf = functionNames(program, options.source);

  // What the analysis says of each declared function: its count effect, which
  // the machine mode may overrule, and its heap effects, which it may not.
  const ofFunction = (lambda: Lambda, count: boolean): Diagnostic[] =>
    inference.diagnostics.filter(
      (diagnostic) => diagnostic.node === lambda && (diagnostic.effect === "count") === count,
    );

  const owners = enclosingLambdas(program);

  const functions = report.functions.map((found): FunctionVerdict => {
    const { lambda } = found;
    const name = nameOf(lambda);
    const heap = ofFunction(lambda, false).map((diagnostic) =>
      fromAnalysis(diagnostic, "violation", false, name),
    );
    const base = {
      id: declared.indexOf(lambda),
      name,
      range: lambda.source ?? null,
      reliedOn: found.reliedOn.map(({ callee, verdict }) => ({
        name: nameOf(callee),
        verdict,
        self: callee === lambda,
      })),
      notes: found.notes,
    };
    if (found.verdict !== "unknown") {
      const findings = [
        ...found.findings.map((finding): VerdictDiagnostic => ({
          message: finding.message,
          range: lambda.source ?? null,
          culprits: finding.culprits,
          kind: finding.kind,
          via: "machine",
          fallback: false,
          when: finding.condition,
          witness: finding.witness === null ? null : callText(name, finding.witness),
          searched: finding.searched,
          unconfirmed: finding.unconfirmed,
          subject: name,
        })),
        ...heap,
      ];
      return {
        ...base,
        // A heap effect the analysis finds broken counts against the function too.
        verdict: found.verdict === "proved" && heap.length > 0 ? "violated" : found.verdict,
        via: "machine",
        findings,
        relative: relativeTo(found, report.functions, nameOf),
        unknown: [],
        unmade: false,
        budget: false,
      };
    }
    const count = ofFunction(lambda, true).map((diagnostic) =>
      fromAnalysis(diagnostic, "violation", true, name),
    );
    const findings = [...count, ...heap];
    // The analysis verified the function: it has a finding or a summary of it.
    const analysed = findings.length > 0 || inference.summary(lambda) !== undefined;
    const unmade = found.unknown.some((reason) => reason.kind === "no-closure");
    return {
      ...base,
      // Never "proved": the analysis does not check what that word claims.
      verdict: findings.length > 0 ? "violated" : analysed ? "unrefuted" : "unknown",
      via: "analysis",
      findings,
      relative: null,
      unknown: found.unknown.map((reason) =>
        reason.kind === "no-closure"
          ? unmadeReason(owners.has(lambda), analysed)
          : unknownText(reason),
      ),
      unmade,
      budget: found.unknown.some(isBudget),
    };
  });

  // What the analysis lists that is no function's own effect: a check such
  // as f(x) that may error, a call that may break its callee's effect. A
  // check inside a function the machine mode decided is that verdict's
  // business: proved says no check breaks, and a finding names the one that does.
  const decided = new Set(
    report.functions.filter((found) => found.verdict !== "unknown").map((found) => found.lambda),
  );
  const reported = new Set(report.functions.map((found) => found.lambda));
  const others = inference.diagnostics.flatMap((diagnostic): VerdictDiagnostic[] => {
    const { node } = diagnostic;
    if (node.kind === "lambda" && reported.has(node)) return [];
    const owner = owners.get(node);
    if (node.kind === "check" && owner !== undefined && decided.has(owner)) return [];
    return [fromAnalysis(diagnostic, "note", false, null)];
  });

  const diagnostics = [...functions.flatMap((found) => found.findings), ...others]
    .map((diagnostic, index) => ({ diagnostic, index }))
    .sort(
      (left, right) =>
        (left.diagnostic.range?.start ?? 0) - (right.diagnostic.range?.start ?? 0) ||
        left.index - right.index,
    )
    .map(({ diagnostic }) => diagnostic);
  return {
    functions,
    diagnostics,
    complete:
      inference.complete &&
      // A cut run proves nothing: what it left unchecked is everything.
      !report.cut &&
      !functions.some(
        (found) => found.budget && (found.verdict === "unknown" || found.verdict === "unrefuted"),
      ),
  };
}

/**
 * Why a function of which the run made no closure has no verdict of the
 * machine mode, and who checked it instead. Neither verifier verifies a
 * function where it is made inside another one's verification (as the
 * authors'): there its calls are run, so the function around it does not
 * depend on what it declares. The analysis has a verdict only where its own
 * pass makes the function outside any verification.
 */
function unmadeReason(nested: boolean, analysed: boolean): string {
  const why = nested ? "made only inside another function" : "never made by the program's run";
  return `${why}; ${analysed ? "checked by analysis" : "not verified on its own"}`;
}

/** The path condition as the UI words it: "when x is an integer and x ≤ 0". */
export function whenText(when: readonly string[]): string {
  return when.length === 0 ? "" : `when ${when.map(conditionText).join(" and ")}`;
}

/**
 * One assumption as the UI shows it: `x ≤ 0` for the machine's `x <= 0`, and
 * "the argument" for a parameter the source does not name (`argument < 0`).
 */
export function conditionText(assumption: string): string {
  return assumption
    .replace(/<=/g, "≤")
    .replace(/>=/g, "≥")
    .replace(/(^|\s)argument(?=\s|$)/g, "$1the argument");
}

/** A witness argument as a call of the function, where the function has a name: `f[0]`. */
function callText(name: string, argument: string): string {
  return /^[A-Za-z_]\w*$/.test(name) ? `${name}[${argument}]` : argument;
}

function fromAnalysis(
  diagnostic: Diagnostic,
  kind: VerdictDiagnostic["kind"],
  fallback: boolean,
  subject: string | null,
): VerdictDiagnostic {
  return {
    message: diagnostic.message,
    range: diagnostic.node.source ?? null,
    culprits: distinctRanges(diagnostic.culprits.map((node) => node.source ?? null)),
    kind,
    via: "analysis",
    fallback,
    when: [],
    witness: null,
    searched: false,
    unconfirmed: false,
    subject,
  };
}

/** One node may be blamed twice, as a var read on both sides of a set. */
function distinctRanges(ranges: readonly (SourceRange | null)[]): SourceRange[] {
  const found = new Map<string, SourceRange>();
  for (const range of ranges) {
    if (range !== null) found.set(`${range.start}:${range.end}`, range);
  }
  return [...found.values()];
}

/**
 * A verdict stands relative to the declarations it relied on (the soundness
 * statement's proviso 3), and to those these relied on in turn: a callee's
 * own "proved" is relative too. Where one of them, however far down, is
 * itself reported broken, say so with the verdict: the caller's "proved" is
 * then not a claim about runs. One reached only through a callee is named
 * with that callee: "relative to t (through u), which may get stuck".
 */
function relativeTo(
  found: FunctionReport,
  reports: readonly FunctionReport[],
  nameOf: (lambda: Lambda) => string,
): string | null {
  const reportOf = (lambda: Lambda): FunctionReport | undefined =>
    reports.find((other) => other.lambda === lambda);
  const parts = restsOn(found.relies, (callee) => reportOf(callee)?.relies ?? []).flatMap(
    ({ callee, through }) => {
      const relied = reportOf(callee);
      if (callee === found.lambda || relied === undefined) return [];
      const { verdict } = relied;
      if (verdict !== "violated" && verdict !== "stuck") return [];
      const fallback = verdict === "stuck" ? "may get stuck" : "breaks its declared effect";
      // The claim alone: without its detail, or the note that no run was found to show it.
      const [first] = relied.findings;
      const says = first === undefined ? fallback : claimText(first.problem);
      const via = through === callee ? "" : ` (through ${nameOf(through)})`;
      // A function type is broken by a function matched against it, not by itself.
      return callee.declared?.contract === true
        ? `the type ${nameOf(callee)}${via}, a function of which ${says}`
        : `${nameOf(callee)}${via}, which ${says}`;
    },
  );
  return parts.length === 0 ? null : `relative to ${parts.join(" and ")}`;
}

/** The innermost function term around each node, where there is one. */
function enclosingLambdas(program: Expression): Map<Expression, Lambda> {
  const owners = new Map<Expression, Lambda>();
  const visit = (node: Expression, owner: Lambda | null): void => {
    if (owner !== null) owners.set(node, owner);
    const inner = node.kind === "lambda" ? node : owner;
    for (const part of subexpressions(node)) visit(part, inner);
  };
  visit(program, null);
  return owners;
}

const NAME_LENGTH = 36;

/**
 * How each function is named in a row: by the name its term is bound to
 * (`f` of `f := (x: int)<succeeds> => …`), read from the definition itself,
 * so a function that is only part of what a name is bound to (the first
 * item of `p := (… => …, 1)`) is not called `p`. A function with no name
 * is called by its line, or by its code where the program's text is not at
 * hand. A function type is named by the type.
 */
function functionNames(
  program: Expression,
  source: string | undefined,
): (lambda: Lambda) => string {
  const bound = new Map<Expression, string>();
  const visit = (node: Expression): void => {
    if (node.kind === "equal" && node.left.kind === "variable" && node.right.kind === "lambda") {
      bound.set(node.right, node.left.name);
    }
    for (const part of subexpressions(node)) visit(part);
  };
  visit(program);
  return (lambda) => {
    const range = lambda.source;
    if (lambda.declared?.contract === true) {
      return shortened(
        source !== undefined && range !== undefined
          ? source.slice(range.start, range.end)
          : codeSnippet(lambda),
      );
    }
    const name = bound.get(lambda);
    if (name !== undefined) return name;
    if (source === undefined || range === undefined) return shortened(codeSnippet(lambda));
    const line = source.slice(0, range.start).split("\n").length;
    return `function at line ${line}`;
  };
}

function shortened(text: string): string {
  const line = text.replace(/\s+/g, " ").trim();
  return line.length <= NAME_LENGTH ? line : `${line.slice(0, NAME_LENGTH - 1)}…`;
}
