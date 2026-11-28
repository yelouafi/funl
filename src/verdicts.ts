/*
 * The verdicts the product shows, all from running: the machine mode
 * (src/verify.ts) runs each declared function on an unknown argument and
 * splits into worlds. A function it cannot decide (a reference, a budget,
 * something it does not model, a recursive call with no declared range) is
 * inconclusive, with the reasons why, as a verify block that does not reduce is
 * rejected in the authors' design. Only functions get verdicts (every
 * function term: one with no count written is <succeeds>, as in Verse),
 * and only their count effects are checked: heap effects (`<reads>`,
 * `<writes>`, `<allocates>`) are parsed and accepted, not checked, as the
 * authors' core has count effects alone. The analysis (src/infer.ts) is a
 * separate tool and feeds nothing here.
 *
 * "proved" claims that no call on a ground argument breaks the effect or
 * gets stuck (docs/verify.md, the soundness statement).
 *
 * Everything returned is plain data, so it can cross a worker boundary.
 */
import { subexpressions } from "./ast.ts";
import type { Expression } from "./ast.ts";
import { codeSnippet } from "./describe.ts";
import type { VerifyLimits } from "./machine.ts";
import type { Lambda } from "./runtime.ts";
import type { SourceRange } from "./source.ts";
import {
  claimText,
  declaredFunctions,
  isBudget,
  restsOn,
  inconclusiveText,
  verify,
} from "./verify.ts";
import type { FunctionReport, Verdict } from "./verify.ts";

export type { Verdict } from "./verify.ts";

/**
 * One thing found, in the shape the debugger and the guide list: a message,
 * the code it is about, the code to blame, and on which arguments.
 */
export interface VerdictDiagnostic {
  readonly message: string;
  readonly range: SourceRange | null;
  readonly culprits: readonly SourceRange[];
  /** Both are about a declared function's effect. */
  readonly kind: "violation" | "stuck";
  /**
   * The path condition of a world that shows it, without what its other
   * assumptions or the parameter's annotations imply: `x ≤ 0`. Empty where
   * the parameter alone describes the arguments.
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
   * No argument was found that shows it: its path may be one no argument
   * takes. The message says "(no example found)".
   */
  readonly unconfirmed: boolean;
  /** The declared function it is about, as its row names it. */
  readonly subject: string;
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
  readonly verdict: Verdict;
  readonly findings: readonly VerdictDiagnostic[];
  readonly reliedOn: readonly ReliedOn[];
  /**
   * For a verdict that holds only as far as a callee's declaration does,
   * though that callee does not keep it: "relative to g, which may fail".
   */
  readonly relative: string | null;
  /** Why the verdict is inconclusive; empty when it is not. */
  readonly inconclusive: readonly string[];
  /**
   * The program's run creates no closure of the function (its definition is
   * evaluated only inside another function's body, or never), so no verification of it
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
  /** Every finding, in source order. */
  readonly diagnostics: readonly VerdictDiagnostic[];
  /**
   * False when a budget left something unchecked: the run's (a cut run
   * proves nothing, so every row is then inconclusive), or a verification's that
   * left a function inconclusive. No finding then means "not checked".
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
}

export function verdicts(program: Expression, options: VerdictOptions = {}): Verdicts {
  const report = verify(program, {
    limits: options.limits ?? VERDICT_LIMITS,
    steps: options.steps ?? VERDICT_RUN_STEPS,
  });
  const declared = declaredFunctions(program);
  const nameOf = functionNames(program, options.source);
  const owners = enclosingLambdas(program);

  const functions = report.functions.map((found): FunctionVerdict => {
    const { lambda } = found;
    const name = nameOf(lambda);
    const decided = found.verdict !== "inconclusive";
    return {
      id: declared.indexOf(lambda),
      name,
      range: lambda.source ?? null,
      verdict: found.verdict,
      findings: found.findings.map((finding): VerdictDiagnostic => ({
        message: finding.message,
        range: lambda.source ?? null,
        culprits: finding.culprits,
        kind: finding.kind,
        when: finding.condition,
        witness: finding.witness === null ? null : callText(name, finding.witness),
        searched: finding.searched,
        unconfirmed: finding.unconfirmed,
        subject: name,
      })),
      reliedOn: found.reliedOn.map(({ callee, verdict }) => ({
        name: nameOf(callee),
        verdict,
        self: callee === lambda,
      })),
      relative: decided ? relativeTo(found, report.functions, nameOf) : null,
      inconclusive: decided
        ? []
        : found.inconclusive.map((reason) =>
            reason.kind === "no-closure"
              ? unmadeReason(owners.has(lambda))
              : inconclusiveText(reason),
          ),
      // No verification to step: none was made, or the closure's never started.
      unmade:
        !decided &&
        found.worlds.length === 0 &&
        found.inconclusive.some(
          (reason) => reason.kind === "no-closure" || reason.kind === "never-verified",
        ),
      budget: !decided && found.inconclusive.some(isBudget),
      notes: found.notes,
    };
  });

  const diagnostics = functions
    .flatMap((found) => found.findings)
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
      // A cut run proves nothing: what it left unchecked is everything.
      !report.cut && !functions.some((found) => found.budget),
  };
}

/**
 * Why a function of which the run verified no closure has no verdict. A function
 * made inside another one's verification is not verified there (as the
 * authors'): its calls are run, so the function around it does not depend on
 * what it declares.
 */
function unmadeReason(nested: boolean): string {
  // A verification starts after the step that makes the closure, in the
  // same branch: a branch that fails first (an argument a function type
  // rejects) ends it unstarted.
  const why = nested
    ? "defined inside another function, and the run created no closure of it"
    : "the run never evaluated its definition, or only where it fails first";
  return `${why}; not verified on its own`;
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

/**
 * A verdict stands relative to the declarations it relied on, and to those
 * these relied on in turn. A proof rests only on proved callees, but for a
 * function type a function matched against it breaks (proviso 1 of
 * docs/verify.md); a finding may rest on a callee that is broken. Where one
 * of them, however far down, is itself reported broken, say so with the
 * verdict. One reached only through a callee is named with that callee:
 * "relative to t (through u), which may get stuck".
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
 * (`f` of `f(x: int)<succeeds> := …`), read from the definition itself,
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
    // A name source cannot write ('u1, $1) is the parser's, not the function's.
    if (
      node.kind === "equal" &&
      node.left.kind === "variable" &&
      /^[A-Za-z_]/.test(node.left.name) &&
      node.right.kind === "lambda"
    ) {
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
