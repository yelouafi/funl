/*
 * Calls taken by declaration, inside a verification (docs/verify.md,
 * "Calls"): the body is not run, and what the function declares stands for
 * it, as the authors' Skolemise does for a declared range.
 *
 * Used this way a declaration is a proof step, and a proof step has
 * hypotheses. Each one is established where the call is made (`discharge`),
 * or the call is not taken by declaration: it is run instead, which is
 * exact, or, where running it would not end (recursion) or cannot be done
 * (an unknown function), the verdict is inconclusive.
 *
 * Three policies say which declaration a call could be taken by:
 * a function type around an unknown function (`contractAroundSkolem`), a
 * declared range and count (`declaredRange`), and, for a call back into a
 * function already being run, its declared count with its declared range
 * (`reentrantDeclaration`). Nothing else stands for a recursive call: as in
 * the authors' Skolemise, a recursive function with no declared range has
 * no call to take by declaration, and its verdict is unknown.
 */
import { bodySpine, contractCall, freeVariables, patternNames, subexpressions } from "./ast.ts";
import type { Expression } from "./ast.ts";
import { callLabel } from "./describe.ts";
import type {
  Call,
  CallChain,
  Declaration,
  Lambda,
  Operation,
  SkolemId,
  Transition,
  Value,
  Variable,
  VariableId,
} from "./runtime.ts";
import { bindVariable, dereference, freshVariable, instantiatePattern } from "./store.ts";
import type { Store } from "./store.ts";
import { partName } from "./world.state.ts";
import type { Question, World } from "./world.state.ts";
import {
  ask,
  inRound,
  isArgumentPart,
  narrowedResult,
  relying,
  resultSkolem,
  typeResultSkolem,
} from "./world.ts";
import type { KindRange } from "./world.ts";

/**
 * What verify knows, at a step inside a verification, beyond the store: the
 * calls the step's work runs inside.
 */
export interface VerifyContext {
  readonly calls: CallChain | null;
  /** For the rest of a call taken by declaration: its parameter's matches still run. */
  readonly domainPending: boolean;
  /**
   * Whether the step belongs to the parameter's matches of the function
   * being verified (the authors' `u ⇝ at`), not to its checked body.
   */
  readonly matching: boolean;
  /** Inline a recursive call too (VerifyLimits.unfoldRecursion). */
  readonly unfoldRecursion: boolean;
}

export const outsideVerify: VerifyContext = {
  calls: null,
  domainPending: false,
  matching: false,
  unfoldRecursion: false,
};

/**
 * Where a closure made at this step is made (see `closure.inside`). It is
 * the parameter's own match only if no declared function's call stands
 * between: a type may be a function that builds the contract, but a
 * declared function called from a type wraps for itself, not for the
 * function being verified.
 */
export function madeAt(inside: VerifyContext): "matches" | "body" {
  if (!inside.matching) return "body";
  // The outermost call is the function being verified.
  for (let link = inside.calls; link !== null && link.outer !== null; link = link.outer) {
    if (link.call.lambda.declared !== undefined) return "body";
  }
  return "matches";
}

function onChain(calls: CallChain | null, lambda: Lambda): boolean {
  for (let link = calls; link !== null; link = link.outer) {
    if (link.call.lambda === lambda) return true;
  }
  return false;
}

type Closure = Extract<Value, { kind: "closure" }>;
type Apply = Extract<Operation, { kind: "apply" }>;

/** A call that could be taken by declaration: the callee has a function term. */
interface Site {
  readonly store: Store;
  readonly callee: Closure;
  readonly lambda: Lambda;
  readonly operation: Apply;
  readonly inside: VerifyContext;
}

/** A call taken by declaration: what stands for the body, and how many statements match the parameter. */
export interface Taken {
  readonly lambda: Lambda;
  readonly declaration: Declaration;
  readonly domain: number;
}

/** A step that gives up on the call, or holds it back, instead of taking or running it. */
type Refusal = Extract<Transition, { kind: "unmodelled" | "progress" | "blocked" }>;

/**
 * What taking a call by a declaration takes for granted, in the order the
 * call site looks at them.
 *
 * - count: a finished call has the count the declaration's effect allows.
 * - step: the call does to the caller's branch what the step taken for it
 *   does, and no more: it binds nothing of the caller's, and it waits
 *   wherever a call may wait.
 * - domain: the argument is in the function's domain, function types
 *   included.
 * - known-result: a result is a known value, holding no unknown.
 */
const hypotheses = ["count", "step", "domain", "known-result"] as const;
type Hypothesis = (typeof hypotheses)[number];

/**
 * Who stands behind a declaration's count and results (Declaration.vouched),
 * and for an assumption, the unknown function it is made of.
 */
type Voucher =
  | { readonly kind: "verification" }
  | { readonly kind: "assumption"; readonly of: SkolemId };

const byVerification: Voucher = { kind: "verification" };

/** Where the hypotheses are established: the call's store, callee and argument. */
interface Hypothesised {
  readonly store: Store;
  readonly callee: Closure;
  readonly argument: Value;
  /** The call was reached with an unknown (`apply.late`). */
  readonly late: boolean;
}

/** A hypothesis the call site cannot establish, and why, completing "this function …". */
interface Gap {
  readonly hypothesis: Hypothesis;
  readonly why: string;
  /** The gap is an unknown the call holds, which later work may still bind. */
  readonly waits: boolean;
}

/**
 * Establish one hypothesis of a declaration at the call site, or say what
 * is missing. The one place where a declaration earns its use: each case
 * says what establishes the hypothesis, here or later, and who checks it.
 */
function discharge(
  hypothesis: Hypothesis,
  { store, callee, argument, late }: Hypothesised,
  vouched: Voucher,
  domain: number,
): Gap | null {
  const gap = (why: string, waits = false): Gap => ({ hypothesis, why, waits });
  switch (hypothesis) {
    case "count":
      if (vouched.kind === "assumption") {
        // The verification assumes its argument keeps the function types
        // its parameter names, and nothing else: a wrapper made anywhere
        // else (a callee's parameter, the body) assumes nothing of what it
        // wraps, and neither does one around a value that is not part of
        // the argument (the result of a call made by a type).
        const assumed =
          callee.inside === "matches" &&
          store.world !== null &&
          isArgumentPart(store.world.current, vouched.of);
        return assumed
          ? null
          : gap("is behind a function type that this verification does not assume of it");
      }
      // A declaration is checked by the verification of each closure the
      // program's own run makes; the report then holds this world to that
      // verdict (`relative` in src/verify.ts, through World.relies). Of a
      // closure made in here nothing is checked: a factory's result, or an
      // inner function whose declaration may simply be false.
      return callee.inside === undefined
        ? null
        : gap("is made inside the verification, where no verification checks its declaration");
    case "step":
      // The body may bind an unknown it is given, in the argument or in what
      // the function captures, directly or by calling a function passed in;
      // no declaration says so. Where it may fork, see finishByDeclaration:
      // the step taken for the call waits as a choice does.
      return late || reachesUnknown(store, callee) || reachesUnknown(store, argument)
        ? gap("holds an unknown, in its argument or in what it captures", true)
        : null;
    case "domain":
      // The parameter's matches are run for real, before the declaration is
      // used (callByDeclaration), so integers and tuples are checked. A
      // function type is not: its match only wraps the argument, and the
      // function's own verification assumed the argument keeps the type.
      // Nothing here shows that it does, so the call is not taken.
      return mayWrapArgument(store, callee, argument, domain)
        ? gap(
            "takes a parameter that may have a function type, which nothing here shows the argument keeps",
          )
        : null;
    case "known-result":
      // Not known here, so nothing is refused: the hypothesis is settled
      // later, in exactly two places, both fed by what finishByDeclaration
      // records in the world (resultSkolem: World.results and World.relies).
      // 1. Vouched by a verification: `relative` in src/verify.ts. The
      //    callee's own report says whether its results are known values
      //    (FunctionReport.knownResults); if not, a world relying on it
      //    contributes nothing but the reason.
      // 2. Vouched by an assumption (a function type): `trustsOpenResult`
      //    in src/world.ts, read in `report`. No report stands behind an
      //    argument, so a result the type lets be more than an integer
      //    makes the verdict unknown.
      // A third way to take a call by declaration must settle it too.
      return null;
  }
}

function firstGap(site: Site, vouched: Voucher, domain: number): Gap | null {
  const { store, callee, operation } = site;
  const at = { store, callee, argument: operation.argument, late: operation.late === true };
  return firstGapAt(at, vouched, domain);
}

function firstGapAt(at: Hypothesised, vouched: Voucher, domain: number): Gap | null {
  for (const hypothesis of hypotheses) {
    const gap = discharge(hypothesis, at, vouched, domain);
    if (gap !== null) return gap;
  }
  return null;
}

/**
 * Whether the verification of the function an inlined call runs stands
 * behind what that call's body asserts, as it stands behind a declared
 * range: the hypotheses of a declaration, established now, for this call.
 * An ascription the body ends in is then skolemised (src/skolemise.ts).
 * The matches have run already, for real; the domain hypothesis still asks
 * whether they may have wrapped part of the argument in a contract, which
 * the function's verification assumed the argument keeps.
 */
export function inlinedCallVouched(store: Store, call: Call): boolean {
  const { inlined, lambda } = call;
  if (inlined === undefined) return false;
  const at = { store, callee: inlined.closure, argument: inlined.argument, late: false };
  return firstGapAt(at, byVerification, lambda.declared?.domain ?? 0) === null;
}

/**
 * Whether a call inside a verification is taken by what its function
 * declares, instead of running the body; null to run it (inlined).
 */
export function declarationAt(
  store: Store,
  callee: Closure,
  operation: Apply,
  inside: VerifyContext,
): Taken | Refusal | null {
  const { lambda } = callee;
  if (lambda === undefined) return null;
  const site: Site = { store, callee, lambda, operation, inside };
  const byType = contractAroundSkolem(site);
  if (byType !== "inapplicable") return byType;
  if (!onChain(inside.calls, lambda)) return declaredRange(site);
  return inside.unfoldRecursion ? null : reentrantDeclaration(site);
}

/**
 * A contract's wrapper around an unknown function: the call is taken by the
 * function type's count and range, which the unknown function is assumed to
 * keep. Where that is not this verification's assumption, the wrapper is
 * like any other function: run, it calls the unknown value, which verify
 * does not model.
 */
function contractAroundSkolem(site: Site): Taken | Refusal | "inapplicable" {
  const { store, callee, lambda } = site;
  const contract = contractCall(lambda);
  const effect = lambda.declared?.effect;
  if (contract === null || effect === undefined || lambda.declared === undefined) {
    return "inapplicable";
  }
  const id =
    contract.wrapped.kind === "variable"
      ? callee.environment.get(contract.wrapped.name)
      : undefined;
  const wrapped = id === undefined ? null : dereference(store, { kind: "variable", id });
  if (wrapped?.kind !== "skolem") return "inapplicable";
  if (effect === "iterates") return iteratesRefusal("an unknown function of an <iterates> type");
  const { domain } = lambda.declared;
  const gap = firstGap(site, { kind: "assumption", of: wrapped.id }, domain);
  if (gap !== null) {
    return gap.waits ? withUnknown(site, "call to an unknown function") : "inapplicable";
  }
  const { input, check } = contract;
  return {
    lambda,
    declaration: { effect, range: { input, check }, vouched: "assumption" },
    domain,
  };
}

/**
 * A declared range and count, as the authors' Skolemise: the caller is
 * checked against the declaration, and the callee's own verification
 * checks the declaration. With a hypothesis open the body is run instead,
 * which is exact. A range without a count is never taken: nothing bounds
 * the number of results. Nor is an <iterates> one (iteratesRefusal).
 */
function declaredRange(site: Site): Taken | null {
  const { lambda } = site;
  const effect = lambda.declared?.effect;
  if (lambda.range === undefined || effect === undefined || effect === "iterates") return null;
  const { input, check, domain } = lambda.range;
  if (firstGap(site, byVerification, domain) !== null) return null;
  return {
    lambda,
    declaration: { effect, range: { input, check }, vouched: "verification" },
    domain,
  };
}

/**
 * A call back into a function already being run here (recursion): by its
 * declared count, which holds by induction over finished runs, and its
 * declared range. Running it would not end, so an open hypothesis, or a
 * missing count or range, is unknown.
 */
function reentrantDeclaration(site: Site): Taken | Refusal {
  const { lambda } = site;
  const unfolds = (why: string): Refusal => ({
    kind: "unmodelled",
    message: `Verify does not unfold recursion, and ${why}.`,
  });
  const domain = lambda.range?.domain ?? lambda.declared?.domain ?? 0;
  const gap = firstGap(site, byVerification, domain);
  if (gap !== null) {
    return gap.waits
      ? withUnknown(site, "recursive call")
      : unfolds(`this recursive function ${gap.why}`);
  }
  const effect = lambda.declared?.effect;
  if (effect === undefined) {
    return unfolds("this recursive function declares no count effect to take its call by");
  }
  if (effect === "iterates") return iteratesRefusal("a recursive <iterates> function");
  if (lambda.range === undefined) {
    // A function type's wrapper keeps its range in its body (contractCall),
    // not in `range`: it has one, but taking a re-entered wrapper by it is
    // not modelled.
    return unfolds(
      lambda.declared?.contract === true
        ? "this call re-enters the wrapper of a function type"
        : "this recursive function declares no range to take its call by",
    );
  }
  const { input, check } = lambda.range;
  return {
    lambda,
    declaration: { effect, range: { input, check }, vouched: "verification" },
    domain,
  };
}

/**
 * A call to an <iterates> function is not taken by its declaration. A call
 * so taken stands for one unknown result, or none, in one world (the
 * authors' Skolemise); <iterates> allows any number, and the caller's count
 * is what follows the call times that number, which one result does not
 * show. Where the body can be run instead it is (declaredRange); a
 * recursive call or an unknown function cannot be, and is unknown.
 */
function iteratesRefusal(what: string): Refusal {
  return {
    kind: "unmodelled",
    message: `Verify does not take a call to ${what} by its declaration: <iterates> allows any number of results, and one unknown result stands for one.`,
  };
}

/**
 * A call to an unknown function that `type` holds of (the world's question
 * "type"), taken as one result or none, as <decides>, with no range: the
 * world splits into one where the call gives no result and one where it
 * gives one, an unknown of which nothing is known (finishTypeCall).
 * Essential Verse's VSkolApply gives exactly one; funl's type may fail
 * (docs/departures.md).
 *
 * A call to a type is assumed to give at most one result and not to get
 * stuck. For a closure that holds by its declaration, which `type` reads:
 * it rejects one declared <iterates>. A `type{e}` term and a built-in
 * declare nothing and pass `type` all the same (`type{1 | 1}` gives two
 * results), so for them it is only assumed, as a function type is.
 *
 * The hypotheses of a declaration, as for a function type
 * (contractAroundSkolem): count, the function is part of the argument,
 * which the verification assumes gives at most one result (proviso 1); step,
 * the argument holds no unknown the body could bind; domain, there are no
 * matches to run; known-result, settled by trustsOpenResult in the report,
 * as the result may be anything.
 */
export function callToType(
  store: Store,
  world: World,
  operation: Apply,
  callee: Extract<Value, { kind: "skolem" }>,
): Transition {
  if (!isArgumentPart(world, callee.id)) {
    return {
      kind: "unmodelled",
      message:
        "Verify takes a call to an unknown type as <decides> only where the type is part of the argument, whose types verify assumes give at most one result.",
    };
  }
  if (operation.late === true || reachesUnknown(store, operation.argument)) {
    return withUnknown({ store, callee, operation }, "call to an unknown type", "type");
  }
  const name = callLabel(store, operation);
  return {
    kind: "progress",
    message: `Call ${name}, a type: it is taken as one result or none, as <decides>.`,
    operations: [
      {
        kind: "type-call",
        name: operation.name,
        argument: operation.argument,
        destination: operation.destination,
        result: null,
      },
    ],
  };
}

/** A call that verify neither runs nor takes yet: its callee may be a skolem. */
interface HeldCall {
  readonly store: Store;
  readonly callee: Value;
  readonly operation: Apply;
}

/**
 * A call that can be neither run nor taken by declaration, for an unknown
 * it holds. Reached first with the unknown, it waits, marked: the body
 * would have run with it. Should the unknown come, what the body did with
 * it meanwhile is not known, and the world is given up.
 */
function withUnknown(
  { store, callee, operation }: HeldCall,
  what: string,
  standsFor: "declaration" | "type" = "declaration",
): Refusal {
  if (operation.late !== true) {
    return {
      kind: "progress",
      message:
        standsFor === "type"
          ? `This ${what} holds an unknown: it cannot be taken as the type's one result or none.`
          : `This ${what} holds an unknown: it cannot be taken by declaration.`,
      operations: [{ ...operation, late: true }],
    };
  }
  if (!reachesUnknown(store, callee) && !reachesUnknown(store, operation.argument)) {
    return {
      kind: "unmodelled",
      message: `Verify does not model a ${what} that held an unknown when it was reached: its body may have bound it before the rest did.`,
    };
  }
  return {
    kind: "blocked",
    blocker: {
      reason: "unknown",
      message:
        standsFor === "type"
          ? `This ${what} holds an unknown, which the type may bind.`
          : `This ${what} holds an unknown, which no declaration speaks of.`,
      variables: [],
    },
  };
}

/**
 * A call taken by declaration (the authors' Skolemise): the parameter is
 * matched and its domain statements run for real, so an argument outside the
 * domain is still found; the rest of the body is replaced by `opaque` work,
 * which waits for those matches.
 */
export function callByDeclaration(
  store: Store,
  operation: Apply,
  callee: Closure,
  { lambda, declaration, domain }: Taken,
): Transition {
  const environment = new Map(callee.environment);
  const created: Variable[] = [];
  const name = callLabel(store, operation);
  const parameter = instantiatePattern(store, callee.parameter, environment, created, name);
  const { names, matches } = bodySpine(callee.body, domain);
  for (const declared of names) {
    environment.set(declared, freshVariable(store, declared, name).id);
  }
  const call: Call = { lambda };
  return {
    kind: "progress",
    message: `Call ${name} by its declaration: match the parameter, then take its declared effect and range for the body.`,
    operations: [
      { kind: "unify", left: parameter, right: operation.argument },
      ...matches.map((expression): Operation => ({
        kind: "evaluate",
        expression,
        environment,
        destination: freshVariable(store, "$discard"),
        frame: name,
        call,
      })),
      {
        kind: "opaque",
        call,
        name: operation.name,
        declaration,
        environment,
        argument: operation.argument,
        destination: operation.destination,
        result: null,
      },
    ],
  };
}

/**
 * Whether a value holds an unknown, or a function in it captures one: such a
 * value is not a known one, since whoever gets it may bind the unknown, or
 * be changed by its binding.
 */
export function reachesUnknown(
  store: Store,
  value: Value,
  seen: Set<VariableId> = new Set(),
): boolean {
  if (value.kind === "variable") {
    // A function may capture itself: a cell already on the way holds nothing new.
    if (seen.has(value.id)) return false;
    seen.add(value.id);
  }
  const resolved = dereference(store, value);
  switch (resolved.kind) {
    case "variable":
      return true;
    case "tuple":
      return resolved.items.some((item) => reachesUnknown(store, item, seen));
    case "closure":
      return captures(resolved).some((id) => reachesUnknown(store, { kind: "variable", id }, seen));
    case "integer":
    case "char":
    case "builtin":
    case "ref":
    case "skolem":
      return false;
  }
}

/** The cells a function's body can reach: those of its free variables. */
function captures(closure: Closure): VariableId[] {
  const names = closure.lambda === undefined ? null : freeVariables(closure.lambda);
  return [...closure.environment].flatMap(([name, id]) =>
    names === null || names.has(name) ? [id] : [],
  );
}

/**
 * Whether a call's parameter matches may wrap part of the argument in a
 * contract, as the match against a function type does. A wrapper is made
 * only by evaluating a contract's function term, so it is enough to look
 * for one in the code the matches can run: the match statements themselves,
 * the functions they can reach through the callee's scope (a type is a
 * function, and may be named), and the functions in the argument, which a
 * type taken as a parameter would call. An over-approximation: a term that
 * is there need not run.
 */
function mayWrapArgument(store: Store, callee: Closure, argument: Value, domain: number): boolean {
  const { names, matches } = bodySpine(callee.body, domain);
  const local = new Set([...names, ...patternNames(callee.parameter)]);
  const seen = new Set<VariableId>();
  return (
    mayMakeContract(store, argument, seen) ||
    matches.some(
      (match) =>
        holdsContract(match) ||
        [...freeVariables(match)].some((name) => {
          const id = local.has(name) ? undefined : callee.environment.get(name);
          return id !== undefined && mayMakeContract(store, { kind: "variable", id }, seen);
        }),
    )
  );
}

/** Whether calling a function in this value may make a contract's wrapper. */
function mayMakeContract(store: Store, value: Value, seen: Set<VariableId>): boolean {
  if (value.kind === "variable") {
    if (seen.has(value.id)) return false;
    seen.add(value.id);
  }
  const resolved = dereference(store, value);
  switch (resolved.kind) {
    case "variable":
      // Still unknown: it may be bound to any function.
      return true;
    case "tuple":
      return resolved.items.some((item) => mayMakeContract(store, item, seen));
    case "closure":
      return (
        holdsContract(resolved.body) ||
        captures(resolved).some((id) => mayMakeContract(store, { kind: "variable", id }, seen))
      );
    case "integer":
    case "char":
    case "builtin":
    case "ref":
    // Calling an unknown value is not modelled at all.
    case "skolem":
      return false;
  }
}

/** Whether the code holds a contract's function term, at any depth. */
export function holdsContract(expression: Expression): boolean {
  if (expression.kind === "lambda" && expression.declared?.contract === true) return true;
  return subexpressions(expression).some(holdsContract);
}

/**
 * Whether what Skolemise's step would drop reads an unknown now: a name of
 * its value or type, or the call's argument or captures. While it does,
 * the step is a barrier to later choices (mayChoose), which could bind
 * such a name on one alternative only; once none does, none will.
 */
export function ascriptionOpen(
  store: Store,
  operation: Extract<Operation, { kind: "opaque" }>,
): boolean {
  const { unlessOpen } = operation;
  if (unlessOpen === undefined) return false;
  const read = unlessOpen.reads.some((name) => {
    const id = operation.environment.get(name);
    return id !== undefined && reachesUnknown(store, { kind: "variable", id });
  });
  return read || !inlinedCallVouched(store, operation.call);
}

/**
 * Skolemise's step, once the work before it is done: the assertion runs as
 * written when what its dropped part reads, or the call's argument or
 * captures, hold an unknown it might bind (src/skolemise.ts). Null to go on.
 */
function openAscription(
  store: Store,
  operation: Extract<Operation, { kind: "opaque" }>,
): Transition | null {
  const { unlessOpen } = operation;
  if (unlessOpen === undefined || !ascriptionOpen(store, operation)) return null;
  return {
    kind: "progress",
    message: `The ascription :${operation.ascribed ?? "…"} runs as written: what it ascribes may bind an unknown.`,
    operations: [
      {
        kind: "evaluate",
        expression: unlessOpen.body,
        environment: operation.environment,
        destination: operation.destination,
      },
    ],
  };
}

/**
 * The rest of a call taken by declaration. It waits for the parameter's
 * matches, so that a call outside the domain fails as it would, before the
 * declaration is used. Then it fails or returns as declared:
 * `<decides>` splits the world on which. The result is a new skolem; a
 * declared range is run on it, as an assumption (see the assume search).
 *
 * The body it stands for may fork (a `<fails>` body may be `fail | fail`,
 * a `<succeeds>` one a choice whose other alternatives fail), and a fork
 * waits behind earlier work that may still choose. So this step waits there
 * too, as a choice does (`choiceAllowed`): returning or failing at once
 * would finish a world whose run is stuck. A body that would not have
 * forked is made to wait longer than it does, which can leave a world stuck
 * where the run goes on: such a world says nothing (`stuckBy` in
 * src/verify.ts).
 */
export function finishByDeclaration(
  store: Store,
  operation: Extract<Operation, { kind: "opaque" }>,
  inside: VerifyContext,
  choiceAllowed: boolean,
): Transition {
  if (store.world === null) throw new Error("A call is taken by declaration only in a verify.");
  const holder = store.world;
  const { declaration } = operation;
  // Named as the call reads now that its argument is known: `g[x]`. The
  // name goes into the path condition, so a callee the source does not name
  // (the parser's `$3` for `(h | h)[n]`) is left out: `…[n]`.
  const name = callLabel(store, { ...operation, name: partName(operation.name) ?? "…" });
  // Skolemise of an ascription the body ends in reads as the ascription.
  const what =
    operation.ascribed === undefined ? name : `The ascription :${operation.ascribed} in ${name}`;
  if (inside.domainPending) {
    return {
      kind: "blocked",
      blocker: {
        reason: "unknown",
        message:
          operation.ascribed === undefined
            ? `${name} is taken by its declaration once its parameter's matches are done.`
            : `${what} is skolemised once the work before it in the call is done.`,
        variables: [],
      },
    };
  }
  if (!choiceAllowed) {
    return waitsAsChoice(
      operation.ascribed === undefined
        ? `${name} is taken by its declaration`
        : `${what} is skolemised`,
    );
  }
  const callee = operation.call.lambda;
  const open = operation.result === null ? openAscription(store, operation) : null;
  if (open !== null) return open;
  if (declaration.effect === "fails") {
    holder.current = relying(holder.current, callee);
    // No finished run of the callee has a result: it is declared so.
    return {
      kind: "failure",
      message:
        operation.ascribed === undefined
          ? `${name} fails: its function gives no result.`
          : `${what} fails: its function is <fails>.`,
    };
  }
  if (operation.result === null) {
    const [world, result] = resultSkolem(holder.current, name, callee);
    // In a round of a for checked per item kind, whether it returns is a
    // case of the round (src/machine.ts).
    holder.current = store.round === null ? world : inRound(world, result);
    return {
      kind: "progress",
      message:
        operation.ascribed === undefined
          ? `${name} is not run: its result, if it has one, is an unknown its declaration describes.`
          : `${what} is not run: its value, if it has one, is an unknown its type describes.`,
      operations: [{ ...operation, result }],
    };
  }
  if (declaration.effect === "decides") {
    const failed = returnsSplit(
      store,
      operation.result,
      `${what} fails here, as <decides> allows.`,
    );
    if (failed !== null) return failed;
  }
  const result: Value = { kind: "skolem", id: operation.result, offset: 0n };
  const { range } = declaration;
  const narrowing = store.round === null ? null : kindRange(range);
  if (narrowing !== null && operation.ascribed === undefined) {
    // In a round, a range of a built-in type is not run on the result:
    // the result is given the kind it accepts, which is all running it
    // concludes (docs/departures.md).
    holder.current = narrowedResult(holder.current, operation.result, narrowing);
    return {
      kind: "progress",
      message: `${name} returns as declared: its result is ${narrowing === "any" ? "any value" : `of type ${narrowing}`}.`,
      operations: [{ kind: "unify", left: operation.destination, right: result }],
    };
  }
  const input = freshVariable(store, range.input, name);
  bindVariable(store, input, result);
  return {
    kind: "progress",
    message:
      operation.ascribed === undefined
        ? `${name} returns as declared: its range holds of the unknown result.`
        : `${what} gives an unknown value: its type holds of it.`,
    operations: [
      {
        kind: "assume",
        check: range.check,
        callee: operation.name,
        ...(operation.ascribed === undefined
          ? {}
          : { ruledOutBy: `the ascription :${operation.ascribed} in ${operation.name}` }),
        environment: new Map(operation.environment).set(range.input, input.id),
        destination: operation.destination,
      },
    ],
  };
}

/**
 * A step that stands for a body which may fork waits as a choice does:
 * behind earlier work that may still choose (see finishByDeclaration).
 */
function waitsAsChoice(what: string): Transition {
  return {
    kind: "blocked",
    blocker: {
      reason: "choice-order",
      message: `${what}, and waits as its body may: an earlier computation may still introduce a choice.`,
      variables: [],
    },
  };
}

/**
 * The built-in type a declared range is, `: char` written as `char[q]` on
 * the range's input; null for any other range (a user's type, or one that
 * reads the argument).
 */
function kindRange(range: Declaration["range"]): KindRange | null {
  const { check, input } = range;
  if (check.kind !== "apply" || check.typeCheck !== true) return null;
  if (check.argument.kind !== "variable" || check.argument.name !== input) return null;
  if (check.callee.kind !== "builtin") return null;
  const name = check.callee.name;
  return name === "int" ||
    name === "char" ||
    name === "tuple" ||
    name === "string" ||
    name === "any"
    ? name
    : null;
}

/**
 * The split of a call taken as one result or none: on whether it returned,
 * its result being this skolem. The step that asks, as a failure where it
 * did not return, or null to go on with the result.
 */
function returnsSplit(store: Store, result: SkolemId, fails: string): Transition | null {
  if (store.world === null) throw new Error("A call is taken by declaration only in a verify.");
  const question: Question = { kind: "returns", skolem: result };
  // In a round, the round's case says (Store.round); asking splits it.
  const taken = store.round?.get(result);
  const answer =
    taken === undefined ? ask(store.world.current, question) : taken ? "true" : "false";
  if (answer === "unknown") return { kind: "assume", question };
  return answer === "false" ? { kind: "failure", message: fails } : null;
}

/**
 * The rest of a call to an unknown type (callToType): as the rest of a
 * call taken by declaration, it waits as a choice does, since the type's
 * body may fork, then splits on whether the call returns. There are no
 * matches to wait for, and no range: the result is a new skolem of which
 * nothing is known, whose own "returns" is this call's alone.
 */
export function finishTypeCall(
  store: Store,
  operation: Extract<Operation, { kind: "type-call" }>,
  choiceAllowed: boolean,
): Transition {
  if (store.world === null) throw new Error("A call to a type is taken so only in a verify.");
  const holder = store.world;
  const name = callLabel(store, { ...operation, name: partName(operation.name) ?? "…" });
  if (!choiceAllowed)
    return waitsAsChoice(`${name}, a call to a type, is taken as one result or none`);
  if (operation.result === null) {
    const [world, result] = typeResultSkolem(holder.current, name);
    holder.current = world;
    return {
      kind: "progress",
      message: `${name} is not run: a type gives at most one result, and its result, if it has one, is an unknown value.`,
      operations: [{ ...operation, result }],
    };
  }
  const failed = returnsSplit(
    store,
    operation.result,
    `${name} fails here: a type may reject its argument.`,
  );
  if (failed !== null) return failed;
  return {
    kind: "progress",
    message: `${name} returns an unknown value, of which nothing is known.`,
    operations: [
      {
        kind: "unify",
        left: operation.destination,
        right: { kind: "skolem", id: operation.result, offset: 0n },
      },
    ],
  };
}
