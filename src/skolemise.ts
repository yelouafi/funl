/*
 * Essential Verse's Skolemise (`reduceOfType` in reduction/Red.hs,
 * 1771-1789), for the ascriptions a verification reaches
 * (docs/verify-machine.md, "Skolemise").
 *
 * In the authors' rewriter an assertion `e |><fx> t` reached inside a
 * verify, once t is a value, becomes `z = t[sk]` for a fresh skolem sk: e is
 * dropped, not run, and the value is an unknown that t accepts (`<decides>`
 * adds a failing copy, `<fails>` is the failing copy alone). Which
 * assertions a verify reaches depends on how a function's code was matched:
 *
 * - its own verify checks an ascription in its range, `y := e;
 *   check<succeeds>{ t[y] }` (TOfTypeVR), and skolemises one in a domain,
 *   a statement `z: t := e`, after that check (TOfTypeVD);
 * - the lambda the program calls keeps `e |><fx> t` in its range
 *   (TOfTypeXR) and a plain call `t[e]` in a domain (TOfTypeXD), so a
 *   caller's verify that runs its body skolemises its range ascriptions,
 *   and runs its statements;
 * - `:t` in a range (Mcolon1) is the assertion `q |><fx> t` on the matched
 *   input, everywhere.
 *
 * funl keeps one body for all three, so the step decides here which of
 * these applies, by whose code it runs: the innermost call of the chain.
 * Where the authors skolemise and nothing in funl stands behind the
 * assertion, it runs as written instead, which is exact (see each case).
 */
import {
  bodySpine,
  equal,
  exists,
  freeVariables,
  ofType,
  sequence,
  subexpressions,
  variable,
} from "./ast.ts";
import type { Atom, CheckEffect, Expression } from "./ast.ts";
import { assertedCall, expressionMayChoose } from "./evaluator.ts";
import { inlinedCallVouched, reachesUnknown } from "./declaration.ts";
import type { VerifyContext } from "./declaration.ts";
import { codeSnippet } from "./describe.ts";
import type { CallChain, Environment, Lambda, Transition, Value } from "./runtime.ts";
import { bindVariable, dereference, freshVariable } from "./store.ts";
import type { Store } from "./store.ts";
import { ascribedSkolem } from "./world.ts";

type Skolemised =
  | Extract<Expression, { readonly kind: "ascription" }>
  | Extract<Expression, { readonly kind: "ofType" }>;

/** The name the type check runs on: no source name has a quote first. */
const ASSERTED = "'asserted";

/**
 * The step an assertion takes inside a verification, or null to run it as
 * written (the ascription's body, or ofType's call t[value]).
 */
export function skolemiseAt(
  store: Store,
  expression: Skolemised,
  environment: Environment,
  destination: Value,
  inside: VerifyContext,
  choiceAllowed: boolean,
): Transition | null {
  if (store.world === null) return null;
  if (expression.kind === "ofType" && expression.position === "domain") {
    return ownCode(inside.calls)
      ? checkedAscription(store, expression, environment, destination, choiceAllowed)
      : null;
  }
  if (expression.kind === "ofType" && expression.position === "forget") {
    // Nothing a run does stands here, so nothing waits as a call would.
    return checkedAscription(store, expression, environment, destination, true);
  }
  return inCallee(store, expression, environment, destination, inside);
}

/**
 * An assertion in a function's range (an ascription, or `:t`), reached in
 * the body of a call the verification inlined: the authors' TOfTypeXR or
 * Mcolon1, skolemised. The callee's own verification checks it, as it
 * checks a declared range, so this is a call taken by declaration from the
 * assertion on: the step is the same `opaque` work (src/declaration.ts),
 * relying on the callee, and so held to the same hypotheses. Where they are
 * not established the assertion runs as written, as a call with an open
 * hypothesis is inlined:
 *
 * - in the verification's own body: the authors check a range ascription
 *   there (TOfTypeVR), which is what its body does. They skolemise `:t`
 *   there too; funl runs it (t on the unknown input), since nothing checks
 *   it, and a run of `(x: int) => :int` is stuck;
 * - the callee is a closure made inside the verification (no verification
 *   of it stands behind it), or the call's argument or captures hold an
 *   unknown, or its matches may have wrapped part of it in a contract;
 * - the function is `<iterates>`: one unknown result cannot stand for any
 *   number (the authors give the assertion `Succeeds ∩ Iterates`, one);
 * - the assertion is not the callee's own code (a guard), or sits where
 *   the function's count says nothing of its own (`countAt`);
 * - once the work before it is done, what the dropped part reads (a name
 *   of the callee's, an argument, a capture) holds an unknown, which the
 *   part might bind for later work to see (`openAscription` in
 *   src/declaration.ts).
 *
 * The effect is the function's, where the function's count is the
 * assertion's own; where the assertion is one alternative of several it is
 * at most one, `<decides>` (`countAt`). The authors give it `Succeeds ∩
 * fx`, so a `<decides>` function's ascription always returns there, which
 * proves a `<succeeds>` caller that a run fails: funl splits.
 */
function inCallee(
  store: Store,
  expression: Skolemised,
  environment: Environment,
  destination: Value,
  inside: VerifyContext,
): Transition | null {
  const chain = inside.calls;
  if (chain === null || chain.outer === null) return null;
  const { call } = chain;
  if (call.inlined === undefined || !holds(call.lambda, expression)) return null;
  if (expression.effect === "iterates" || call.lambda.declared?.effect === undefined) return null;
  // A function made in here from the verification's own code is checked,
  // as the authors' inside forms are (TOfTypeVR).
  if (ownCode(chain)) return null;
  // One made in here by a callee's code: no verification stands behind it,
  // so it runs, and its value is then forgotten, as the authors forget it.
  if (call.inlined.closure.inside !== undefined) {
    return forgetAfterRunning(expression, environment, destination);
  }
  const count = countAt(call.lambda, expression);
  if (count === "run") return null;
  if (!inlinedCallVouched(store, call)) return null;
  // A type still unknown is one of the names the step reads: it waits as
  // the step, and runs as written if the type is unknown when it fires
  // (review R3-1: a blocked evaluate here would be no barrier).
  const type = codeSnippet(expression.type);
  const effect: CheckEffect =
    count === "alternative" && expression.effect === "succeeds" ? "decides" : expression.effect;
  // What runs instead, and what the dropped part reads: an ascription's
  // value; for `:t`, t alone, the input being the callee's own unknown.
  const body = expression.kind === "ascription" ? expression.body : assertedCall(expression);
  const reads = [
    ...freeVariables(expression.type),
    ...(expression.kind === "ascription" ? freeVariables(ascribedValue(expression.body)) : []),
  ];
  return {
    kind: "progress",
    message: `Skolemise the ascription :${type} in ${call.inlined.name}: its value is an unknown ${type} accepts, and what it ascribes is not run.`,
    operations: [
      {
        kind: "opaque",
        call,
        name: call.inlined.name,
        declaration: {
          effect,
          range: { input: ASSERTED, check: typeCheckOf(expression.type) },
          vouched: "verification",
        },
        environment,
        argument: call.inlined.argument,
        destination,
        result: null,
        ascribed: type,
        unlessOpen: { body, reads },
      },
    ],
  };
}

/**
 * Skolemise of an ascription in a function made inside the verification
 * by a callee's code (a factory's result, a curried definition's inner
 * function, a contract's wrapper made there), departure (d) of
 * docs/verify-machine.md, "Skolemise". The authors verify such a function
 * where it is made and skolemise its ascription; funl verifies no function
 * there, so nothing stands behind the ascription. It runs as written,
 * which is exact (its count, failures and bindings are the run's), and
 * then each value it gives is forgotten as the function's own statement's
 * is (checkedAscription): only "t accepts it" is kept. That proves less
 * than running it, never more.
 */
function forgetAfterRunning(
  expression: Skolemised,
  environment: Environment,
  destination: Value,
): Transition {
  const { steps } = forgetting(expression);
  return {
    kind: "progress",
    message: `Run the ascription :${codeSnippet(expression.type)} of a function made here, then forget its value.`,
    operations: [
      {
        kind: "evaluate",
        expression: steps,
        environment,
        destination,
      },
    ],
  };
}

/** The name the value to forget is computed into: no source name has a quote first. */
const FORGOTTEN = "'forgotten";

const forgettings = new WeakMap<Expression, { readonly steps: Expression }>();

/**
 * `'forgotten := run; 'forgotten |> t` (the forget position), one node per
 * ascription: run is the ascription's body, or `t[q]` for `:t`.
 */
function forgetting(expression: Skolemised): { readonly steps: Expression } {
  const known = forgettings.get(expression);
  if (known !== undefined) return known;
  const run = expression.kind === "ascription" ? expression.body : assertedCall(expression);
  const forget = ofType(variable(FORGOTTEN), expression.type, "succeeds", "forget");
  const made = { steps: exists(FORGOTTEN, sequence(equal(variable(FORGOTTEN), run), forget)) };
  forgettings.set(expression, made);
  return made;
}

/**
 * The end of an ascription matched in a domain, `y |> t` after `y := e;
 * check<succeeds>{ t[y] }` (TOfTypeVD), in the verification's own code:
 * the authors skolemise it, so the value is forgotten and only "t accepts
 * it" is kept. The check just before stands behind that, so nothing is
 * relied on. In a callee's code the authors have the call `t[e]`
 * (TOfTypeXD), which is what ofType runs as.
 *
 * The skolem stands for y, so y must be a known value: an unknown in it
 * may still be bound, to different values on different alternatives,
 * which one constant does not do. Then the call t[y] runs as written. The
 * call it replaces runs t's body, which may fork, so a closure type waits
 * as a choice does.
 */
function checkedAscription(
  store: Store,
  expression: Extract<Expression, { readonly kind: "ofType" }>,
  environment: Environment,
  destination: Value,
  choiceAllowed: boolean,
): Transition | null {
  const holder = store.world;
  if (holder === null) return null;
  const value = atomCell(expression.value, environment);
  if (value === null || reachesUnknown(store, value)) return null;
  const waiting = typeWaits(store, expression.type, environment);
  if (waiting !== null) return waiting;
  const type = codeSnippet(expression.type);
  const known = atomCell(expression.type, environment);
  const builtin =
    expression.type.kind === "builtin" ||
    (known !== null && dereference(store, known).kind === "builtin");
  if (!choiceAllowed && !builtin) {
    return {
      kind: "blocked",
      blocker: {
        reason: "choice-order",
        message: `The ascription :${type} is skolemised once no earlier computation may still introduce a choice, as the call ${type}[…] it stands for would wait.`,
        variables: [],
      },
    };
  }
  const [world, id] = ascribedSkolem(holder.current, `:${type}`);
  holder.current = world;
  const input = freshVariable(store, ASSERTED, `:${type}`);
  bindVariable(store, input, { kind: "skolem", id, offset: 0n });
  return {
    kind: "progress",
    message: `Skolemise the ascription :${type}: its value is forgotten, and stands for an unknown ${type} accepts.`,
    operations: [
      {
        kind: "assume",
        check: typeCheckOf(expression.type),
        callee: `:${type}`,
        ruledOutBy: `the ascription's type ${type}`,
        environment: new Map(environment).set(ASSERTED, input.id),
        destination,
      },
    ],
  };
}

/**
 * Whether the work runs the verification's own code, which the authors
 * match as verified code (MC_InsideVerify): its body, and the closures made
 * inside the verification from terms in that body. The body of a closure
 * the program made, or of one a callee's code made, is the lambda's
 * (MC_OutsideVerify).
 */
function ownCode(calls: CallChain | null): boolean {
  if (calls === null) return false;
  if (calls.outer === null) return true;
  let root: CallChain = calls;
  while (root.outer !== null) root = root.outer;
  const closure = calls.call.inlined?.closure;
  return (
    closure !== undefined &&
    closure.inside !== undefined &&
    holds(root.call.lambda, calls.call.lambda)
  );
}

/**
 * The value an ascription's body computes, e in `y := e; check{ t[y] }`:
 * y is the ascription's own result (for a declared range, the function's
 * output name), which only it binds.
 */
function ascribedValue(body: Expression): Expression {
  let rest = body;
  while (rest.kind === "exists") rest = rest.body;
  return rest.kind === "sequence" && rest.first.kind === "equal" ? rest.first.right : body;
}

/** A type that is a name still unknown: the authors' Skolemise waits until t is a value. */
function typeWaits(store: Store, type: Atom, environment: Environment): Transition | null {
  const cell = atomCell(type, environment);
  if (cell === null) return null;
  const resolved = dereference(store, cell);
  if (resolved.kind !== "variable") return null;
  return {
    kind: "blocked",
    blocker: {
      reason: "unknown",
      message: `The ascription waits for its type ${codeSnippet(type)}.`,
      variables: [resolved.id],
    },
  };
}

/** The cell a name atom is bound to; null for any other atom. */
function atomCell(atom: Atom, environment: Environment): Value | null {
  if (atom.kind !== "variable") return null;
  const id = environment.get(atom.name);
  return id === undefined ? null : { kind: "variable", id };
}

const typeChecks = new WeakMap<Atom, Expression>();

/** `t['asserted]`, the range an unknown value is run through: one node per type atom. */
function typeCheckOf(type: Atom): Expression {
  const known = typeChecks.get(type);
  if (known !== undefined) return known;
  const check: Expression = {
    kind: "apply",
    callee: type,
    argument: { kind: "variable", name: ASSERTED },
    typeCheck: true,
    ...(type.source === undefined ? {} : { source: type.source }),
  };
  typeChecks.set(type, check);
  return check;
}

/**
 * What the function's count says of an assertion in its body, by the path
 * from the body to it. A function's count is the sum over its
 * alternatives, of the product along each: "own" where no alternative is
 * made on the way, before it or around it (a block whose earlier
 * statements cannot choose, an if's branch, a name's definition), so the
 * count is the assertion's own (whatever follows it cannot see what it
 * dropped, see openAscription); "alternative" where it is one of several
 * (a choice's branch, after a statement that may choose), each at most
 * the whole; "run" anywhere else (a for's body, a search, another
 * assertion's value), where the count says nothing of one assertion.
 */
type Count = "own" | "alternative" | "run";

const counts = new WeakMap<Lambda, Map<Expression, Count>>();

function countAt(lambda: Lambda, node: Expression): Count {
  let known = counts.get(lambda);
  if (known === undefined) {
    known = new Map();
    const found = known;
    const weaker = (count: Count): Count => (count === "own" ? "alternative" : count);
    const walk = (expression: Expression, count: Count): void => {
      if (expression.kind === "ascription" || expression.kind === "ofType") {
        found.set(expression, count);
      }
      switch (expression.kind) {
        case "exists":
          return walk(expression.body, count);
        case "sequence":
          walk(expression.first, count);
          return walk(
            expression.second,
            expressionMayChoose(expression.first) ? weaker(count) : count,
          );
        case "equal":
          return walk(expression.right, count);
        case "if":
          walk(expression.condition, "run");
          walk(expression.thenBody, count);
          return walk(expression.elseBody, count);
        case "choice":
          walk(expression.left, weaker(count));
          return walk(expression.right, weaker(count));
        case "lambda":
          // A nested function's body has a count of its own.
          return;
        default:
          for (const part of subexpressions(expression)) walk(part, "run");
      }
    };
    // The count is per alternative of the parameter's matches: they do not weaken it.
    const { matches, rest } = bodySpine(lambda.body, lambda.declared?.domain ?? 0);
    for (const match of matches) walk(match, "run");
    walk(rest, "own");
    counts.set(lambda, found);
  }
  return known.get(node) ?? "run";
}

const contents = new WeakMap<Lambda, WeakSet<Expression>>();

/** Whether the node is part of the function term, its nested functions included. */
function holds(lambda: Lambda, node: Expression): boolean {
  let nodes = contents.get(lambda);
  if (nodes === undefined) {
    const found = new WeakSet<Expression>();
    const pending: Expression[] = [lambda.body];
    for (let next = pending.pop(); next !== undefined; next = pending.pop()) {
      found.add(next);
      pending.push(...subexpressions(next));
    }
    nodes = found;
    contents.set(lambda, nodes);
  }
  return nodes.has(node);
}
