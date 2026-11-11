import {
  bodySpine,
  checkedBody,
  contractCall,
  freeVariables,
  isTypeName,
  patternNames,
  patternText,
  splitCondition,
  unreachable,
} from "./ast.ts";
import type {
  ArithmeticOperator,
  Atom,
  ComparisonOperator,
  Expression,
  Pattern,
  EffectName,
  TypeName,
} from "./ast.ts";
import type {
  Call,
  CallChain,
  Declaration,
  Environment,
  Lambda,
  Operation,
  RefId,
  Transition,
  Value,
  Variable,
  VariableId,
} from "./runtime.ts";
import { ask, computedInteger, everyKind, integerTerm, relying, resultSkolem } from "./world.ts";
import type { Kind, Question } from "./world.ts";
import type { Comparison } from "./solver.ts";
import { codeSnippet, isMultiTuple, showDestination } from "./describe.ts";
import { bindVariable, dereference, formatValue, freshVariable, refName } from "./store.ts";
import type { Store } from "./store.ts";
import { unify } from "./unification.ts";

function progress(message: string, ...operations: Operation[]): Transition {
  return { kind: "progress", message, operations };
}

/** Values of the vars a step reads, taken from the heap as the step runs. */
type Reads = ReadonlyMap<string, Value>;

function atomValue(
  atom: Atom,
  environment: Environment,
  reads: Reads,
  /** Whether the step runs inside a verification, which a closure made there records. */
  inside: boolean,
): Value {
  switch (atom.kind) {
    case "integer":
      return atom;
    case "variable": {
      const id = environment.get(atom.name);
      if (id === undefined) throw new Error(`Unbound variable: ${atom.name}`);
      return { kind: "variable", id };
    }
    case "tuple":
      return {
        kind: "tuple",
        items: atom.items.map((item) => atomValue(item, environment, reads, inside)),
      };
    case "lambda":
      return {
        kind: "closure",
        parameter: atom.parameter,
        body: atom.body,
        environment,
        lambda: atom,
        ...(inside ? { inside } : {}),
      };
    case "builtin":
      return atom;
    case "current": {
      const value = reads.get(atom.name);
      if (value === undefined) throw new Error(`The var ${atom.name} was not read.`);
      return value;
    }
    default:
      return unreachable(atom);
  }
}

/** The atoms a step resolves as it runs; a function's body waits for its calls. */
function immediateAtoms(expression: Expression): readonly Atom[] {
  switch (expression.kind) {
    case "integer":
    case "variable":
    case "tuple":
    case "lambda":
    case "builtin":
    case "current":
      return [expression];
    case "equal":
      return [expression.left];
    case "arithmetic":
    case "compare":
      return [expression.left, expression.right];
    case "apply":
      return [expression.callee, expression.argument];
    default:
      return [];
  }
}

function currentNames(atom: Atom): readonly string[] {
  switch (atom.kind) {
    case "current":
      return [atom.name];
    case "tuple":
      return atom.items.flatMap(currentNames);
    default:
      return [];
  }
}

/** The vars a step reads when it resolves its names, in source order. */
export function immediateReads(expression: Expression): readonly string[] {
  return [...new Set(immediateAtoms(expression).flatMap(currentNames))];
}

/**
 * Read each var's reference, as Verse reads a var where it is used. The step
 * runs in program order (see mayUseReferences), so it sees every earlier set.
 */
function readVars(
  store: Store,
  names: readonly string[],
  environment: Environment,
): { readonly kind: "read"; readonly values: Reads; readonly note: string } | Transition {
  const values = new Map<string, Value>();
  const notes: string[] = [];
  for (const name of names) {
    const id = environment.get(name);
    if (id === undefined) throw new Error(`Unbound variable: ${name}`);
    const reference = dereference(store, { kind: "variable", id });
    if (reference.kind === "variable") {
      return waitFor(reference, `Reading ${name} waits until its reference is known.`);
    }
    if (reference.kind !== "ref") return unsupported(`${name} is not a var.`);
    const value = store.heap.get(reference.id);
    if (value === undefined) throw new Error(`${refName(reference.id)} is missing from the heap.`);
    values.set(name, value);
    const shown = formatValue(store, value, { showInternalNames: false });
    notes.push(`${name}: ${refName(reference.id)} holds ${shown}`);
  }
  return { kind: "read", values, note: `Read ${notes.join("; ")}. ` };
}

/** A for and each of its continuations run the same search; the machine owns it. */
function iterate(
  expression: Extract<Expression, { readonly kind: "for" }>,
  environment: Environment,
  destination: Value,
): Transition {
  const { names, checks } = splitCondition(expression.condition);
  return {
    kind: "collect",
    search: { kind: "for", body: checks, declared: names, each: expression.body },
    environment,
    destination,
  };
}

function evaluate(
  store: Store,
  expression: Expression,
  environment: Environment,
  destination: Value,
): Transition {
  const names = immediateReads(expression);
  if (names.length === 0)
    return evaluateWith(store, expression, environment, destination, new Map());
  if (store.world !== null) return unmodelledReferences;
  const read = readVars(store, names, environment);
  if (read.kind !== "read") return read;
  const transition = evaluateWith(store, expression, environment, destination, read.values);
  return transition.kind === "progress"
    ? { ...transition, message: read.note + transition.message }
    : transition;
}

/** Stage 1 of docs/verify-machine.md: a verification gives up at a reference. */
const unmodelledReferences: Transition = {
  kind: "unmodelled",
  message: "Verify does not model references yet.",
};

/** The function terms with a count effect that an atom makes closures of. */
function declaredLambdas(atom: Atom): readonly Lambda[] {
  switch (atom.kind) {
    case "lambda":
      return atom.declared?.effect === undefined ? [] : [atom];
    case "tuple":
      return atom.items.flatMap(declaredLambdas);
    default:
      return [];
  }
}

/**
 * In verify mode, a step that makes a closure of a function with a declared
 * count effect also starts its verification, as the authors' MFUN sequences
 * `verify{}` before the lambda. Not inside a verification: there, as in
 * their rewriter, a function made is not verified.
 */
function withVerifications(
  store: Store,
  expression: Expression,
  environment: Environment,
  transition: Transition,
): Transition {
  if (store.world !== null || transition.kind !== "progress") return transition;
  const made = immediateAtoms(expression).flatMap(declaredLambdas);
  if (made.length === 0) return transition;
  return {
    ...transition,
    operations: [
      ...transition.operations,
      ...made.map((lambda): Operation => ({ kind: "verify", lambda, environment })),
    ],
  };
}

function evaluateWith(
  store: Store,
  expression: Expression,
  environment: Environment,
  destination: Value,
  reads: Reads,
): Transition {
  switch (expression.kind) {
    case "integer":
    case "variable":
    case "tuple":
    case "lambda":
    case "builtin":
    case "current":
      // Trace messages name the code a transition worked on, using the same
      // printer as task descriptions, and say what it turned into.
      return progress(
        `Value ${codeSnippet(expression)} must match ${showDestination(store, destination)}.`,
        {
          kind: "unify",
          left: destination,
          right: atomValue(expression, environment, reads, store.world !== null),
        },
      );
    case "exists": {
      const variable = freshVariable(store, expression.name);
      const nested = new Map(environment);
      nested.set(expression.name, variable.id);
      return progress(`Create unknown ${formatValue(store, variable)} for ${expression.name}.`, {
        kind: "evaluate",
        expression: expression.body,
        environment: nested,
        destination,
      });
    }
    case "var": {
      // The value is evaluated outside the var's scope: `var x := x + 1` uses an outer x.
      const reference = freshVariable(store, expression.name);
      const initial = freshVariable(store, "$init");
      const nested = new Map(environment);
      nested.set(expression.name, reference.id);
      return progress(
        `Declare var ${expression.name}: allocate a reference holding ${codeSnippet(expression.value)}, then run ${codeSnippet(expression.body)}.`,
        { kind: "evaluate", expression: expression.value, environment, destination: initial },
        {
          kind: "apply",
          name: "alloc",
          callee: { kind: "builtin", name: "alloc" },
          argument: initial,
          destination: reference,
        },
        { kind: "evaluate", expression: expression.body, environment: nested, destination },
      );
    }
    case "set": {
      const id = environment.get(expression.name);
      if (id === undefined) throw new Error(`Unbound variable: ${expression.name}`);
      const value = freshVariable(store, "$set");
      return progress(
        `set ${expression.name}: evaluate ${codeSnippet(expression.value)}, then write it to ${expression.name}'s reference.`,
        { kind: "evaluate", expression: expression.value, environment, destination: value },
        {
          kind: "apply",
          name: "write",
          callee: { kind: "builtin", name: "write" },
          argument: { kind: "tuple", items: [{ kind: "variable", id }, value] },
          destination,
        },
      );
    }
    case "equal": {
      const left = atomValue(expression.left, environment, reads, store.world !== null);
      // The RHS can supply or check the LHS. The result wire never cancels that work.
      return progress(
        `Equation ${codeSnippet(expression)}: evaluate ${codeSnippet(expression.right)} into ${codeSnippet(expression.left)}.`,
        { kind: "evaluate", expression: expression.right, environment, destination: left },
        { kind: "unify", left: destination, right: left },
      );
    }
    case "sequence":
      return progress(
        `Sequence: run ${codeSnippet(expression.first)} (value unused), then ${codeSnippet(expression.second)}.`,
        {
          kind: "evaluate",
          expression: expression.first,
          environment,
          destination: freshVariable(store, "$discard"),
        },
        { kind: "evaluate", expression: expression.second, environment, destination },
      );
    case "choice":
      return progress(`Choice ${codeSnippet(expression)} becomes a fork task.`, {
        kind: "choose",
        alternatives: [expression.left, expression.right].map((alternative) => [
          { kind: "evaluate", expression: alternative, environment, destination },
        ]),
      });
    case "one":
    case "all":
      // The machine owns and budgets the nested search.
      return {
        kind: "collect",
        search: { kind: expression.kind, body: expression.body },
        environment,
        destination,
      };
    case "check":
      // Essential Verse's check<fx>{e} is a primitive applied to all{e}.
      return {
        kind: "collect",
        search: { kind: "check", effect: expression.effect, body: expression.body },
        environment,
        destination,
      };
    case "if": {
      const { names, checks } = splitCondition(expression.condition);
      return {
        kind: "collect",
        search: {
          kind: "if",
          body: checks,
          declared: names,
          thenBody: expression.thenBody,
          elseBody: expression.elseBody,
        },
        environment,
        destination,
      };
    }
    case "for":
      return iterate(expression, environment, destination);
    case "fail":
      return { kind: "failure", message: "fail: this branch has no result." };
    case "arithmetic":
    case "compare":
      return progress(`Resolve names in ${codeSnippet(expression)}.`, {
        ...expression,
        left: atomValue(expression.left, environment, reads, store.world !== null),
        right: atomValue(expression.right, environment, reads, store.world !== null),
        destination,
      });
    case "apply":
      return progress(`Resolve names in ${codeSnippet(expression)}.`, {
        kind: "apply",
        name:
          expression.callee.kind === "variable"
            ? expression.callee.name
            : codeSnippet(expression.callee),
        callee: atomValue(expression.callee, environment, reads, store.world !== null),
        argument: atomValue(expression.argument, environment, reads, store.world !== null),
        destination,
      });
    default:
      return unreachable(expression);
  }
}

function calculate(operator: ArithmeticOperator, left: bigint, right: bigint): bigint {
  switch (operator) {
    case "+":
      return left + right;
    case "-":
      return left - right;
    case "*":
      return left * right;
    default:
      return unreachable(operator);
  }
}

function compare(operator: ComparisonOperator, left: bigint, right: bigint): boolean {
  switch (operator) {
    case "<":
      return left < right;
    case "<=":
      return left <= right;
    case ">":
      return left > right;
    case ">=":
      return left >= right;
    default:
      return unreachable(operator);
  }
}

function executePrimitive(
  store: Store,
  operation: Extract<Operation, { kind: "arithmetic" | "compare" }>,
): Transition {
  const left = dereference(store, operation.left);
  const right = dereference(store, operation.right);
  if (left.kind === "variable" || right.kind === "variable") {
    return {
      kind: "blocked",
      blocker: {
        reason: "unknown",
        message: `${operation.operator} needs two known integer operands.`,
        variables: [left, right].flatMap((value) => (value.kind === "variable" ? [value.id] : [])),
      },
    };
  }
  if (left.kind === "skolem" || right.kind === "skolem") {
    return executeOnSkolems(store, operation, left, right);
  }
  if (left.kind !== "integer" || right.kind !== "integer") {
    return {
      kind: "blocked",
      blocker: {
        reason: "unsupported",
        message: `${operation.operator} only accepts integers.`,
        variables: [],
      },
    };
  }

  if (operation.kind === "arithmetic") {
    const result = calculate(operation.operator, left.value, right.value);
    return progress(`Calculate ${left.value} ${operation.operator} ${right.value} = ${result}.`, {
      kind: "unify",
      left: operation.destination,
      right: { kind: "integer", value: result },
    });
  }
  if (!compare(operation.operator, left.value, right.value)) {
    return {
      kind: "failure",
      message: `Comparison ${left.value} ${operation.operator} ${right.value} failed.`,
    };
  }
  // Like VC's gt, successful comparisons return their left operand, not a boolean.
  return progress(
    `${left.value} ${operation.operator} ${right.value} holds; its result is ${left.value}.`,
    {
      kind: "unify",
      left: operation.destination,
      right: left,
    },
  );
}

type KnownInteger = Extract<Value, { kind: "skolem" | "integer" }>;

/** `a > b` as the solver's comparison, which has only `<` and `<=`. */
function comparisonOf(
  operator: ComparisonOperator,
  left: KnownInteger,
  right: KnownInteger,
): Comparison {
  const [a, b] = [integerTerm(left), integerTerm(right)];
  switch (operator) {
    case "<":
      return { left: a, relation: "<", right: b };
    case "<=":
      return { left: a, relation: "<=", right: b };
    case ">":
      return { left: b, relation: "<", right: a };
    case ">=":
      return { left: b, relation: "<=", right: a };
    default:
      return unreachable(operator);
  }
}

/**
 * Arithmetic or a comparison with a skolem operand, inside a verification:
 * the authors' reduceVerifyOpGV. Each operand must be an integer, as for
 * known values: where the world does not say, it splits on that first, and
 * the copy where it is not one waits forever, as `1 + ()` does. A comparison
 * then holds or fails as the assumptions say, or the world splits on it.
 * `x + 1` stays a term the facts understand; any other result is a new
 * integer skolem with the bounds its operands' bounds imply.
 *
 * Each answer is the kind of transition the known values give: blocked for
 * an operand that is not an integer, failure or progress for a comparison,
 * progress for arithmetic.
 */
function executeOnSkolems(
  store: Store,
  operation: Extract<Operation, { kind: "arithmetic" | "compare" }>,
  left: Value,
  right: Value,
): Transition {
  if (store.world === null) throw new Error("A skolem exists only inside a verification.");
  const holder = store.world;
  const notIntegers: Transition = {
    kind: "blocked",
    blocker: {
      reason: "unsupported",
      message: `${operation.operator} only accepts integers.`,
      variables: [],
    },
  };
  for (const operand of [left, right]) {
    if (operand.kind === "integer") continue;
    if (operand.kind !== "skolem") return notIntegers;
    const question: Question = { kind: "is", skolem: operand.id, is: "int" };
    const answer = ask(holder.current, question);
    if (answer === "unknown") return { kind: "assume", question };
    if (answer === "false") return notIntegers;
  }
  if (
    (left.kind !== "skolem" && left.kind !== "integer") ||
    (right.kind !== "skolem" && right.kind !== "integer")
  ) {
    return notIntegers;
  }
  const show = (value: Value): string => formatValue(store, value);
  const text = `${show(left)} ${operation.operator} ${show(right)}`;
  if (operation.kind === "compare") {
    const question: Question = {
      kind: "compare",
      comparison: comparisonOf(operation.operator, left, right),
    };
    const answer = ask(holder.current, question);
    if (answer === "unknown") return { kind: "assume", question };
    if (answer === "false") {
      return {
        kind: "failure",
        message: `Comparison ${text} failed: the assumptions rule it out.`,
      };
    }
    return progress(`${text} holds under the assumptions; its result is ${show(left)}.`, {
      kind: "unify",
      left: operation.destination,
      right: left,
    });
  }
  const exact = exactArithmetic(operation.operator, left, right);
  let result: Value;
  if (exact !== null) {
    result = exact;
  } else {
    const [world, computed] = computedInteger(holder.current, `(${text})`, {
      operator: operation.operator,
      left: integerTerm(left),
      right: integerTerm(right),
    });
    holder.current = world;
    result = computed;
  }
  return progress(`Calculate ${text} = ${show(result)}.`, {
    kind: "unify",
    left: operation.destination,
    right: result,
  });
}

/** Arithmetic whose result is a constant or a skolem plus a constant; null otherwise. */
function exactArithmetic(
  operator: ArithmeticOperator,
  left: KnownInteger,
  right: KnownInteger,
): KnownInteger | null {
  if (left.kind === "integer" && right.kind === "integer") {
    return { kind: "integer", value: calculate(operator, left.value, right.value) };
  }
  switch (operator) {
    case "+":
      if (left.kind === "skolem" && right.kind === "integer") {
        return { ...left, offset: left.offset + right.value };
      }
      if (left.kind === "integer" && right.kind === "skolem") {
        return { ...right, offset: right.offset + left.value };
      }
      return null;
    case "-":
      if (left.kind === "skolem" && right.kind === "integer") {
        return { ...left, offset: left.offset - right.value };
      }
      if (left.kind === "skolem" && right.kind === "skolem" && left.id === right.id) {
        return { kind: "integer", value: left.offset - right.offset };
      }
      return null;
    case "*": {
      const [known, other] = left.kind === "integer" ? [left, right] : [right, left];
      if (known.kind !== "integer") return null;
      if (known.value === 0n) return known;
      return known.value === 1n ? other : null;
    }
    default:
      return unreachable(operator);
  }
}

function apply(
  store: Store,
  operation: Extract<Operation, { kind: "apply" }>,
  effectWait: string | null,
  inside: VerifyContext,
): Transition {
  const callee = dereference(store, operation.callee);
  switch (callee.kind) {
    case "variable":
      return {
        kind: "blocked",
        blocker: {
          reason: "unknown",
          message: "Application waits for its function or tuple.",
          variables: [callee.id],
        },
      };
    case "integer":
      return {
        kind: "blocked",
        blocker: {
          reason: "unsupported",
          message: "An integer cannot be applied as a function.",
          variables: [],
        },
      };
    case "builtin":
      return isTypeName(callee.name)
        ? checkType(store, callee.name, operation)
        : useReference(store, callee.name, operation, effectWait);
    case "ref":
      return {
        kind: "blocked",
        blocker: {
          reason: "unsupported",
          message: "A reference cannot be applied as a function; read it first.",
          variables: [],
        },
      };
    case "closure": {
      // Inside a verification a call may be taken by what its function declares.
      const taken = store.world === null ? null : declarationAt(store, callee, operation, inside);
      if (taken !== null) {
        return "kind" in taken ? taken : callByDeclaration(store, operation, callee, taken);
      }
      const environment = new Map(callee.environment);
      const created: Variable[] = [];
      const call = callLabel(store, operation);
      // Parameters belong to the call they are created for, not to its caller.
      const parameter = instantiatePattern(store, callee.parameter, environment, created, call);
      const shown = created.map((variable) => formatValue(store, variable)).join(", ");
      const text =
        created.length === 0
          ? "the argument must be ()"
          : `create ${created.length === 1 ? "parameter" : "parameters"} ${shown}`;
      return progress(
        `Call function ${patternText(callee.parameter)} => …: ${text}.`,
        { kind: "unify", left: parameter, right: operation.argument },
        {
          kind: "evaluate",
          expression: callee.body,
          environment,
          destination: operation.destination,
          frame: call,
          // An inlined call is on the chain of the work it becomes.
          ...(store.world === null || callee.lambda === undefined
            ? {}
            : { call: { lambda: callee.lambda } }),
        },
      );
    }
    case "skolem":
      // Only a contract's wrapper says what an unknown function does (callByDeclaration).
      return {
        kind: "unmodelled",
        message:
          "Verify does not model a call to an unknown value with no function type: it may be a function of any effect, a tuple, or neither.",
      };
    case "tuple": {
      const index = dereference(store, operation.argument);
      if (index.kind === "skolem") {
        const selected = selectBySkolem(store, operation, callee.items, index);
        if (selected !== null) return selected;
      }
      if (index.kind === "integer") {
        // Check bounds as bigint before conversion; arbitrarily large indices must not round.
        if (index.value < 0n || index.value >= BigInt(callee.items.length)) {
          return { kind: "failure", message: "Tuple index is out of bounds." };
        }
        const item = callee.items[Number(index.value)];
        if (item === undefined) throw new Error("A checked tuple index must exist.");
        return progress(`Select item ${index.value} of ${formatValue(store, callee)}.`, {
          kind: "unify",
          left: operation.destination,
          right: item,
        });
      }
      return progress(`Unknown index: fork over ${callee.items.length} positions in order.`, {
        kind: "choose",
        alternatives: callee.items.map((item, position) => [
          {
            kind: "unify",
            left: operation.argument,
            right: { kind: "integer", value: BigInt(position) },
          },
          { kind: "unify", left: operation.destination, right: item },
        ]),
      });
    }
    default:
      return unreachable(callee);
  }
}

/**
 * `t[i]` with a skolem index, inside a verification. An integer index
 * selects its item or fails out of bounds, so the world is asked, position
 * by position, whether the index is that one, splitting where it does not
 * say. An index that is not an integer is null here: the caller treats it as
 * any index that is not a known integer, with a choice over the positions,
 * each of which then fails. Failing at once would be the same outcome but
 * another kind of step: a choice waits behind earlier work that may choose,
 * and a world that waits forever there is stuck, not failed.
 */
function selectBySkolem(
  store: Store,
  operation: Extract<Operation, { kind: "apply" }>,
  items: readonly Value[],
  index: Extract<Value, { kind: "skolem" }>,
): Transition | null {
  if (store.world === null) throw new Error("A skolem exists only inside a verification.");
  const world = store.world.current;
  const integer: Question = { kind: "is", skolem: index.id, is: "int" };
  const known = ask(world, integer);
  if (known === "unknown") return { kind: "assume", question: integer };
  if (known === "false") return null;
  for (const [position, item] of items.entries()) {
    const question: Question = {
      kind: "compare",
      comparison: {
        left: integerTerm(index),
        relation: "=",
        right: { variable: null, offset: BigInt(position) },
      },
    };
    const answer = ask(world, question);
    if (answer === "unknown") return { kind: "assume", question };
    if (answer === "true") {
      return progress(`Select item ${position} of ${formatValue(store, operation.callee)}.`, {
        kind: "unify",
        left: operation.destination,
        right: item,
      });
    }
  }
  return { kind: "failure", message: "Tuple index is out of bounds." };
}

/**
 * What verify knows, at a step inside a verification, beyond the store: the
 * calls the step's work runs inside, and what the analysis proved of
 * functions (docs/verify-machine.md, "Calls").
 */
export interface VerifyContext {
  readonly calls: CallChain | null;
  /**
   * The kinds a function term's results have on any ground argument of its
   * domain, as the analysis proved them; null when it proved nothing.
   */
  readonly summaries: ((lambda: Lambda) => ReadonlySet<Kind> | null) | null;
  /** For the rest of a call taken by declaration: its parameter's matches still run. */
  readonly domainPending: boolean;
}

const outsideVerify: VerifyContext = { calls: null, summaries: null, domainPending: false };

function onChain(calls: CallChain | null, lambda: Lambda): boolean {
  for (let link = calls; link !== null; link = link.outer) {
    if (link.call.lambda === lambda) return true;
  }
  return false;
}

/** A call taken by declaration: what stands for the body, and how many statements match the parameter. */
interface Taken {
  readonly lambda: Lambda;
  readonly declaration: Declaration;
  readonly domain: number;
}

/**
 * Whether a call inside a verification is taken by what its function
 * declares, instead of running the body; null to run it (inlined).
 *
 * - A contract's wrapper around an unknown function: by the function type's
 *   count and range, which the unknown function is assumed to keep.
 * - A declared range and count: as the authors' Skolemise. The caller is
 *   checked against the declaration; the callee's own verification checks
 *   the declaration.
 * - A function already being run here (recursion): by its declared count,
 *   which holds by induction over finished runs, and the kinds the analysis
 *   proved of its results.
 *
 * A declaration is only as good as the verification behind it, which is of
 * the closures the program's own run makes, on a known argument. So a
 * closure made inside this verification is never taken by its term's
 * declaration, and neither is a call whose argument, or whose function's
 * captures, hold an unknown when the call is made: the body may bind it,
 * and no declaration says so. Such a call is run (inlined), which is exact;
 * if it re-enters a function, running it would not end, and the verdict is
 * unknown, as it is wherever recursion has no declared count or summary.
 */
function declarationAt(
  store: Store,
  callee: Extract<Value, { kind: "closure" }>,
  operation: Extract<Operation, { kind: "apply" }>,
  inside: VerifyContext,
): Taken | Extract<Transition, { kind: "unmodelled" | "progress" | "blocked" }> | null {
  const { lambda } = callee;
  if (lambda === undefined) return null;
  const effect = lambda.declared?.effect;
  const known = !reachesUnknown(store, callee) && !reachesUnknown(store, operation.argument);
  // A call that can be neither run nor taken by declaration, for an unknown
  // it holds. Reached first with the unknown, it waits, marked: the body
  // would have run with it. Should the unknown come, what the body did with
  // it meanwhile is not known, and the world is given up.
  const withUnknown = (
    what: string,
  ): Extract<Transition, { kind: "unmodelled" | "progress" | "blocked" }> => {
    if (operation.late !== true) {
      return {
        kind: "progress",
        message: `This ${what} holds an unknown: it cannot be taken by declaration.`,
        operations: [{ ...operation, late: true }],
      };
    }
    if (known) {
      return {
        kind: "unmodelled",
        message: `Verify does not model a ${what} that held an unknown when it was reached: its body may have bound it before the rest did.`,
      };
    }
    return {
      kind: "blocked",
      blocker: {
        reason: "unknown",
        message: `This ${what} holds an unknown, which no declaration speaks of.`,
        variables: [],
      },
    };
  };
  const contract = contractCall(lambda);
  if (contract !== null && effect !== undefined && lambda.declared !== undefined) {
    const id =
      contract.wrapped.kind === "variable"
        ? callee.environment.get(contract.wrapped.name)
        : undefined;
    const wrapped = id === undefined ? null : dereference(store, { kind: "variable", id });
    if (wrapped?.kind === "skolem") {
      if (!known || operation.late === true) return withUnknown("call to an unknown function");
      const { input, check } = contract;
      return {
        lambda,
        declaration: { effect, range: { input, check }, kinds: everyKind },
        domain: lambda.declared.domain,
      };
    }
  }
  const reentrant = onChain(inside.calls, lambda);
  const trusted = known && callee.inside !== true;
  if (!reentrant) {
    if (!trusted || lambda.range === undefined || effect === undefined) return null;
    const { input, check, domain } = lambda.range;
    return { lambda, declaration: { effect, range: { input, check }, kinds: everyKind }, domain };
  }
  const unfolds = (why: string): Extract<Transition, { kind: "unmodelled" }> => ({
    kind: "unmodelled",
    message: `Verify does not unfold recursion, and ${why}.`,
  });
  if (callee.inside === true) {
    return unfolds(
      "this recursive function is made inside the verification, where no verification checks its declaration",
    );
  }
  if (!known || operation.late === true) return withUnknown("recursive call");
  if (effect === undefined || lambda.declared === undefined) {
    return unfolds("this recursive function declares no count effect to take its call by");
  }
  if (lambda.range !== undefined) {
    const { input, check, domain } = lambda.range;
    return { lambda, declaration: { effect, range: { input, check }, kinds: everyKind }, domain };
  }
  const kinds = inside.summaries?.(lambda) ?? null;
  if (kinds === null) {
    return unfolds("the analysis has no summary of this recursive function's results");
  }
  return { lambda, declaration: { effect, range: null, kinds }, domain: lambda.declared.domain };
}

/**
 * A call taken by declaration (the authors' Skolemise): the parameter is
 * matched and its domain statements run for real, so an argument outside the
 * domain is still found; the rest of the body is replaced by `opaque` work,
 * which waits for those matches.
 */
function callByDeclaration(
  store: Store,
  operation: Extract<Operation, { kind: "apply" }>,
  callee: Extract<Value, { kind: "closure" }>,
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
  return progress(
    `Call ${name} by its declaration: match the parameter, then take its ${declaration.range === null ? "declared effect" : "declared effect and range"} for the body.`,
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
  );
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
    case "closure": {
      const names = resolved.lambda === undefined ? null : freeVariables(resolved.lambda);
      return [...resolved.environment].some(
        ([name, id]) =>
          (names === null || names.has(name)) &&
          reachesUnknown(store, { kind: "variable", id }, seen),
      );
    }
    case "integer":
    case "builtin":
    case "ref":
    case "skolem":
      return false;
    default:
      return unreachable(resolved);
  }
}

/**
 * The rest of a call taken by declaration. It waits for the parameter's
 * matches, so that a call outside the domain fails as it would, before the
 * declaration is used. Then it fails or returns as declared:
 * `<decides>` splits the world on which. The result is a new skolem; a
 * declared range is run on it, as an assumption (see the assume search).
 */
function finishByDeclaration(
  store: Store,
  operation: Extract<Operation, { kind: "opaque" }>,
  inside: VerifyContext,
): Transition {
  if (store.world === null) throw new Error("A call is taken by declaration only in a verify.");
  const holder = store.world;
  const { declaration } = operation;
  // Named as the call reads now that its argument is known: `g[x]`.
  const name = callLabel(store, operation);
  if (inside.domainPending) {
    return {
      kind: "blocked",
      blocker: {
        reason: "unknown",
        message: `${name} is taken by its declaration once its parameter's matches are done.`,
        variables: [],
      },
    };
  }
  const callee = operation.call.lambda;
  if (declaration.effect === "fails" || declaration.kinds.size === 0) {
    holder.current = relying(holder.current, callee);
    // No finished run of the callee has a result: declared so, or found so by the analysis.
    return declaration.effect === "succeeds"
      ? {
          kind: "discharge",
          message: `${name} is declared <succeeds>, yet the analysis finds no result for it: no finished run comes here.`,
        }
      : { kind: "failure", message: `${name} fails: its function gives no result.` };
  }
  if (operation.result === null) {
    const [world, result] = resultSkolem(holder.current, name, declaration.kinds, callee);
    holder.current = world;
    return progress(
      `${name} is not run: its result, if it has one, is an unknown its declaration describes.`,
      { ...operation, result },
    );
  }
  if (declaration.effect === "decides") {
    const question: Question = { kind: "returns", skolem: operation.result };
    const answer = ask(holder.current, question);
    if (answer === "unknown") return { kind: "assume", question };
    if (answer === "false") {
      return { kind: "failure", message: `${name} fails here, as <decides> allows.` };
    }
  }
  const result: Value = { kind: "skolem", id: operation.result, offset: 0n };
  if (declaration.range === null) {
    return progress(`${name} returns as declared: an unknown result.`, {
      kind: "unify",
      left: operation.destination,
      right: result,
    });
  }
  const input = freshVariable(store, declaration.range.input, name);
  bindVariable(store, input, result);
  return progress(`${name} returns as declared: its range holds of the unknown result.`, {
    kind: "assume",
    check: declaration.range.check,
    environment: new Map(operation.environment).set(declaration.range.input, input.id),
    destination: operation.destination,
  });
}

/** What a value is, for type checks: `3 is not a tuple`. */
function kindOf(value: Exclude<Value, Variable>): string {
  switch (value.kind) {
    case "integer":
      return "an integer";
    case "tuple":
      return "a tuple";
    case "closure":
    case "builtin":
      return "a function";
    case "ref":
      return "a reference";
    case "skolem":
      return "an unknown value";
    default:
      return unreachable(value);
  }
}

/**
 * `int[x]` returns x when x is an integer and fails otherwise; `tuple[x]` does
 * the same for tuples. While x is unknown the check waits, like `isInt[y]` in
 * the Verse lecture notes: it neither fails nor guesses an integer, and later
 * work, such as an index lookup, may supply one.
 *
 * A type is a visible partial identity, as Essential Verse's prelude defines
 * `int = λp. isInt[p]; p`: an unknown x is returned at once, and only the check
 * waits. So `y := int[x]; y = 3` gives x the value 3, where waiting for x
 * before returning would leave both unknown. The waiting check is `int[x]`
 * again, marked as returned so that it only checks once x is known.
 */
function checkType(
  store: Store,
  type: TypeName,
  operation: Extract<Operation, { kind: "apply" }>,
): Transition {
  const argument = dereference(store, operation.argument);
  const shown = showDestination(store, operation.argument);
  if (argument.kind === "variable") {
    const destination = dereference(store, operation.destination);
    if (destination.kind !== "variable" || destination.id !== argument.id) {
      return progress(
        `${type} returns ${shown} now; its check waits until ${shown} is known.`,
        { kind: "unify", left: operation.destination, right: argument },
        { ...operation, destination: argument, returned: true },
      );
    }
    return {
      kind: "blocked",
      blocker: {
        reason: "unknown",
        message: `${type} waits until its argument is known.`,
        variables: [argument.id],
      },
    };
  }
  const wanted = type === "int" ? "integer" : "tuple";
  if (argument.kind === "skolem") {
    // Inside a verification the world says what the skolem is, or splits on it.
    if (store.world === null) throw new Error("A skolem exists only inside a verification.");
    const question: Question = { kind: "is", skolem: argument.id, is: type };
    const answer = ask(store.world.current, question);
    if (answer === "unknown") return { kind: "assume", question };
    if (answer === "false") {
      return {
        kind: "failure",
        message: `${type} fails: ${shown} is not ${wanted === "integer" ? "an integer" : "a tuple"}.`,
      };
    }
  } else if (argument.kind !== wanted) {
    return { kind: "failure", message: `${type} fails: ${shown} is ${kindOf(argument)}.` };
  }
  // A check that waited has already returned its argument. Unifying a tuple
  // with itself would compare its items, which may be unknown or functions,
  // so only the shape check remains.
  if (operation.returned === true) {
    return progress(`${type} holds: ${shown} is ${kindOf(argument)}.`);
  }
  // A tuple's items may still be unknown: only its shape matters here.
  return progress(`${type} holds: ${shown} is ${kindOf(argument)}, so the check returns it.`, {
    kind: "unify",
    left: operation.destination,
    right: argument,
  });
}

function waitFor(variable: Variable, message: string): Transition {
  return { kind: "blocked", blocker: { reason: "unknown", message, variables: [variable.id] } };
}

function unsupported(message: string): Transition {
  return { kind: "blocked", blocker: { reason: "unsupported", message, variables: [] } };
}

/**
 * VC Appendix F's alloc, read and write. Like its store contexts, which let a
 * store operation run only when no other one is to its left, the machine runs
 * them in program order: one waits while earlier work may still use references.
 * Values may contain unknowns; only the reference itself must be known.
 */
function useReference(
  store: Store,
  name: EffectName,
  operation: Extract<Operation, { kind: "apply" }>,
  effectWait: string | null,
): Transition {
  if (store.world !== null) return unmodelledReferences;
  if (effectWait !== null) {
    return {
      kind: "blocked",
      blocker: {
        reason: "effect-order",
        message: `${name} ${effectWait}`,
        variables: [],
      },
    };
  }
  const show = (value: Value): string => formatValue(store, value, { showInternalNames: false });
  // The reference's id, or why the operation cannot run yet.
  const target = (value: Value): RefId | Transition => {
    const resolved = dereference(store, value);
    if (resolved.kind === "variable") {
      return waitFor(resolved, `${name} waits until its reference is known.`);
    }
    if (resolved.kind !== "ref")
      return unsupported(`${name} needs a reference, not ${show(resolved)}.`);
    return resolved.id;
  };
  switch (name) {
    case "alloc": {
      const id = store.refs.next++;
      store.heap.set(id, operation.argument);
      store.written.add(id);
      return progress(`Allocate ${refName(id)} holding ${show(operation.argument)}.`, {
        kind: "unify",
        left: operation.destination,
        right: { kind: "ref", id },
      });
    }
    case "read": {
      const ref = target(operation.argument);
      if (typeof ref !== "number") return ref;
      const value = store.heap.get(ref);
      if (value === undefined) throw new Error(`${refName(ref)} is missing from the heap.`);
      return progress(`Read ${refName(ref)}: it holds ${show(value)}.`, {
        kind: "unify",
        left: operation.destination,
        right: value,
      });
    }
    case "write": {
      const argument = dereference(store, operation.argument);
      if (argument.kind === "variable") {
        return waitFor(argument, "write waits until its argument is known.");
      }
      const [reference, value] = argument.kind === "tuple" ? argument.items : [];
      if (argument.kind !== "tuple" || argument.items.length !== 2 || !reference || !value) {
        return unsupported("write takes a reference and a value: write(r, v).");
      }
      const ref = target(reference);
      if (typeof ref !== "number") return ref;
      const old = store.heap.get(ref);
      if (old === undefined) throw new Error(`${refName(ref)} is missing from the heap.`);
      store.heap.set(ref, value);
      store.written.add(ref);
      return progress(`Write ${show(value)} to ${refName(ref)}, replacing ${show(old)}.`, {
        kind: "unify",
        left: operation.destination,
        right: { kind: "tuple", items: [] },
      });
    }
    default:
      return unreachable(name);
  }
}

/**
 * `fact[2]` or `add[1, 2]`: the callee's name and its argument when the call
 * starts. The frame is the plain call f[x], which f(x) runs inside its check.
 */
function callLabel(
  store: Store,
  operation: Pick<Extract<Operation, { kind: "apply" }>, "name" | "argument">,
): string {
  const show = (value: Value): string => formatValue(store, value, { showInternalNames: false });
  const argument = dereference(store, operation.argument);
  const inside =
    argument.kind === "tuple" && isMultiTuple(argument)
      ? argument.items.map(show).join(", ")
      : show(operation.argument);
  return `${operation.name}[${inside}]`;
}

/** Fresh variables for the names a parameter pattern binds, shaped like the pattern. */
function instantiatePattern(
  store: Store,
  pattern: Pattern,
  environment: Map<string, VariableId>,
  created: Variable[],
  call: string,
): Value {
  if (pattern.kind === "tuple") {
    return {
      kind: "tuple",
      items: pattern.items.map((item) =>
        instantiatePattern(store, item, environment, created, call),
      ),
    };
  }
  const variable = freshVariable(store, pattern.name, call);
  environment.set(pattern.name, variable.id);
  created.push(variable);
  return variable;
}

export const EARLIER_WORK_WAIT = "waits its turn: earlier work may still use references.";

/** Whether earlier, unfinished work may still fork, or use references. */
export interface OrderBarriers {
  readonly choiceAllowed: boolean;
  readonly effectAllowed: boolean;
  /** Why references must wait, completing "write …"; the default is earlier work. */
  readonly effectWait?: string;
  /** Verify mode: making a function with a declared count effect also verifies it. */
  readonly verify?: boolean;
  /** For a step inside a verification. */
  readonly inside?: VerifyContext;
}

export function executeOperation(
  store: Store,
  operation: Operation,
  {
    choiceAllowed,
    effectAllowed,
    effectWait: reason,
    verify = false,
    inside = outsideVerify,
  }: OrderBarriers,
): Transition {
  const effectWait = effectAllowed ? null : (reason ?? EARLIER_WORK_WAIT);
  switch (operation.kind) {
    case "evaluate": {
      const reads = immediateReads(operation.expression);
      if (reads.length > 0 && store.world !== null) return unmodelledReferences;
      if (reads.length > 0 && effectWait !== null) {
        return {
          kind: "blocked",
          blocker: {
            reason: "effect-order",
            message: `Reading ${reads.join(", ")} ${effectWait}`,
            variables: [],
          },
        };
      }
      const transition = evaluate(
        store,
        operation.expression,
        operation.environment,
        operation.destination,
      );
      return verify
        ? withVerifications(store, operation.expression, operation.environment, transition)
        : transition;
    }
    case "unify":
      return unify(store, operation.left, operation.right);
    case "arithmetic":
    case "compare":
      return executePrimitive(store, operation);
    case "apply":
      return apply(store, operation, effectWait, inside);
    case "opaque":
      return finishByDeclaration(store, operation, inside);
    case "assume":
      return {
        kind: "collect",
        search: { kind: "assume", body: operation.check },
        environment: operation.environment,
        destination: operation.destination,
      };
    case "choose":
      if (!choiceAllowed) {
        return {
          kind: "blocked",
          blocker: {
            reason: "choice-order",
            message: "An earlier computation may still introduce a choice.",
            variables: [],
          },
        };
      }
      if (operation.alternatives.length === 0) {
        return { kind: "failure", message: "There are no alternatives." };
      }
      return { kind: "fork", alternatives: operation.alternatives };
    case "for-next":
      return iterate(operation.expression, operation.environment, operation.destination);
    case "verify": {
      const checked = checkedBody(operation.lambda);
      if (checked === null) return progress("No count effect is declared: nothing to verify.");
      return {
        kind: "collect",
        search: {
          kind: "verify",
          lambda: operation.lambda,
          body: checked.body,
          declared: patternNames(operation.lambda.parameter),
        },
        environment: operation.environment,
        // A verification gives the program no value.
        destination: { kind: "tuple", items: [] },
      };
    }
    default:
      return unreachable(operation);
  }
}

/** The built-in a call applies, once known. Bindings only grow, so it never changes. */
function calledBuiltin(
  store: Store,
  operation: Extract<Operation, { kind: "apply" }>,
): EffectName | TypeName | null {
  const callee = dereference(store, operation.callee);
  return callee.kind === "builtin" ? callee.name : null;
}

/** A conservative barrier preserves the order of choices hidden inside unresolved calls. */
export function mayChoose(store: Store, operation: Operation): boolean {
  switch (operation.kind) {
    case "choose":
      return true;
    case "apply":
      // A built-in never chooses, even through a name like `t := int`; any
      // other callee, including one still unknown, might be a function that does.
      return calledBuiltin(store, operation) === null;
    case "evaluate":
      return expressionMayChoose(operation.expression);
    case "for-next":
      return expressionMayChoose(operation.expression);
    case "unify":
    case "arithmetic":
    case "compare":
    // A verification is hypothetical: it never forks or touches the program's heap.
    case "verify":
    // A call taken by declaration gives one result at most, and its range one.
    case "opaque":
    case "assume":
      return false;
    default:
      return unreachable(operation);
  }
}

/**
 * The same kind of barrier for references: work that may still allocate, read
 * or write one, so later reference operations must wait for it. Reads count
 * too, since a read moved past an earlier write would see the old value.
 */
export function mayUseReferences(store: Store, operation: Operation): boolean {
  switch (operation.kind) {
    case "choose":
      return operation.alternatives.some((work) =>
        work.some((alternative) => mayUseReferences(store, alternative)),
      );
    case "apply": {
      const builtin = calledBuiltin(store, operation);
      if (builtin !== null) return !isTypeName(builtin);
      // A tuple lookup or an integer never runs code; a function might, and
      // so might the unknown value of a verification.
      const callee = dereference(store, operation.callee);
      return callee.kind === "closure" || callee.kind === "variable" || callee.kind === "skolem";
    }
    case "evaluate":
      return expressionMayUseReferences(operation.expression);
    case "for-next":
      return expressionMayUseReferences(operation.expression);
    case "unify":
    case "arithmetic":
    case "compare":
    case "verify":
    case "opaque":
    case "assume":
      return false;
    default:
      return unreachable(operation);
  }
}

/**
 * Work a fork's check may try ahead of it (see failureAhead in the machine). It
 * never forks, calls a function, starts a search or uses a reference, so it
 * finishes in a few steps, and a failure it finds is a failure under any
 * further bindings.
 */
export function runsBeforeFork(store: Store, operation: Operation): boolean {
  switch (operation.kind) {
    case "unify":
    case "arithmetic":
    case "compare":
      return true;
    case "choose":
    case "for-next":
    case "verify":
    case "opaque":
    case "assume":
      return false;
    case "apply": {
      // A type check is as simple as a comparison.
      const builtin = calledBuiltin(store, operation);
      return builtin !== null && isTypeName(builtin);
    }
    case "evaluate":
      switch (operation.expression.kind) {
        case "one":
        case "all":
        case "check":
        case "if":
        case "for":
          return false;
        default:
          return true;
      }
    default:
      return unreachable(operation);
  }
}

function expressionMayChoose(expression: Expression): boolean {
  switch (expression.kind) {
    case "choice":
      return true;
    case "apply":
      return expression.callee.kind !== "builtin";
    case "exists":
      return expressionMayChoose(expression.body);
    case "var":
      return expressionMayChoose(expression.value) || expressionMayChoose(expression.body);
    case "set":
      return expressionMayChoose(expression.value);
    case "if": // The selected body runs in this branch, so its choices split it.
      return expressionMayChoose(expression.thenBody) || expressionMayChoose(expression.elseBody);
    case "for": // Each body runs in this branch too.
      return expressionMayChoose(expression.body);
    case "equal":
      return expressionMayChoose(expression.right);
    case "sequence":
      return expressionMayChoose(expression.first) || expressionMayChoose(expression.second);
    case "one":
    case "all": // Inner alternatives never split the enclosing search.
    case "check":
    case "integer":
    case "variable":
    case "current":
    case "tuple":
    case "lambda":
    case "builtin":
    case "fail":
    case "arithmetic":
    case "compare":
      return false;
    default:
      return unreachable(expression);
  }
}

/** Searches count: one and if commit their winner's heap into this branch. */
function expressionMayUseReferences(expression: Expression): boolean {
  const visit = expressionMayUseReferences;
  // Reading a var, as in `x + 1`, is a reference operation too.
  if (immediateReads(expression).length > 0) return true;
  switch (expression.kind) {
    case "var":
    case "set":
      return true;
    case "apply":
      switch (expression.callee.kind) {
        case "builtin":
          return !isTypeName(expression.callee.name);
        case "integer":
        case "tuple":
          return false;
        case "variable":
        case "lambda":
        case "current":
          return true;
        default:
          return unreachable(expression.callee);
      }
    case "exists":
    case "one":
    case "all":
    case "check":
      return visit(expression.body);
    case "if":
      return (
        visit(expression.condition) || visit(expression.thenBody) || visit(expression.elseBody)
      );
    case "for":
      return visit(expression.condition) || visit(expression.body);
    case "equal":
      return visit(expression.right);
    case "sequence":
      return visit(expression.first) || visit(expression.second);
    case "choice":
      return visit(expression.left) || visit(expression.right);
    case "integer":
    case "variable":
    case "current":
    case "tuple":
    case "lambda":
    case "builtin":
    case "fail":
    case "arithmetic":
    case "compare":
      return false;
    default:
      return unreachable(expression);
  }
}
