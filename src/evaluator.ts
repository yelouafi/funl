import {
  checkedBody,
  isEffectName,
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
  BuiltinName,
  Expression,
  EffectName,
  TypeName,
} from "./ast.ts";
import type {
  Environment,
  Lambda,
  Operation,
  RefId,
  SearchInput,
  SearchRequest,
  Transition,
  Value,
  Variable,
  VariableId,
} from "./runtime.ts";
import { skolemiseAt } from "./skolemise.ts";
import {
  ascriptionOpen,
  callByDeclaration,
  declarationAt,
  callToType,
  finishByDeclaration,
  finishTypeCall,
  madeAt,
  outsideVerify,
} from "./declaration.ts";
import type { VerifyContext } from "./declaration.ts";
import { computedInteger, integerTerm, kindText, kindsOf } from "./world.state.ts";
import type { Kind, Question } from "./world.state.ts";
import { readAtComputed } from "./world.tuples.ts";
import { ask, codePointOf } from "./world.ts";
import type { Comparison } from "./solver.ts";
import { callLabel, codeSnippet, showDestination } from "./describe.ts";
import { dereference, formatValue, freshVariable, instantiatePattern, refName } from "./store.ts";
import type { Store } from "./store.ts";
import { unify } from "./unification.ts";
import { appendOnSkolems, everyItem, indexUnknownLength, notEveryText } from "./tuples.ts";

function progress(message: string, ...operations: Operation[]): Transition {
  return { kind: "progress", message, operations };
}

/** Values of the vars a step reads, taken from the heap as the step runs. */
type Reads = ReadonlyMap<string, Value>;

/** Where a step that makes a closure runs: outside any verification, or where inside one. */
type Made = Extract<Value, { kind: "closure" }>["inside"];

function atomValue(
  atom: Atom,
  environment: Environment,
  reads: Reads,
  /** Where the step runs inside a verification, which a closure made there records. */
  inside: Made,
): Value {
  switch (atom.kind) {
    case "integer":
    case "char":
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
        ...(inside === undefined ? {} : { inside }),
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
    case "char":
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
    case "ofType":
      return [expression.type, expression.value];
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
  input: SearchInput | undefined,
): Transition {
  const { names, checks } = splitCondition(expression.condition);
  return {
    kind: "collect",
    search: {
      kind: "for",
      body: checks,
      declared: names,
      each: expression.body,
      ...(input === undefined ? {} : { input }),
    },
    environment,
    destination,
  };
}

function evaluate(
  store: Store,
  expression: Expression,
  environment: Environment,
  destination: Value,
  inside: Made,
): Transition {
  const names = immediateReads(expression);
  if (names.length === 0)
    return evaluateWith(store, expression, environment, destination, new Map(), inside);
  if (store.world !== null) return unmodelledReferences;
  const read = readVars(store, names, environment);
  if (read.kind !== "read") return read;
  const transition = evaluateWith(store, expression, environment, destination, read.values, inside);
  return transition.kind === "progress"
    ? { ...transition, message: read.note + transition.message }
    : transition;
}

/** A verification gives up at a reference (docs/verify.md, "Heap effects and references"). */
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
  only: Lambda | null,
): Transition {
  if (store.world !== null || transition.kind !== "progress") return transition;
  const made = immediateAtoms(expression)
    .flatMap(declaredLambdas)
    .filter((lambda) => only === null || lambda === only);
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
  inside: Made,
): Transition {
  switch (expression.kind) {
    case "integer":
    case "char":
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
          right: atomValue(expression, environment, reads, inside),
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
      const left = atomValue(expression.left, environment, reads, inside);
      // An operand step's work carries its temporary, which its operator waits on.
      const operand =
        expression.operand === true && expression.left.kind === "variable"
          ? { operand: boundId(environment, expression.left.name) }
          : {};
      // The RHS can supply or check the LHS. The result wire never cancels that work.
      return progress(
        `Equation ${codeSnippet(expression)}: evaluate ${codeSnippet(expression.right)} into ${codeSnippet(expression.left)}.`,
        {
          kind: "evaluate",
          expression: expression.right,
          environment,
          destination: left,
          ...operand,
        },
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
      return iterate(
        expression,
        environment,
        destination,
        expression.input === undefined
          ? undefined
          : {
              argument: atomValue(expression.input.argument, environment, reads, inside),
              item: expression.input.item,
            },
      );
    case "fail":
      return { kind: "failure", message: "fail: this branch has no result." };
    case "arithmetic":
    case "compare": {
      const { waits, ...primitive } = expression;
      return progress(`Resolve names in ${codeSnippet(expression)}.`, {
        ...primitive,
        left: atomValue(expression.left, environment, reads, inside),
        right: atomValue(expression.right, environment, reads, inside),
        destination,
        ...(waits === undefined ? {} : { waits: waits.map((name) => boundId(environment, name)) }),
      });
    }
    case "apply":
      return progress(`Resolve names in ${codeSnippet(expression)}.`, {
        kind: "apply",
        name:
          expression.callee.kind === "variable"
            ? expression.callee.name
            : codeSnippet(expression.callee),
        callee: atomValue(expression.callee, environment, reads, inside),
        argument: atomValue(expression.argument, environment, reads, inside),
        destination,
      });
    case "ofType":
      // A value to forget that cannot be: it is the value as computed.
      if (expression.position === "forget") {
        return progress(
          `Keep the value of ${codeSnippet(expression.value)}: it holds an unknown.`,
          {
            kind: "unify",
            left: destination,
            right: atomValue(expression.value, environment, reads, inside),
          },
        );
      }
      // Outside a verification the authors' rewriter reduces the assertion
      // `v |> t` to the call t[v] (reduceOfType), ignoring its effect.
      return progress(
        `Assertion ${codeSnippet(expression)} runs as the call ${codeSnippet(assertedCall(expression))}.`,
        {
          kind: "apply",
          name:
            expression.type.kind === "variable"
              ? expression.type.name
              : codeSnippet(expression.type),
          callee: atomValue(expression.type, environment, reads, inside),
          argument: atomValue(expression.value, environment, reads, inside),
          destination,
        },
      );
    case "ascription":
      // A run, and the function's own verification, check the value
      // (TOfTypeVR); only a caller's verification skolemises it.
      return progress(
        `Ascription :${codeSnippet(expression.type)}: compute the value and check its type.`,
        { kind: "evaluate", expression: expression.body, environment, destination },
      );
    default:
      return unreachable(expression);
  }
}

function boundId(environment: Environment, name: string): VariableId {
  const id = environment.get(name);
  if (id === undefined) throw new Error(`Unbound variable: ${name}`);
  return id;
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
  operandsPending: () => boolean,
): Transition {
  const left = dereference(store, operation.left);
  const right = dereference(store, operation.right);
  if (left.kind === "variable" || right.kind === "variable") {
    return {
      kind: "blocked",
      blocker: {
        reason: "unknown",
        message:
          operation.operator === "+"
            ? "+ needs two known operands: two integers, or two tuples to append."
            : `${operation.operator} needs two known integer operands.`,
        variables: [left, right].flatMap((value) => (value.kind === "variable" ? [value.id] : [])),
      },
    };
  }
  if (operandsPending()) {
    // Essential Verse reduces a primitive only when its argument is a value,
    // and its operands' statements are still in it: `8 - (3 * y; 3)` waits
    // for `3 * y` even though the operand's value, 3, is known.
    return {
      kind: "blocked",
      blocker: {
        reason: "search",
        message: `${operation.operator} waits: work of its operands is unfinished.`,
        variables: [],
      },
    };
  }
  if (operation.kind === "arithmetic" && operation.operator === "+") {
    // The authors' rewriter appends two tuples with + (reduceArithOp Add on
    // two arrays): whatever their items, unknowns and skolems included,
    // since it tries this before verify's rules. `()` is a tuple too. An
    // integer with a tuple is stuck, as below.
    if (left.kind === "tuple" && right.kind === "tuple") {
      const items = [...left.items, ...right.items];
      const result: Value = { kind: "tuple", items };
      return progress(
        `Append ${formatValue(store, left)} + ${formatValue(store, right)} = ${formatValue(store, result)}.`,
        { kind: "unify", left: operation.destination, right: result },
      );
    }
  }
  if (left.kind === "skolem" || right.kind === "skolem") {
    return executeOnSkolems(store, operation, left, right);
  }
  if (left.kind !== "integer" || right.kind !== "integer") {
    // As the authors' rewriter, whose arithmetic and comparisons are stuck
    // outside integers: characters are neither added nor ordered.
    const tuples = operation.operator === "+" && (left.kind === "tuple" || right.kind === "tuple");
    const characters = left.kind === "char" || right.kind === "char";
    return {
      kind: "blocked",
      blocker: {
        reason: "unsupported",
        message: tuples
          ? "+ adds two integers or appends two tuples, not one of each."
          : `${operation.operator} only accepts integers${characters ? ", not characters" : ""}.`,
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
  if (operation.kind === "arithmetic" && operation.operator === "+") {
    // Two tuples append, a skolem known to be one included (src/tuples.ts).
    const appended = appendOnSkolems(store, operation, left, right);
    if (appended !== null) return appended;
  }
  // Worded as the machine's own message for known values: a skolem known
  // to be a character is a character there.
  const character = (operand: Value): boolean =>
    operand.kind === "char" ||
    (operand.kind === "skolem" &&
      ask(holder.current, { kind: "is", skolem: operand.id, is: "char" }) === "true");
  const characters = character(left) || character(right);
  const notIntegers: Transition = {
    kind: "blocked",
    blocker: {
      reason: "unsupported",
      message: `${operation.operator} only accepts integers${characters ? ", not characters" : ""}.`,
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
    case "char":
      return {
        kind: "blocked",
        blocker: {
          reason: "unsupported",
          message: `${callee.kind === "integer" ? "An integer" : "A character"} cannot be applied as a function.`,
          variables: [],
        },
      };
    case "builtin":
      if (isTypeName(callee.name)) return checkType(store, callee.name, operation);
      if (isEffectName(callee.name)) {
        return useReference(store, callee.name, operation, effectWait);
      }
      return codePoint(store, operation);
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
            : {
                call: {
                  lambda: callee.lambda,
                  inlined: { closure: callee, argument: operation.argument, name: operation.name },
                },
              }),
        },
      );
    }
    case "skolem": {
      // A contract's wrapper says what an unknown function does
      // (callByDeclaration), and so does `type`: one it holds of, as
      // `t: type`, gives at most one result (callToType). Knowing only that
      // it is a function, as `t = f` can tell, says nothing of what it does.
      if (store.world === null) throw new Error("A skolem exists only inside a verification.");
      const world = store.world.current;
      if (ask(world, { kind: "type", skolem: callee.id }) === "true") {
        return callToType(store, world, operation, callee);
      }
      // A tuple, of a length the world does not know: indexed (src/tuples.ts).
      const tuple: Question = { kind: "is", skolem: callee.id, is: "tuple" };
      const isTuple = ask(world, tuple);
      if (isTuple === "unknown") return { kind: "assume", question: tuple };
      if (isTuple === "true") return indexUnknownLength(store, operation, callee);
      const question: Question = { kind: "is", skolem: callee.id, is: "function" };
      const isFunction = ask(world, question);
      if (isFunction === "unknown") return { kind: "assume", question };
      if (isFunction === "true") {
        return {
          kind: "unmodelled",
          message:
            "Verify does not model a call to an unknown function with no function type: it may have any effect.",
        };
      }
      // Neither a function nor a tuple: an integer, a character or a
      // reference, each stuck when applied, as in a run (the cases above).
      // The world need not say which: the transition is the same.
      return {
        kind: "blocked",
        blocker: { reason: "unsupported", message: notApplicable(store, callee), variables: [] },
      };
    }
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
  const integer: Question = { kind: "is", skolem: index.id, is: "int" };
  const known = ask(store.world.current, integer);
  if (known === "unknown") return { kind: "assume", question: integer };
  if (known === "false") return null;
  // A computed index splits on positions its operands may rule out (World.summarised).
  const world = readAtComputed(store.world.current, integerTerm(index));
  store.world.current = world;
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

/** What a value is, for type checks: `3 is not a tuple`. */
function kindOf(value: Exclude<Value, Variable>): string {
  switch (value.kind) {
    case "integer":
      return "an integer";
    case "char":
      return "a character";
    case "tuple":
      return value.items.length > 0 && value.items.every((item) => item.kind === "char")
        ? "a string"
        : "a tuple";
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
 * The kind of value each checking type holds of. `type` holds of every value
 * that can be applied as a type: a closure, which includes a `type{…}`
 * wrapper, or a built-in. Built-ins count whether they check (`int`, `type`)
 * or use references (`alloc`), as they are all applied like any function. A
 * tuple is applicable too, as an index lookup, but it is not a type, and
 * neither is `()`, the empty tuple. A type also gives at most one result,
 * so `type` rejects a closure declared <iterates> (iteratesText).
 */
const typeKind: Readonly<Record<Exclude<TypeName, "any">, Kind>> = {
  int: "int",
  char: "char",
  // A string is first a tuple; checkString then checks its items.
  string: "tuple",
  tuple: "tuple",
  type: "function",
};

/** What kind of known value this is, as the world's kinds of a skolem. */
function valueKind(value: Exclude<Value, Variable | { kind: "skolem" }>): Kind {
  switch (value.kind) {
    case "integer":
      return "int";
    case "char":
      return "char";
    case "tuple":
      return "tuple";
    case "closure":
    case "builtin":
      return "function";
    case "ref":
      return "reference";
    default:
      return unreachable(value);
  }
}

/**
 * `int[x]` returns x when x is an integer and fails otherwise; `tuple[x]` does
 * the same for tuples, and `type[x]` for functions (see typeKind); `string[x]`
 * is `tuple[x]` and then `char` of each item (checkString). While x is unknown the check waits, like `isInt[y]` in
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
  // any holds of every value, known or not, so it returns its argument at once
  // and has nothing left to check.
  if (type === "any") {
    return progress(`any returns ${shown}.`, {
      kind: "unify",
      left: operation.destination,
      right: operation.argument,
    });
  }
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
  const wanted = typeKind[type];
  if (argument.kind === "skolem") {
    // Inside a verification the world says what the skolem is, or splits on it.
    if (store.world === null) throw new Error("A skolem exists only inside a verification.");
    const question: Question = { kind: "is", skolem: argument.id, is: wanted };
    const answer = ask(store.world.current, question);
    if (answer === "unknown") return { kind: "assume", question };
    if (answer === "false") {
      return { kind: "failure", message: `${type} fails: ${shown} is not ${kindText[wanted]}.` };
    }
    if (type === "string") {
      // A skolem assumed to be a tuple of some length resolves to its items
      // and is checked as a known tuple (checkString). One of unknown length
      // is asked whether every item is a character (src/tuples.ts).
      const every = everyItem(store, argument.id, ["char"]);
      if (every.kind === "ask") return every.transition;
      if (!every.value.holds) {
        return { kind: "failure", message: notEveryText(store, shown, every.value.item, "char") };
      }
    }
    if (type === "type") {
      // A function, and then a type, or a function declared <iterates>.
      const typed: Question = { kind: "type", skolem: argument.id };
      const isType = ask(store.world.current, typed);
      if (isType === "unknown") return { kind: "assume", question: typed };
      if (isType === "false") return { kind: "failure", message: iteratesText(shown) };
    }
  } else if (valueKind(argument) !== wanted) {
    return { kind: "failure", message: `${type} fails: ${shown} is ${kindOf(argument)}.` };
  } else if (
    type === "type" &&
    argument.kind === "closure" &&
    argument.lambda?.declared?.effect === "iterates"
  ) {
    return { kind: "failure", message: iteratesText(shown) };
  }
  if (type === "string" && argument.kind === "tuple") {
    return checkString(store, operation, argument, shown);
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

/**
 * Why a skolem known to be neither a function nor a tuple cannot be
 * applied: as the concrete case words it where the world knows its kind.
 */
function notApplicable(store: Store, callee: Extract<Value, { kind: "skolem" }>): string {
  if (store.world === null) throw new Error("A skolem exists only inside a verification.");
  const kinds = kindsOf(store.world.current, callee.id);
  const only = (kind: Kind): boolean => kinds.size === 1 && kinds.has(kind);
  if (only("int")) return "An integer cannot be applied as a function.";
  if (only("char")) return "A character cannot be applied as a function.";
  if (only("reference")) return "A reference cannot be applied as a function; read it first.";
  return `${formatValue(store, callee)} is neither a function nor a tuple, and cannot be applied.`;
}

/**
 * `string[x]` once x is a tuple: `char` of each item, so `()` holds. A known
 * item that is not a character fails the check whatever the others become;
 * otherwise, like `char[y]`, the check waits for items still unknown, having
 * returned the tuple at once as a partial identity does (see checkType).
 * Inside a verification an item may be a skolem, which the world says is a
 * character, or splits on.
 */
function checkString(
  store: Store,
  operation: Extract<Operation, { kind: "apply" }>,
  tuple: Extract<Value, { kind: "tuple" }>,
  shown: string,
): Transition {
  const items = tuple.items.map((item) => dereference(store, item));
  for (const item of items) {
    if (item.kind !== "variable" && item.kind !== "skolem" && item.kind !== "char") {
      return {
        kind: "failure",
        message: `string fails: ${shown} has ${formatValue(store, item)}, which is ${kindOf(item)}.`,
      };
    }
  }
  // A skolem item the world already knows is not a character fails the
  // check as a known item does, before any other is split on.
  const skolems = items.flatMap((item) => {
    if (item.kind !== "skolem") return [];
    if (store.world === null) throw new Error("A skolem exists only inside a verification.");
    const question: Question = { kind: "is", skolem: item.id, is: "char" };
    return [{ item, question, answer: ask(store.world.current, question) }];
  });
  const notCharacter = skolems.find(({ answer }) => answer === "false");
  if (notCharacter !== undefined) {
    return {
      kind: "failure",
      message: `string fails: ${shown} has ${formatValue(store, notCharacter.item)}, which is not a character.`,
    };
  }
  const open = skolems.find(({ answer }) => answer === "unknown");
  if (open !== undefined) return { kind: "assume", question: open.question };
  const unknown = [
    ...new Set(items.flatMap((item) => (item.kind === "variable" ? [item.id] : []))),
  ];
  if (unknown.length > 0) {
    if (operation.returned !== true) {
      return progress(
        `string returns ${shown} now; its check waits until its items are known.`,
        { kind: "unify", left: operation.destination, right: tuple },
        { ...operation, returned: true },
      );
    }
    return {
      kind: "blocked",
      blocker: {
        reason: "unknown",
        message: `string waits until every item of ${shown} is known.`,
        variables: unknown,
      },
    };
  }
  if (operation.returned === true) return progress(`string holds: ${shown} is a string.`);
  return progress(`string holds: ${shown} is a string, so the check returns it.`, {
    kind: "unify",
    left: operation.destination,
    right: tuple,
  });
}

/**
 * Why `type` rejects a function: it declares <iterates>. A closure built by
 * hand, with no function term, declares nothing, and passes, as a
 * built-in does.
 */
function iteratesText(shown: string): string {
  return `type fails: ${shown} is declared <iterates>, and a type gives at most one result.`;
}

function waitFor(variable: Variable, message: string): Transition {
  return { kind: "blocked", blocker: { reason: "unknown", message, variables: [variable.id] } };
}

function unsupported(message: string): Transition {
  return { kind: "blocked", blocker: { reason: "unsupported", message, variables: [] } };
}

/**
 * `ord[c]`: the code point of a character, an integer (funl's own built-in,
 * docs/departures.md). It waits for an unknown argument and is stuck on
 * any other value, as `+` is on what is not an integer, and it does not run
 * backwards: `ord[c] = 97` does not bind c. Inside a verification, a skolem
 * argument splits on "is a character"; one is given an integer skolem
 * equal to it in the facts, which hold characters as code points
 * (codePointOf in src/world.ts).
 */
function codePoint(store: Store, operation: Extract<Operation, { kind: "apply" }>): Transition {
  const argument = dereference(store, operation.argument);
  const stuck = (what: string): Transition => ({
    kind: "blocked",
    blocker: {
      reason: "unsupported",
      message: `ord only accepts characters, not ${what}.`,
      variables: [],
    },
  });
  const gives = (value: Value, text: string): Transition =>
    progress(`ord[${formatValue(store, argument)}] is ${text}.`, {
      kind: "unify",
      left: operation.destination,
      right: value,
    });
  switch (argument.kind) {
    case "variable":
      return {
        kind: "blocked",
        blocker: {
          reason: "unknown",
          message: "ord waits until its argument is known.",
          variables: [argument.id],
        },
      };
    case "char": {
      const point = BigInt(argument.value.codePointAt(0) ?? 0);
      return gives({ kind: "integer", value: point }, String(point));
    }
    case "skolem": {
      if (store.world === null) throw new Error("A skolem exists only inside a verification.");
      const holder = store.world;
      const isChar = ask(holder.current, { kind: "is", skolem: argument.id, is: "char" });
      if (isChar === "unknown") {
        return { kind: "assume", question: { kind: "is", skolem: argument.id, is: "char" } };
      }
      if (isChar === "false") {
        return {
          kind: "blocked",
          blocker: {
            reason: "unsupported",
            message: `ord only accepts characters, and ${formatValue(store, argument)} is not one.`,
            variables: [],
          },
        };
      }
      const made = codePointOf(holder.current, argument.id);
      if (made === "unsat") {
        return { kind: "discharge", message: "No character has a code point the facts allow." };
      }
      const [world, point] = made;
      holder.current = world;
      if (world.lost !== null) return { kind: "unmodelled", message: world.lost };
      return gives({ kind: "skolem", id: point, offset: 0n }, "its code point, an integer");
    }
    case "integer":
      return stuck("integers");
    case "tuple":
      return stuck("tuples");
    case "closure":
    case "builtin":
      return stuck("functions");
    case "ref":
      return stuck("references");
    default:
      return unreachable(argument);
  }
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

export const EARLIER_WORK_WAIT = "waits its turn: earlier work may still use references.";

/** Whether earlier, unfinished work may still fork, or use references. */
export interface OrderBarriers {
  readonly choiceAllowed: boolean;
  readonly effectAllowed: boolean;
  /**
   * Verify mode: making a function with a declared count effect also
   * verifies it; given a function term, only that one is verified.
   */
  readonly verify?: boolean | Lambda;
  /** For a step inside a verification. */
  readonly inside?: VerifyContext;
  /**
   * For a for-result: the first of its rounds, numbered from 1, whose body
   * still has work in the branch; null when every body is done.
   */
  readonly unfinishedRound?: number | null;
  /**
   * For an operator that waits for its operand steps (arithmetic.waits):
   * whether some other work of the branch still belongs to one of them.
   */
  readonly operandsPending?: () => boolean;
}

export function executeOperation(
  store: Store,
  operation: Operation,
  {
    choiceAllowed,
    effectAllowed,
    verify = false,
    inside = outsideVerify,
    unfinishedRound = null,
    operandsPending = () => false,
  }: OrderBarriers,
): Transition {
  const effectWait = effectAllowed ? null : EARLIER_WORK_WAIT;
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
      const { expression } = operation;
      // Inside a verification an assertion may be Skolemise's instead.
      const skolemised =
        store.world !== null && (expression.kind === "ascription" || expression.kind === "ofType")
          ? skolemiseAt(
              store,
              expression,
              operation.environment,
              operation.destination,
              inside,
              choiceAllowed,
            )
          : null;
      if (skolemised !== null) return skolemised;
      const transition = evaluate(
        store,
        operation.expression,
        operation.environment,
        operation.destination,
        store.world === null ? undefined : madeAt(inside),
      );
      return verify === false
        ? transition
        : withVerifications(
            store,
            operation.expression,
            operation.environment,
            transition,
            verify === true ? null : verify,
          );
    }
    case "unify":
      return unify(store, operation.left, operation.right);
    case "arithmetic":
    case "compare":
      return executePrimitive(store, operation, operandsPending);
    case "apply":
      return apply(store, operation, effectWait, inside);
    case "opaque":
      return finishByDeclaration(store, operation, inside, choiceAllowed);
    case "type-call":
      return finishTypeCall(store, operation, choiceAllowed);
    case "assume":
      return {
        kind: "collect",
        search: {
          kind: "assume",
          body: operation.check,
          callee: operation.callee,
          ...(operation.ruledOutBy === undefined ? {} : { ruledOutBy: operation.ruledOutBy }),
        },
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
      return iterate(
        operation.expression,
        operation.environment,
        operation.destination,
        operation.input,
      );
    case "for-result":
      // Essential Verse's IFor conses each body onto the tuple: the tuple is
      // there only once every body is a value (an unknown counts as one).
      if (unfinishedRound !== null) {
        return {
          kind: "blocked",
          blocker: {
            reason: "search",
            variables: [],
            message: `for waits: round ${unfinishedRound}'s body is unfinished, so its tuple is not complete yet.`,
          },
        };
      }
      return progress(
        operation.items.length === 0
          ? "No round ran, so for gives ()."
          : "Every round's body is done, so for gives its tuple.",
        {
          kind: "unify",
          left: operation.destination,
          right: { kind: "tuple", items: operation.items },
        },
      );
    case "verify": {
      const checked = checkedBody(operation.lambda);
      if (checked === null) return progress("No count effect is declared: nothing to verify.");
      return {
        kind: "collect",
        search: verifyRequest(operation, checked.body),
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
): BuiltinName | null {
  const callee = dereference(store, operation.callee);
  return callee.kind === "builtin" ? callee.name : null;
}

/**
 * Whether work that waits may still fork: Essential Verse's choiceFree on
 * what is left of earlier work, since a choice fires only when everything
 * before it is stuck and choice-free (the leftmost redex is taken first).
 * Runnable work runs before any later choice, so this is asked of work that
 * waits.
 */
export function mayChoose(operation: Operation, store: Store | null = null): boolean {
  switch (operation.kind) {
    case "choose":
      return true;
    case "apply":
      // A stuck application of atoms is choice-free, whatever its callee
      // turns out to be: once known, the call is a redex before the choice.
      return false;
    case "evaluate":
      switch (operation.expression.kind) {
        // A started for is choice-free (iter FOR, whose rest always is): its
        // bodies are work of their own, which answers for itself.
        case "for":
          return false;
        // A blocked if or one is not (iter IF): a later choice waits for it.
        case "if":
        case "one":
          return true;
        default:
          // Work not run yet, as a read waiting its turn: what it may become.
          return expressionMayChoose(operation.expression);
      }
    // The rest of a for, whose bodies are work of their own.
    case "for-next":
      return false;
    case "unify":
    case "arithmetic":
    case "compare":
    // It only waits for the bodies, whose own work is what may choose.
    case "for-result":
    // A verification is hypothetical: it never forks or touches the program's heap.
    case "verify":
    // A call taken by declaration waits where its body may wait to fork
    // (finishByDeclaration), but is no barrier itself: what holds it back is
    // earlier work, which holds later choices back too; and one that waits
    // for good on its parameter's matches leaves a world that says nothing
    // unless later work fails it, which fails the run as well. So does a
    // call to a type.
    case "assume":
    case "type-call":
      return false;
    // Skolemise's step is a barrier, though, while what it would drop reads
    // an unknown: that part would have run from where the ascription is,
    // before any later choice, and a later choice may bind the unknown on
    // one alternative and not the other (review R2-1). Once nothing it
    // reads is unknown, nothing will be (review I1: no needless wait).
    case "opaque":
      return store !== null && ascriptionOpen(store, operation);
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
      if (builtin !== null) return isEffectName(builtin);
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
    case "for-result":
    case "verify":
    case "opaque":
    case "assume":
    // Inside a verification, where references are not modelled.
    case "type-call":
      return false;
    default:
      return unreachable(operation);
  }
}

/**
 * One request per verify work, kept by every copy of it: a verification
 * runs once nothing else of its branch steps, so copies forked before it
 * starts run it apart, and are still known as one (verificationsIn in
 * src/verify.worlds.ts reports copies that found the same once).
 */
const verifyRequests = new WeakMap<Operation, Extract<SearchRequest, { kind: "verify" }>>();

function verifyRequest(
  operation: Extract<Operation, { kind: "verify" }>,
  body: Expression,
): Extract<SearchRequest, { kind: "verify" }> {
  const known = verifyRequests.get(operation);
  if (known !== undefined) return known;
  const made = {
    kind: "verify" as const,
    lambda: operation.lambda,
    body,
    declared: patternNames(operation.lambda.parameter),
  };
  verifyRequests.set(operation, made);
  return made;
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
    // It depends on the branch's other work, which a scratch copy runs apart.
    case "for-result":
    case "verify":
    case "opaque":
    case "type-call":
    case "assume":
      return false;
    case "apply": {
      // A type check is as simple as a comparison.
      const builtin = calledBuiltin(store, operation);
      return builtin !== null && !isEffectName(builtin);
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

/** The call an assertion `v |> t` runs as: t[v], a type check. */
export function assertedCall(
  expression: Extract<Expression, { readonly kind: "ofType" }>,
): Extract<Expression, { readonly kind: "apply" }> {
  return {
    kind: "apply",
    callee: expression.type,
    argument: expression.value,
    typeCheck: true,
    ...(expression.source === undefined ? {} : { source: expression.source }),
  };
}

export function expressionMayChoose(expression: Expression): boolean {
  switch (expression.kind) {
    case "choice":
      return true;
    case "apply":
      return expression.callee.kind !== "builtin";
    case "ofType":
      return expression.position !== "forget" && expressionMayChoose(assertedCall(expression));
    case "ascription":
      return expressionMayChoose(expression.body);
    case "exists":
      return expressionMayChoose(expression.body);
    case "var":
      return expressionMayChoose(expression.value) || expressionMayChoose(expression.body);
    case "set":
      return expressionMayChoose(expression.value);
    case "if": // An if or a one is Essential Verse's iter IF, which is not choice-free.
    case "one":
      return true;
    case "for": // Each body runs in this branch too.
      return expressionMayChoose(expression.body);
    case "equal":
      return expressionMayChoose(expression.right);
    case "sequence":
      return expressionMayChoose(expression.first) || expressionMayChoose(expression.second);
    case "all": // Inner alternatives never split the enclosing search.
    case "check":
    case "integer":
    case "char":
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
export function expressionMayUseReferences(expression: Expression): boolean {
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
          return isEffectName(expression.callee.name);
        case "integer":
        case "char":
        case "tuple":
          return false;
        case "variable":
        case "lambda":
        case "current":
          return true;
        default:
          return unreachable(expression.callee);
      }
    case "ofType":
      return expression.position !== "forget" && visit(assertedCall(expression));
    case "ascription":
      return visit(expression.body);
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
    case "char":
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
