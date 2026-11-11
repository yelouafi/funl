import type { Transition, Value } from "./runtime.ts";
import { bindVariable, dereference, formatValue, occursIn } from "./store.ts";
import type { Store } from "./store.ts";
import { showDestination } from "./describe.ts";
import { ask, integerTerm } from "./world.ts";
import type { Kind, Question } from "./world.ts";

export function unify(store: Store, left: Value, right: Value): Transition {
  const first = dereference(store, left);
  const second = dereference(store, right);
  // Name source variables in outcomes: "x (is 2) does not match 1", not "2 does not match 1".
  const shown = (value: Value): string => showDestination(store, value);

  if (first.kind === "variable") {
    if (second.kind === "variable" && first.id === second.id) {
      // VC cannot discard x = x before knowing x is data: it could become a function.
      return {
        kind: "blocked",
        blocker: {
          reason: "unknown",
          message: "Reflexive equality waits until the variable is known to be data.",
          variables: [first.id],
        },
      };
    }
    if (occursIn(store, first.id, second)) {
      return { kind: "failure", message: "Occurs check failed: a tuple cannot contain itself." };
    }
    if (store.outerVariables.has(first.id)) {
      // A flexible local can point at a rigid outer unknown in either equation
      // orientation. Following that alias must still lead to the rigid cell.
      if (second.kind === "variable" && !store.outerVariables.has(second.id)) {
        return unify(store, second, first);
      }
      return {
        kind: "blocked",
        blocker: {
          reason: "rigid",
          message: `Outer variable ${formatValue(store, first)} can be checked but not bound inside this search; waiting for the enclosing branch to supply it.`,
          variables: [first.id, ...(second.kind === "variable" ? [second.id] : [])],
        },
      };
    }
    const name = formatValue(store, first, { showInternalNames: false });
    const internalName = store.cells.get(first.id)?.name;
    bindVariable(store, first, second);
    return {
      kind: "progress",
      operations: [],
      message:
        internalName === "$discard" || internalName === "$result"
          ? `Record ${internalName === "$discard" ? "unused" : "program"} result from ${formatValue(store, second, { showInternalNames: false })}.`
          : `Bind ${name} to ${formatValue(store, second, { showInternalNames: false })}.`,
    };
  }

  // Swap the original operands so outcome messages can still name them.
  if (second.kind === "variable") return unify(store, right, left);

  if (first.kind === "skolem") return unifySkolem(store, first, second, shown(left), shown(right));
  if (second.kind === "skolem") return unifySkolem(store, second, first, shown(right), shown(left));

  // VC Appendix F: equal references unify, and a reference matches nothing else.
  if (first.kind === "ref" || second.kind === "ref") {
    if (first.kind === "ref" && second.kind === "ref" && first.id === second.id) {
      return {
        kind: "progress",
        operations: [],
        message: `${shown(left)} matches ${shown(right)}.`,
      };
    }
    return {
      kind: "failure",
      message: `${shown(left)} does not match ${shown(right)}: ${
        first.kind === "ref" && second.kind === "ref"
          ? "they are different references"
          : "a reference matches only itself"
      }.`,
    };
  }

  // A built-in, such as the type int, is a function too.
  const isFunction = (value: Value): boolean =>
    value.kind === "closure" || value.kind === "builtin";
  if (isFunction(first) && isFunction(second)) {
    return {
      kind: "blocked",
      blocker: {
        reason: "unsupported",
        message: "Function equality is outside this subset.",
        variables: [],
      },
    };
  }

  // Departure from VC, whose u-fail is stuck on any lambda: a function never
  // equals data, so this fails. Waiting would make failure depend on the order
  // of unifications (VC §4.1.1), which the check ahead of a fork relies on.
  if (isFunction(first) || isFunction(second)) {
    const data = isFunction(first) ? second : first;
    return {
      kind: "failure",
      message: `${shown(left)} does not match ${shown(right)}: a function is not ${data.kind === "integer" ? "an integer" : "a tuple"}.`,
    };
  }

  if (first.kind === "integer" && second.kind === "integer") {
    return first.value === second.value
      ? { kind: "progress", operations: [], message: `${shown(left)} matches ${shown(right)}.` }
      : { kind: "failure", message: `${shown(left)} does not match ${shown(right)}.` };
  }

  if (first.kind === "tuple" && second.kind === "tuple") {
    if (first.items.length !== second.items.length) {
      return {
        kind: "failure",
        message: `${shown(left)} and ${shown(right)} have different lengths.`,
      };
    }
    return {
      kind: "progress",
      operations: first.items.map((item, index) => {
        const other = second.items[index];
        if (other === undefined) throw new Error("Equal-length tuples must have matching items.");
        return { kind: "unify", left: item, right: other };
      }),
      message: `Match ${formatValue(store, first)} with ${formatValue(store, second)} element by element.`,
    };
  }

  return {
    kind: "failure",
    message: `${shown(left)} does not match ${shown(right)}: an integer is not a tuple.`,
  };
}

/**
 * An equation on a skolem, inside a verification. The skolem stands for
 * every argument, so nothing binds it (the authors' test T49: `x = 3` is not
 * true of every x); the equation holds or fails as it would for the value
 * the skolem is, and where the world's assumptions do not say, the world
 * splits on the question (the authors' reduceVarEq). Each answer below is
 * the one the cases above give for a known value of that kind, and the same
 * kind of transition: failure where they fail, blocked where they block.
 */
function unifySkolem(
  store: Store,
  skolem: Extract<Value, { kind: "skolem" }>,
  other: Value,
  skolemShown: string,
  otherShown: string,
): Transition {
  if (store.world === null) throw new Error("A skolem exists only inside a verification.");
  const world = store.world.current;
  const matches: Transition = {
    kind: "progress",
    operations: [],
    message: `${skolemShown} matches ${otherShown}.`,
  };
  const differs = (why: string): Transition => ({
    kind: "failure",
    message: `${skolemShown} does not match ${otherShown}: ${why}.`,
  });
  const is = (id: number, kind: Kind): Question => ({ kind: "is", skolem: id, is: kind });
  /** The equation between two integers, once both are known to be integers. */
  const equalIntegers = (right: Extract<Value, { kind: "skolem" | "integer" }>): Transition => {
    const question: Question = {
      kind: "compare",
      comparison: { left: integerTerm(skolem), relation: "=", right: integerTerm(right) },
    };
    const answer = ask(world, question);
    if (answer === "unknown") return { kind: "assume", question };
    return answer === "true" ? matches : differs("they are different integers");
  };
  const functionEquality: Transition = {
    kind: "blocked",
    blocker: {
      reason: "unsupported",
      message: "Function equality is outside this subset.",
      variables: [],
    },
  };
  switch (other.kind) {
    case "variable":
      throw new Error("A variable is bound before a skolem is compared.");
    case "integer": {
      const integer = ask(world, is(skolem.id, "int"));
      if (integer === "unknown") return { kind: "assume", question: is(skolem.id, "int") };
      return integer === "true" ? equalIntegers(other) : differs("it is not an integer");
    }
    case "skolem": {
      if (other.id === skolem.id) {
        if (other.offset !== skolem.offset) return differs("they are different integers");
        // The same value, compared as a known value of each kind is: an
        // integer or a reference matches itself, and functions are not
        // compared. A tuple is matched item by item, and an item may be a
        // function (`((q => q),)` does not match itself: it is stuck). One
        // whose length is assumed has resolved to its items before this; of
        // any other, nothing says it holds no function.
        for (const kind of ["int", "function", "reference"] as const) {
          const answer = ask(world, is(skolem.id, kind));
          if (answer === "unknown") return { kind: "assume", question: is(skolem.id, kind) };
          if (answer === "true") return kind === "function" ? functionEquality : matches;
        }
        return {
          kind: "unmodelled",
          message: `Verify does not model the equation of ${skolemShown}, a tuple of unknown length, with itself: its items may hold functions, which cannot be compared.`,
        };
      }
      const kinds = [skolem.id, other.id].map((id) => {
        const question = is(id, "int");
        return { question, answer: ask(world, question) };
      });
      const open = kinds.find(({ answer }) => answer === "unknown");
      if (open !== undefined) return { kind: "assume", question: open.question };
      if (kinds.every(({ answer }) => answer === "true")) return equalIntegers(other);
      if (kinds.some(({ answer }) => answer === "true")) return differs("only one is an integer");
      return {
        kind: "unmodelled",
        message: `Verify does not model the equation of two unknown values that are not integers (${skolemShown} and ${otherShown}).`,
      };
    }
    case "tuple": {
      const question: Question = {
        kind: "tuple",
        skolem: skolem.id,
        length: other.items.length,
        // The fresh items take the names of the pattern's variables: (x, y).
        names: other.items.map((item) => {
          const resolved = dereference(store, item);
          const name =
            resolved.kind === "variable" ? store.cells.get(resolved.id)?.name : undefined;
          return name === undefined || name.startsWith("$") ? null : name.replace(/'$/, "");
        }),
      };
      const answer = ask(world, question);
      if (answer === "unknown") return { kind: "assume", question };
      // A tuple of that length is resolved to its items before it gets here.
      if (answer === "true") throw new Error("A skolem with items resolves to a tuple.");
      return differs(`it is not a tuple of ${other.items.length}`);
    }
    case "closure":
    case "builtin": {
      const callable = ask(world, is(skolem.id, "function"));
      if (callable === "unknown") return { kind: "assume", question: is(skolem.id, "function") };
      return callable === "true" ? functionEquality : differs("it is not a function");
    }
    case "ref": {
      const reference = ask(world, is(skolem.id, "reference"));
      if (reference === "false") return differs("it is not a reference");
      return {
        kind: "unmodelled",
        message: "Verify does not model references from outside the call.",
      };
    }
  }
}
