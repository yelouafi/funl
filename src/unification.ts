import type { Transition, Value } from "./runtime.ts";
import { bindVariable, dereference, formatValue, occursIn } from "./store.ts";
import type { Store } from "./store.ts";
import { showDestination } from "./describe.ts";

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
