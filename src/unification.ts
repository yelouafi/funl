import type { Transition, Value } from "./runtime.ts";
import { bindVariable, dereference, formatValue, occursIn } from "./store.ts";
import type { Store } from "./store.ts";

export function unify(store: Store, left: Value, right: Value): Transition {
  const first = dereference(store, left);
  const second = dereference(store, right);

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
          message: `Outer variable ${formatValue(store, first)} cannot be bound inside all; waiting for the enclosing computation.`,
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

  if (second.kind === "variable") return unify(store, second, first);

  if (first.kind === "closure" || second.kind === "closure") {
    return {
      kind: "blocked",
      blocker: {
        reason: "unsupported",
        message: "Function equality is outside this subset.",
        variables: [],
      },
    };
  }

  if (first.kind === "integer" && second.kind === "integer") {
    return first.value === second.value
      ? { kind: "progress", operations: [], message: `${first.value} matches ${second.value}.` }
      : { kind: "failure", message: `${first.value} does not match ${second.value}.` };
  }

  if (first.kind === "tuple" && second.kind === "tuple") {
    if (first.items.length !== second.items.length) {
      return { kind: "failure", message: "Tuples have different lengths." };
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

  return { kind: "failure", message: "An integer and a tuple cannot unify." };
}
