import { unreachable } from "./ast.ts";
import type { Value, Variable, VariableId } from "./runtime.ts";

interface Cell {
  readonly name: string;
  readonly binding: Value | null;
}

/** Store ownership is per branch. Cells and values are immutable, so cloning the map is enough. */
export interface Store {
  readonly cells: Map<VariableId, Cell>;
  nextId: number;
}

export function createStore(): Store {
  return { cells: new Map(), nextId: 0 };
}

export function cloneStore(store: Store): Store {
  return { cells: new Map(store.cells), nextId: store.nextId };
}

export function freshVariable(store: Store, name = "$temporary"): Variable {
  const id = store.nextId++;
  store.cells.set(id, { name, binding: null });
  return { kind: "variable", id };
}

function cellAt(store: Store, id: VariableId): Cell {
  const cell = store.cells.get(id);
  if (cell === undefined) throw new Error(`Unknown runtime variable: ${id}`);
  return cell;
}

export function dereference(store: Store, value: Value): Value {
  let current = value;
  while (current.kind === "variable") {
    const binding = cellAt(store, current.id).binding;
    if (binding === null) return current;
    current = binding;
  }
  return current;
}

export function bindVariable(store: Store, variable: Variable, value: Value): void {
  const cell = cellAt(store, variable.id);
  if (cell.binding !== null) throw new Error("Only an unbound variable may be bound.");
  store.cells.set(variable.id, { name: cell.name, binding: value });
}

/** Only tuple edges participate: a closure may capture its own binding. */
export function occursIn(store: Store, id: VariableId, value: Value): boolean {
  const resolved = dereference(store, value);
  switch (resolved.kind) {
    case "variable":
      return resolved.id === id;
    case "tuple":
      return resolved.items.some((item) => occursIn(store, id, item));
    case "integer":
    case "closure":
      return false;
    default:
      return unreachable(resolved);
  }
}

export function formatValue(
  store: Store,
  value: Value,
  { showInternalNames = true }: { readonly showInternalNames?: boolean } = {},
): string {
  const resolved = dereference(store, value);
  switch (resolved.kind) {
    case "integer":
      return String(resolved.value);
    case "variable": {
      const name = cellAt(store, resolved.id).name;
      if (!showInternalNames && name.startsWith("$")) {
        return name === "$discard"
          ? "unused result"
          : name === "$result"
            ? "program result"
            : "intermediate value";
      }
      return `?${name}#${resolved.id}`;
    }
    case "tuple": {
      const contents = resolved.items
        .map((item) => formatValue(store, item, { showInternalNames }))
        .join(", ");
      return `(${contents}${resolved.items.length === 1 ? "," : ""})`;
    }
    case "closure":
      return `<function ${resolved.parameter}>`;
    default:
      return unreachable(resolved);
  }
}

/** Copy data results out of the store while preserving IDs of residual unknowns. */
export function resolveValue(store: Store, value: Value): Value {
  const resolved = dereference(store, value);
  if (resolved.kind === "tuple") {
    return { kind: "tuple", items: resolved.items.map((item) => resolveValue(store, item)) };
  }
  return resolved;
}
