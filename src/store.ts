import { patternText, unreachable } from "./ast.ts";
import type { Environment, Value, Variable, VariableId } from "./runtime.ts";

interface Cell {
  readonly name: string;
  readonly binding: Value | null;
}

/** Store ownership is per branch. Cells and values are immutable, so cloning the map is enough. */
export interface Store {
  readonly cells: Map<VariableId, Cell>;
  /** Local proxy ID -> ID in the immediately enclosing search's store. */
  readonly outerVariables: Map<VariableId, VariableId>;
  nextId: number;
}

export function createStore(): Store {
  return { cells: new Map(), outerVariables: new Map(), nextId: 0 };
}

export function cloneStore(store: Store): Store {
  return {
    cells: new Map(store.cells),
    outerVariables: new Map(store.outerVariables),
    nextId: store.nextId,
  };
}

function mapVariables(value: Value, variable: (id: VariableId) => Variable): Value {
  switch (value.kind) {
    case "integer":
      return value;
    case "variable":
      return variable(value.id);
    case "tuple":
      return { kind: "tuple", items: value.items.map((item) => mapVariables(item, variable)) };
    case "closure":
      return {
        ...value,
        environment: new Map([...value.environment].map(([name, id]) => [name, variable(id).id])),
      };
    default:
      return unreachable(value);
  }
}

/** Import outer cells as rigid proxies. Stable IDs let pending operations keep
 * their references while information arrives from the enclosing computation. */
function outerImporter(source: Store, destination: Store) {
  const localIds = new Map([...destination.outerVariables].map(([inner, outer]) => [outer, inner]));
  let changed = false;
  function copyVariable(outerId: VariableId): Variable {
    const existing = localIds.get(outerId);
    if (existing !== undefined) return { kind: "variable", id: existing };
    const variable = freshVariable(destination, cellAt(source, outerId).name);
    localIds.set(outerId, variable.id);
    destination.outerVariables.set(variable.id, outerId);
    update(variable.id, outerId);
    return variable;
  }
  function update(innerId: VariableId, outerId: VariableId): void {
    const inner = cellAt(destination, innerId);
    const binding = cellAt(source, outerId).binding;
    if (inner.binding !== null || binding === null) return;
    // Only this inward synchronization may supply a rigid cell's binding.
    const copied = mapVariables(binding, copyVariable);
    destination.cells.set(innerId, { ...inner, binding: copied });
    changed = true;
  }
  return {
    copyVariable,
    refresh(): boolean {
      // Map iteration also visits cells discovered in newly supplied tuples/closures.
      for (const [inner, outer] of destination.outerVariables) update(inner, outer);
      return changed;
    },
  };
}

export function captureEnvironment(
  source: Store,
  destination: Store,
  environment: Environment,
): Environment {
  const importer = outerImporter(source, destination);
  return new Map([...environment].map(([name, id]) => [name, importer.copyVariable(id).id]));
}

export function refreshOuterBindings(source: Store, destination: Store): boolean {
  return outerImporter(source, destination).refresh();
}

/** Move one search answer into its caller. Each answer gets fresh cells, while
 * aliases and closure captures within that answer keep their sharing. */
export function importValue(source: Store, destination: Store, value: Value): Value {
  const variables = new Map<VariableId, Variable>();
  function copyVariable(id: VariableId): Variable {
    const outerId = source.outerVariables.get(id);
    if (outerId !== undefined) return { kind: "variable", id: outerId };
    const existing = variables.get(id);
    if (existing) return existing;
    const cell = cellAt(source, id);
    const variable = freshVariable(destination, cell.name);
    // Register before copying a binding: closures may capture themselves.
    variables.set(id, variable);
    if (cell.binding !== null)
      bindVariable(destination, variable, mapVariables(cell.binding, copyVariable));
    return variable;
  }
  return mapVariables(value, copyVariable);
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
  if (store.outerVariables.has(variable.id))
    throw new Error("An inner search cannot bind an outer variable.");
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
      return `<function ${patternText(resolved.parameter)}>`;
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
