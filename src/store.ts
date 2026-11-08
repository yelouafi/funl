import { patternText, unreachable } from "./ast.ts";
import type { Environment, RefId, Value, Variable, VariableId } from "./runtime.ts";

interface Cell {
  readonly name: string;
  readonly binding: Value | null;
  /** The function call that created this cell, like `fact(2)`; null at top level. */
  readonly frame: string | null;
}

/**
 * Which reference operations a store permits. Inside all and for conditions
 * references are read-only: Verse passes each success's writes on to the search
 * for the next one, which isolated branches do not model (see the README).
 */
export type Effects = "read-write" | "read-only";

/** Store ownership is per branch. Cells and values are immutable, so cloning the map is enough. */
export interface Store {
  readonly cells: Map<VariableId, Cell>;
  /** Local proxy ID -> ID in the immediately enclosing search's store. */
  readonly outerVariables: Map<VariableId, VariableId>;
  nextId: number;
  /**
   * Each reference's current value. Like cells, the heap belongs to the branch:
   * a fork copies it, so writes in a failing branch disappear with the branch.
   */
  readonly heap: Map<RefId, Value>;
  nextRef: RefId;
  /** Allocations and writes made in this store, so a search knows whether to commit its heap. */
  writes: number;
  readonly effects: Effects;
}

export function createStore(effects: Effects = "read-write"): Store {
  return {
    cells: new Map(),
    outerVariables: new Map(),
    nextId: 0,
    heap: new Map(),
    nextRef: 1,
    writes: 0,
    effects,
  };
}

export function cloneStore(store: Store): Store {
  return {
    ...store,
    cells: new Map(store.cells),
    outerVariables: new Map(store.outerVariables),
    heap: new Map(store.heap),
  };
}

function mapVariables(value: Value, variable: (id: VariableId) => Variable): Value {
  switch (value.kind) {
    case "integer":
    case "builtin":
    case "ref":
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
    const outer = cellAt(source, outerId);
    const variable = freshVariable(destination, outer.name, outer.frame);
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

/**
 * A search starts from the enclosing branch's heap. Values move in like captured
 * variables, as rigid proxies, and new references continue the outer numbering.
 */
export function captureHeap(source: Store, destination: Store): void {
  const importer = outerImporter(source, destination);
  for (const [id, value] of source.heap) {
    destination.heap.set(id, mapVariables(value, importer.copyVariable));
  }
  destination.nextRef = source.nextRef;
}

export function refreshOuterBindings(source: Store, destination: Store): boolean {
  return outerImporter(source, destination).refresh();
}

/** Move one search answer into its caller. Each answer gets fresh cells, while
 * aliases and closure captures within that answer keep their sharing. */
export function importValue(source: Store, destination: Store, value: Value): Value {
  return answerImporter(source, destination).importValue(value);
}

/**
 * Imports several values from one answer with a single identity map, so cells
 * the answer shares (aliases, tuple items, closure captures) stay shared after
 * the move. Each source cell becomes at most one destination cell. A `frame`
 * labels every cell created, such as `for #2` for one success of a for.
 */
export function answerImporter(source: Store, destination: Store, frame: string | null = null) {
  const variables = new Map<VariableId, Variable>();
  function copyVariable(id: VariableId): Variable {
    const outerId = source.outerVariables.get(id);
    if (outerId !== undefined) return { kind: "variable", id: outerId };
    const existing = variables.get(id);
    if (existing) return existing;
    const cell = cellAt(source, id);
    const variable = freshVariable(destination, cell.name, frame ?? cell.frame);
    // Register before copying a binding: closures may capture themselves.
    variables.set(id, variable);
    if (cell.binding !== null)
      bindVariable(destination, variable, mapVariables(cell.binding, copyVariable));
    return variable;
  }
  return {
    importValue: (value: Value): Value => mapVariables(value, copyVariable),
    /**
     * Commit a search alternative's heap, as VC's st-split does: it replaces the
     * enclosing branch's heap. Its values share cells with the answer's.
     */
    commitHeap(): void {
      destination.heap.clear();
      for (const [id, value] of source.heap) {
        destination.heap.set(id, mapVariables(value, copyVariable));
      }
      destination.nextRef = source.nextRef;
      destination.writes += source.writes;
    },
    /**
     * A named variable as one destination cell holding its value. Its chain of
     * aliases collapses into that cell rather than being copied link by link, and
     * every cell on the chain maps to it, so later imports referring to any of
     * them share it.
     */
    importNamed(id: VariableId, name: string): Variable {
      const chain: VariableId[] = [];
      let current: Value = { kind: "variable", id };
      while (current.kind === "variable" && !source.outerVariables.has(current.id)) {
        const existing = variables.get(current.id);
        if (existing) return remember(chain, existing);
        chain.push(current.id);
        const binding: Value | null = cellAt(source, current.id).binding;
        if (binding === null) break;
        current = binding;
      }
      // Unknown, or an outer variable: that cell is the variable.
      if (current.kind === "variable") return remember(chain, copyVariable(current.id));
      const variable = freshVariable(destination, name, frame);
      remember(chain, variable);
      bindVariable(destination, variable, mapVariables(current, copyVariable));
      return variable;
    },
  };
  function remember(chain: readonly VariableId[], variable: Variable): Variable {
    for (const id of chain) variables.set(id, variable);
    return variable;
  }
}

/** Cells created from `firstId` on without a call of their own belong to the work that created them. */
export function assignFrame(store: Store, firstId: VariableId, frame: string | null): void {
  if (frame === null) return;
  for (let id = firstId; id < store.nextId; id++) {
    const cell = store.cells.get(id);
    if (cell && cell.frame === null) store.cells.set(id, { ...cell, frame });
  }
}

export function freshVariable(
  store: Store,
  name = "$temporary",
  frame: string | null = null,
): Variable {
  const id = store.nextId++;
  store.cells.set(id, { name, binding: null, frame });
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
  store.cells.set(variable.id, { ...cell, binding: value });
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
    case "builtin":
    case "ref":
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
            : // A for's items: `$item2` is the body's result for the second success.
              name.startsWith("$item")
              ? `item ${name.slice("$item".length)}`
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
    case "builtin":
      return resolved.name;
    case "ref":
      return refName(resolved.id);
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

/** `ref1`: how values, trace messages and the inspector name a reference. */
export function refName(id: RefId): string {
  return `ref${id}`;
}
