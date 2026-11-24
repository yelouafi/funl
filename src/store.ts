import { parameterSource, unreachable } from "./ast.ts";
import type { Pattern } from "./ast.ts";
import { charText, stringText } from "./lexer.ts";
import type { Environment, RefId, SkolemId, Value, Variable, VariableId } from "./runtime.ts";
import { markedSkolemText } from "./world.state.ts";
import type { WorldHolder } from "./world.state.ts";
import { resolveSkolem } from "./world.ts";

interface Cell {
  readonly name: string;
  readonly binding: Value | null;
  /** The function call that created this cell, like `fact(2)`; null at top level. */
  readonly frame: string | null;
}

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
  /**
   * The next reference number, shared by every store of one machine, so a
   * reference is fresh across branches and searches, as VC's alloc requires,
   * and a heap handed from one branch to another never reuses a number.
   */
  readonly refs: { next: RefId };
  /**
   * References this store allocated or wrote: whether a search has writes to
   * commit, and which entries to keep when its heap is rebased.
   */
  readonly written: Set<RefId>;
  /**
   * Inside a verification, what is assumed about its skolems; null in an
   * ordinary run. Assumptions are about constants, so every store of one
   * world, in any nested search, shares the holder.
   */
  readonly world: WorldHolder | null;
  /**
   * Inside a verification: the proxies of this store that stand for a cell
   * the verified function captures, unbound when the proxy was made. A
   * dereference that ends on one unbound reads it open (WorldHolder.readsOpen).
   */
  readonly opens: Set<VariableId>;
  /**
   * Inside a round of a for checked per item kind (src/each.ts), in any
   * search nested in it: the round's case, how each call taken by its
   * <decides> declaration there went (returned or not). Null outside a
   * round. A round's case is not the world's: another round, or another
   * case of this one, may take the call the other way.
   */
  round: ReadonlyMap<SkolemId, boolean> | null;
}

export function createStore(
  refs: { next: RefId } = { next: 1 },
  world: WorldHolder | null = null,
): Store {
  return {
    cells: new Map(),
    outerVariables: new Map(),
    nextId: 0,
    heap: new Map(),
    refs,
    written: new Set(),
    world,
    opens: new Set(),
    round: null,
  };
}

/** A copy for another branch; `world` moves it to another world's holder. */
export function cloneStore(store: Store, world: WorldHolder | null = null): Store {
  return {
    ...store,
    cells: new Map(store.cells),
    outerVariables: new Map(store.outerVariables),
    heap: new Map(store.heap),
    written: new Set(store.written),
    world: world ?? store.world,
    opens: new Set(store.opens),
  };
}

function mapVariables(value: Value, variable: (id: VariableId) => Variable): Value {
  switch (value.kind) {
    case "integer":
    case "char":
    case "builtin":
    case "ref":
    case "skolem":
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

/**
 * A heap value moved to another store, with bound variables replaced by their
 * values, as VC's subst would have done, so the move does not add a copy of
 * every cell the value went through. Unknowns, and the cells a closure
 * captures, still need cells, which `variable` provides.
 */
function substituteBound(
  store: Store,
  value: Value,
  variable: (id: VariableId) => Variable,
): Value {
  const resolved = dereference(store, value);
  switch (resolved.kind) {
    case "variable":
      return variable(resolved.id);
    case "tuple":
      return {
        kind: "tuple",
        items: resolved.items.map((item) => substituteBound(store, item, variable)),
      };
    default:
      return mapVariables(resolved, variable);
  }
}

/** The variables a value mentions directly, including a closure's captures. */
function variablesIn(value: Value): VariableId[] {
  switch (value.kind) {
    case "variable":
      return [value.id];
    case "tuple":
      return value.items.flatMap(variablesIn);
    case "closure":
      return [...value.environment.values()];
    default:
      return [];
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
    if (opensFrom(source, destination, outerId)) destination.opens.add(variable.id);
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

/**
 * Whether a proxy of this outer cell stands for an open capture: entering
 * a verification's world from outside it, an unbound cell is one (what the
 * function captures, not bound when the verification runs); within one
 * world, a proxy of such a proxy, still unbound.
 */
function opensFrom(source: Store, destination: Store, outerId: VariableId): boolean {
  if (destination.world === null) return false;
  let id = outerId;
  for (let binding = cellAt(source, id).binding; binding !== null;) {
    if (binding.kind !== "variable") return false;
    id = binding.id;
    binding = cellAt(source, id).binding;
  }
  return destination.world !== source.world || source.opens.has(id);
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
}

/**
 * A pending search's heap after its branch was handed a new heap: the new
 * heap, with the search's own writes on top. The writes belong to this branch's
 * copy of the search, so they come after the earlier alternatives' writes.
 */
export function rebaseHeap(outer: Store, search: Store): void {
  const own = [...search.written].flatMap((id) => {
    const value = search.heap.get(id);
    return value === undefined ? [] : [[id, value] as const];
  });
  search.heap.clear();
  captureHeap(outer, search);
  for (const [id, value] of own) search.heap.set(id, value);
}

/**
 * The cells the source heap's values reach that are not the same object in
 * the destination, or that reach such a cell. One pass over that graph, then
 * one backward pass from the changed cells, so each handoff stays linear in
 * the size of what the heap reaches, cycles and shared captures included.
 */
function changedCells(source: Store, destination: Store): Set<VariableId> {
  const referrers = new Map<VariableId, VariableId[]>();
  const seen = new Set<VariableId>();
  const changed = new Set<VariableId>();
  const pending = [...source.heap.values()].flatMap(variablesIn);
  for (let id = pending.pop(); id !== undefined; id = pending.pop()) {
    if (seen.has(id)) continue;
    seen.add(id);
    const cell = source.cells.get(id);
    if (cell === undefined || destination.cells.get(id) !== cell) changed.add(id);
    for (const inner of cell?.binding ? variablesIn(cell.binding) : []) {
      const known = referrers.get(inner);
      if (known) known.push(id);
      else referrers.set(inner, [id]);
      pending.push(inner);
    }
  }
  const spreading = [...changed];
  for (let id = spreading.pop(); id !== undefined; id = spreading.pop()) {
    for (const referrer of referrers.get(id) ?? []) {
      if (changed.has(referrer)) continue;
      changed.add(referrer);
      spreading.push(referrer);
    }
  }
  return changed;
}

/**
 * VC's st-choice: once an alternative succeeds, the alternatives after it run
 * on its heap, not on the heap they were forked with. Bound variables are
 * replaced by their values: x is 1 in the branch that ran
 * `x := (1 | 2); write(r, (x,))`, so the next branch, where x is 2, receives
 * (1,). The cells the heap still needs, unknowns and closure captures, stay
 * shared when the two branches, cloned from one store, still agree on them and
 * on everything their bindings reach; an outer proxy stays the same outer cell.
 * Any other cell is copied in with its binding, like an answer.
 */
export function handOverHeap(source: Store, destination: Store): void {
  const proxies = new Map(
    [...destination.outerVariables].map(([inner, outer]) => [outer, inner] as const),
  );
  const changed = changedCells(source, destination);
  const variables = new Map<VariableId, Variable>();
  function copyVariable(id: VariableId): Variable {
    const outerId = source.outerVariables.get(id);
    if (outerId !== undefined) {
      // The same outer cell, whatever local id this branch gave its proxy.
      const local = proxies.get(outerId);
      if (local !== undefined) return { kind: "variable", id: local };
      // Not seen here yet: a new proxy, which the next refresh fills in.
      const cell = cellAt(source, id);
      const proxy = freshVariable(destination, cell.name, cell.frame);
      destination.outerVariables.set(proxy.id, outerId);
      proxies.set(outerId, proxy.id);
      return proxy;
    }
    if (!changed.has(id) && source.cells.has(id)) return { kind: "variable", id };
    const existing = variables.get(id);
    if (existing) return existing;
    const cell = cellAt(source, id);
    const variable = freshVariable(destination, cell.name, cell.frame);
    // Register now and bind later: closures may capture themselves, and a long
    // chain of captures must not grow the call stack.
    variables.set(id, variable);
    if (cell.binding !== null) unbound.push([cell.binding, variable]);
    return variable;
  }
  const unbound: [Value, Variable][] = [];
  destination.heap.clear();
  for (const [id, value] of source.heap) {
    destination.heap.set(id, substituteBound(source, value, copyVariable));
  }
  for (let next = unbound.pop(); next !== undefined; next = unbound.pop()) {
    const [binding, variable] = next;
    bindVariable(destination, variable, mapVariables(binding, copyVariable));
  }
  // The receiving branch has made no writes of its own: it waited for this heap.
  destination.written.clear();
  for (const id of source.written) destination.written.add(id);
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
        destination.heap.set(id, substituteBound(source, value, copyVariable));
      }
      for (const id of source.written) destination.written.add(id);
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

/**
 * A value as it reads through the store, for showing or reporting it: the
 * same as dereference, but no read of an open capture (Store.opens), which
 * only the steps of a world make.
 */
export function inspect(store: Store, value: Value): Value {
  let current = value;
  while (current.kind === "variable") {
    const binding = cellAt(store, current.id).binding;
    if (binding === null) return current;
    current = binding;
  }
  if (current.kind === "skolem" && store.world !== null) {
    return resolveSkolem(store.world.current, current);
  }
  return current;
}

export function dereference(store: Store, value: Value): Value {
  let current = value;
  while (current.kind === "variable") {
    const binding = cellAt(store, current.id).binding;
    if (binding === null) {
      // An open capture read (Store.opens): the world now rests on its being unbound.
      if (store.world !== null && store.opens.has(current.id)) store.world.readsOpen = true;
      return current;
    }
    current = binding;
  }
  // A skolem reads as what its world assumes it to be: a tuple, or a fixed integer.
  if (current.kind === "skolem" && store.world !== null) {
    return resolveSkolem(store.world.current, current);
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
    case "char":
    case "closure":
    case "builtin":
    case "ref":
    case "skolem":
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
  const resolved = inspect(store, value);
  switch (resolved.kind) {
    case "integer":
      return String(resolved.value);
    case "char":
      return charText(resolved.value);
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
      // A string is a tuple of characters (see the char atom), shown as one
      // once every item is known to be a character. () stays ().
      const characters = resolved.items.map((item) => inspect(store, item));
      const text = knownString(characters);
      if (text !== null) return text;
      const contents = resolved.items
        .map((item) => formatValue(store, item, { showInternalNames }))
        .join(", ");
      return `(${contents}${resolved.items.length === 1 ? "," : ""})`;
    }
    case "closure":
      return `<function ${parameterSource(resolved.lambda ?? resolved)}>`;
    case "builtin":
      return resolved.name;
    case "ref":
      return refName(resolved.id);
    case "skolem":
      return store.world === null
        ? `skolem${resolved.id}`
        : markedSkolemText(store.world.current, resolved.id, resolved.offset);
    default:
      return unreachable(resolved);
  }
}

/**
 * `"ab"` for a non-empty tuple whose items are all characters, as funl
 * writes a string; null for anything else, the empty tuple included.
 */
export function knownString(items: readonly Value[]): string | null {
  if (items.length === 0) return null;
  const characters: string[] = [];
  for (const item of items) {
    if (item.kind !== "char") return null;
    characters.push(item.value);
  }
  return stringText(characters);
}

/** Copy data results out of the store while preserving IDs of residual unknowns. */
export function resolveValue(store: Store, value: Value): Value {
  const resolved = inspect(store, value);
  if (resolved.kind === "tuple") {
    return { kind: "tuple", items: resolved.items.map((item) => resolveValue(store, item)) };
  }
  return resolved;
}

/** `ref1`: how values, trace messages and the inspector name a reference. */
export function refName(id: RefId): string {
  return `ref${id}`;
}

/** Fresh variables for the names a parameter pattern binds, shaped like the pattern. */
export function instantiatePattern(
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
