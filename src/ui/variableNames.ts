import { createContext } from "react";
import type { MachineSnapshot, StepEvent } from "../machine.ts";

/**
 * Names the lowering makes, not the program: `$1` for an intermediate value and
 * `'u1` for the parts a match introduces. Source identifiers can contain
 * neither `$` nor `'`. The debugger hides them by default; the machine treats
 * them like any other variable.
 */
export function isInternalName(name: string): boolean {
  return name.startsWith("$") || name.startsWith("'");
}

/**
 * A printed value with the lowering's unknowns left anonymous, for the views
 * that hide them: `(?'u2#5, 3)` reads `(_, 3)`, and a value that is only such an
 * unknown reads as null, i.e. unknown.
 */
export function withoutInternalUnknowns(text: string): string | null {
  const anonymous = text.replace(/\?([$'][A-Za-z0-9_$']*)#\d+/g, "_");
  return anonymous === "_" ? null : anonymous;
}

/**
 * Code text with the names the lowering made written `_₁`, `_₂`, …, for the
 * views that hide them: `'1 = n; 'u1 = n + 1; 'u1` reads `_₁ = n; _₂ = n + 1;
 * _₂`. `numbers` is the numbering so far, owned by the caller and extended
 * here in order of first appearance, so one name keeps its number across rows
 * and steps. The bare names (`'1`, `'u1`, `$1`) and the printed unknowns
 * (`?'u2#8`) of one name share a number; a primed source name like `x'` stays,
 * since its prime follows the name. Subscripts can't be read as a source name.
 * A name cut short by `…` has no number: `_…`.
 */
export function withoutInternalNames(
  text: string,
  numbers: Map<string, number> = new Map(),
): string {
  const numbered = (name: string): string => {
    const number = numbers.get(name) ?? numbers.size + 1;
    numbers.set(name, number);
    return `_${String(number).replace(/\d/g, (digit) => subscripts[Number(digit)] ?? digit)}`;
  };
  return text.replace(
    /\?([$'][A-Za-z0-9_$']*)#\d+|(?<![\w'$?])(['$][A-Za-z0-9_]+)(?![A-Za-z0-9_…])|(?<![\w'$?])['$][A-Za-z0-9_]*(?=…)/g,
    (_token, printed: string | undefined, bare: string | undefined) => {
      const name = printed ?? bare;
      return name === undefined ? "_" : numbered(name);
    },
  );
}

const subscripts = ["₀", "₁", "₂", "₃", "₄", "₅", "₆", "₇", "₈", "₉"];

/** How the machine prints an unknown variable: `?name#id`. A name may carry primes, `x'` or `'u2`. */
export const variableToken = /\?([A-Za-z_$'][A-Za-z0-9_$']*)#(\d+)/g;

/**
 * Names that more than one variable shares in some scope, so their `#id` is
 * needed to tell them apart: a function called twice creates two `p`, for
 * example. Other names are shown without their number.
 *
 * Each search has its own id space (an `all` imports outer variables as new
 * local cells), so names are compared within a branch, its ancestors, and its
 * search only. A name that needs its id somewhere shows it everywhere, so one
 * variable is never printed in two ways.
 */
export function ambiguousNames(
  snapshot: MachineSnapshot | null,
  trace: readonly StepEvent[],
): ReadonlySet<string> {
  const ambiguous = new Set<string>();
  if (snapshot) collectFromSnapshot(snapshot, ambiguous);
  collectFromTrace(trace, ambiguous);
  return ambiguous;
}

/**
 * The same question for a handful of printed texts that share one id space,
 * such as the answers of a finished run: a name printed with two ids.
 */
export function ambiguousNamesIn(texts: readonly string[]): ReadonlySet<string> {
  const idsByName = new Map<string, Set<string>>();
  for (const text of texts) {
    for (const match of text.matchAll(variableToken)) {
      const [, name, id] = match;
      if (name === undefined || id === undefined) continue;
      idsByName.set(name, (idsByName.get(name) ?? new Set()).add(id));
    }
  }
  const ambiguous = new Set<string>();
  for (const [name, ids] of idsByName) if (ids.size > 1) ambiguous.add(name);
  return ambiguous;
}

function collectFromSnapshot(snapshot: MachineSnapshot, ambiguous: Set<string>): void {
  for (const branch of snapshot.branches) {
    // A branch store holds every cell its ancestors created, so one store suffices.
    const seen = new Set<string>();
    for (const { name } of branch.bindings) {
      if (seen.has(name)) ambiguous.add(name);
      seen.add(name);
    }
    for (const search of branch.searches ?? []) collectFromSnapshot(search.snapshot, ambiguous);
  }
}

/**
 * The trace also mentions variables of branches and searches that no longer
 * exist. Group mentions by scope: the chain of branch ids down to the event's
 * own branch. A branch inherits its ancestors' cells, so a branch's mentions are
 * compared with those of its ancestors within the same search.
 */
function collectFromTrace(trace: readonly StepEvent[], ambiguous: Set<string>): void {
  const idsByScope = new Map<string, Map<string, Set<string>>>();
  for (const event of trace) {
    const { scope, innermost } = eventScope(event);
    let names = idsByScope.get(scope);
    if (names === undefined) {
      names = new Map();
      idsByScope.set(scope, names);
    }
    for (const match of innermost.message.matchAll(variableToken)) {
      const [, name, id] = match;
      if (name === undefined || id === undefined) continue;
      names.set(name, (names.get(name) ?? new Set()).add(id));
    }
  }
  for (const scope of idsByScope.keys()) {
    const merged = new Map<string, Set<string>>();
    for (const ancestor of ancestorScopes(scope)) {
      for (const [name, ids] of idsByScope.get(ancestor) ?? []) {
        merged.set(name, new Set([...(merged.get(name) ?? []), ...ids]));
      }
    }
    for (const [name, ids] of merged) if (ids.size > 1) ambiguous.add(name);
  }
}

/**
 * A branch can run several searches, one per task, such as a check for each
 * f(x) it calls, and each has its own id space: a search is named by the
 * task that runs it, `root>4:root.1`.
 */
function eventScope(event: StepEvent): { scope: string; innermost: StepEvent } {
  const path = [event.branchId];
  let innermost = event;
  while (innermost.searchEvent) {
    const task = innermost.taskId;
    innermost = innermost.searchEvent;
    path.push(`${task}:${innermost.branchId}`);
  }
  return { scope: path.join(">"), innermost };
}

/** The scope itself and its ancestor branches within the same search: `a>4:root.1.0` → `a>4:root.1`, `a>4:root`. */
function ancestorScopes(scope: string): string[] {
  const separator = scope.lastIndexOf(">");
  const outer = scope.slice(0, separator + 1);
  const parts = scope.slice(separator + 1).split(".");
  return parts.map((_, index) => outer + parts.slice(0, index + 1).join("."));
}

export const AmbiguousNamesContext = createContext<ReadonlySet<string>>(new Set());
