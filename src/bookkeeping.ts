import type { Operation } from "./runtime.ts";
import { dereference, occursIn } from "./store.ts";
import type { Store } from "./store.ts";

/** Only wiring a fresh, unused expression result is bookkeeping. Never classify
 * evaluation, result production, a real equality check, or a possible failure. */
export function isBookkeeping(store: Store, operation: Operation): boolean {
  if (operation.kind !== "unify") return false;
  const left = dereference(store, operation.left);
  const right = dereference(store, operation.right);
  for (const [destination, value] of [
    [left, right],
    [right, left],
  ] as const) {
    if (destination.kind !== "variable") continue;
    if (store.outerVariables.has(destination.id)) continue;
    if (store.cells.get(destination.id)?.name !== "$discard") continue;
    if (!occursIn(store, destination.id, value)) return true;
  }
  return false;
}
