import { describe, expect, it } from "vite-plus/test";
import * as ast from "./ast.ts";
import type { Value } from "./runtime.ts";
import {
  bindVariable,
  cloneStore,
  createStore,
  formatValue,
  freshVariable,
  handOverHeap,
} from "./store.ts";
import type { Store } from "./store.ts";
import type { Variable } from "./runtime.ts";

/** `length` closures, each capturing the cell of the one before; the first captures `start`. */
function captureChain(store: Store, start: Variable, length: number): Variable {
  let previous = start;
  for (let index = 0; index < length; index++) {
    const next = freshVariable(store, "f");
    const closure: Value = {
      kind: "closure",
      parameter: ast.tuplePattern(),
      body: ast.variable("g"),
      environment: new Map([["g", previous.id]]),
    };
    bindVariable(store, next, closure);
    previous = next;
  }
  return previous;
}

describe("handing a heap on", () => {
  it("copies a long chain of closure captures without growing the stack", () => {
    const source = createStore();
    const previous = captureChain(source, freshVariable(source, "f"), 50_000);
    source.heap.set(1, previous);
    source.written.add(1);
    // A store that shares none of those cells copies every one of them.
    const destination = createStore("read-write", source.refs);
    handOverHeap(source, destination);
    expect(destination.cells.size).toBe(50_000);
    expect(destination.written).toEqual(new Set([1]));
    const handed = destination.heap.get(1);
    expect(handed && formatValue(destination, handed)).toBe("<function ()>");
  });

  it("checks a shared chain whose first capture changed in linear time", () => {
    const source = createStore();
    const leaf = freshVariable(source, "x");
    const top = captureChain(source, leaf, 50_000);
    // Both branches share the chain, but bind its leaf differently.
    const destination = cloneStore(source);
    bindVariable(source, leaf, { kind: "integer", value: 1n });
    bindVariable(destination, leaf, { kind: "integer", value: 2n });
    source.heap.set(1, top);
    handOverHeap(source, destination);
    // Every closure reaches the changed leaf, so the chain is copied: the top
    // closure is substituted into the heap, and the 50,000 cells below it get copies.
    expect(destination.cells.size).toBe(50_001 + 50_000);
  });

  it("checks many captures of one shared, changed chain in linear time", () => {
    const source = createStore();
    const leaf = freshVariable(source, "x");
    const chain = captureChain(source, leaf, 20_000);
    // 20,000 closures each capture the same chain; the heap holds one capturing them all.
    const roots = Array.from({ length: 20_000 }, () => captureChain(source, chain, 1));
    const all = freshVariable(source, "all");
    bindVariable(source, all, {
      kind: "closure",
      parameter: ast.tuplePattern(),
      body: ast.variable("g0"),
      environment: new Map(roots.map((root, index) => [`g${index}`, root.id])),
    });
    const destination = cloneStore(source);
    bindVariable(source, leaf, { kind: "integer", value: 1n });
    bindVariable(destination, leaf, { kind: "integer", value: 2n });
    source.heap.set(1, all);
    handOverHeap(source, destination);
    const before = source.cells.size;
    // Everything reaches the leaf: the roots, the chain and the leaf are copied.
    expect(destination.cells.size).toBe(before + 20_000 + 20_000 + 1);
  });
});
