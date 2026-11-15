import { describe, expect, it } from "vite-plus/test";
import { Machine } from "../machine.ts";
import { parse } from "../parser.ts";
import { findExample } from "./catalog.ts";
import { isKeyEvent } from "./eventSignificance.ts";
import { nextStop, previousStop, stepBatch } from "./timeTravel.ts";

// Key events of the constrained sum are transitions 7, 12, 17, 20, 21, …
const trace = new Machine(parse(findExample("constrainedSum").source)).run().events;

describe("history navigation", () => {
  it("lands just before the same key events that forward stepping stops before", () => {
    expect(nextStop(trace, 0, isKeyEvent)).toBe(6);
    expect(nextStop(trace, 6, isKeyEvent)).toBe(11);
    expect(previousStop(trace, 11, isKeyEvent)).toBe(6);
    // A state between stops goes back to the position before the last key event.
    expect(previousStop(trace, 9, isKeyEvent)).toBe(6);
  });

  it("goes back to the initial state and stops at the end of the recorded trace", () => {
    expect(previousStop(trace, 6, isKeyEvent)).toBe(0);
    expect(nextStop(trace, 130, isKeyEvent)).toBeNull();
    expect(nextStop(trace, 6, () => true)).toBe(7);
  });

  it("falls back to the initial state when earlier events were trimmed", () => {
    expect(previousStop(trace.slice(20), 20, isKeyEvent)).toBe(0);
  });

  it("groups a key event with the wiring a Step runs after it", () => {
    expect(stepBatch(trace, 6, isKeyEvent).map((event) => event.step)).toEqual([1, 2, 3, 4, 5, 6]);
    expect(stepBatch(trace, 11, isKeyEvent).map((event) => event.step)).toEqual([7, 8, 9, 10, 11]);
    expect(stepBatch(trace, 0, isKeyEvent)).toEqual([]);
  });
});
