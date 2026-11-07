import { describe, expect, it } from "vite-plus/test";
import { Machine } from "../machine.ts";
import { parse } from "../parser.ts";
import { findExample } from "./catalog.ts";
import { isKeyEvent } from "./eventSignificance.ts";
import { nextStop, previousStop } from "./timeTravel.ts";

const trace = new Machine(parse(findExample("constrainedSum").source)).run().events;

describe("history navigation", () => {
  it("moves between the same key events that forward stepping stops at", () => {
    expect(nextStop(trace, 0, isKeyEvent)).toBe(7);
    expect(nextStop(trace, 7, isKeyEvent)).toBe(12);
    expect(previousStop(trace, 12, isKeyEvent)).toBe(7);
    // A state between stops goes back to the stop before it.
    expect(previousStop(trace, 10, isKeyEvent)).toBe(7);
  });

  it("goes back to the initial state and stops at the end of the recorded trace", () => {
    expect(previousStop(trace, 7, isKeyEvent)).toBe(0);
    expect(nextStop(trace, 41, isKeyEvent)).toBeNull();
    expect(nextStop(trace, 7, () => true)).toBe(8);
  });

  it("falls back to the initial state when earlier events were trimmed", () => {
    expect(previousStop(trace.slice(20), 21, isKeyEvent)).toBe(0);
  });
});
