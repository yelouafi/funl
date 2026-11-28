/*
 * The oracle side of clean worlds (docs/verify.md, "Clean worlds"): what a
 * proof on clean worlds claims of concrete runs, checked by running them.
 * Used by the tests (src/verify.clean.test.ts); it is not part of verify.
 */
import type { Expression } from "../ast.ts";
import { Machine } from "../machine.ts";
import type { StepEvent } from "../machine.state.ts";
import type { Lambda } from "../runtime.ts";
import { plainCallOf } from "../verify.examples.ts";

/**
 * The functions a program defines at top level, `name := (p) => …`, each
 * followed by more of the program: the ones a call can be run of
 * (plainCallOf in src/verify.examples.ts).
 */
export function topLevelDefinitions(program: Expression): Map<Lambda, string> {
  const found = new Map<Lambda, string>();
  let node = program;
  for (;;) {
    if (node.kind === "exists") node = node.body;
    else if (node.kind === "sequence") {
      const { first } = node;
      if (first.kind === "equal" && first.left.kind === "variable" && first.right.kind === "lambda")
        found.set(first.right, first.left.name);
      node = node.second;
    } else return found;
  }
}

/**
 * Whether a concrete call waits: run `all{ f[argument] }` at the end of the
 * program (plainCallOf) and read its steps. "call": some task inside the
 * call's search took a blocked transition, at any depth; "context": only
 * the search's own task waited, held back by the program around it (an
 * earlier statement that still waits, the effect order); "none": neither;
 * "cut": the run did not end within the steps. A proof on clean worlds
 * says a ground call of the function waits nowhere inside: what holds it
 * back is the program around it (docs/verify.md, "What "proved" claims").
 */
export function callWaits(
  program: Expression,
  lambda: Lambda,
  argument: string,
  steps = 20_000,
): "call" | "context" | "none" | "cut" {
  const plain = plainCallOf(program, lambda, argument);
  if (plain === null) throw new Error("the function is not defined at top level");
  let machine: Machine;
  const events: StepEvent[] = [];
  try {
    machine = new Machine(plain);
    for (let count = 0; ; count++) {
      if (count >= steps) return "cut";
      const event = machine.step();
      if (event === null) break;
      events.push(event);
    }
  } catch {
    return "cut";
  }
  const result = machine.run(0);
  if (result.status === "limited" || result.status === "error") return "cut";
  // The injected search is marked by an empty source (plainCallOf).
  const calls = new Set(
    result.snapshot.branches.flatMap((branch) =>
      (branch.searches ?? [])
        .filter((search) => search.source?.start === -1 && search.source.end === -1)
        .map((search) => search.taskId),
    ),
  );
  const inner = (event: StepEvent): boolean =>
    event.kind === "suspend" || (event.searchEvent !== undefined && inner(event.searchEvent));
  let found: "call" | "context" | "none" = "none";
  for (const event of events) {
    if (event.taskId === null || !calls.has(event.taskId)) continue;
    if (event.searchEvent !== undefined && inner(event.searchEvent)) return "call";
    if (event.kind === "suspend") found = "context";
  }
  return found;
}
