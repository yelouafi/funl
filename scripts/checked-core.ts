// Run the same closed searches on Coq's evaluator and the ordinary funl Machine.
// Each source and reference observation comes from one MachineProbes.v term.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import {
  closeSync,
  copyFileSync,
  mkdtempSync,
  openSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { Machine } from "../src/machine.ts";
import { parse } from "../src/parser.ts";
import { replay } from "../src/testing/replay.oracle.ts";

const core = new URL("../experiments/checked-core/", import.meta.url);

function referenceRows(): string[] {
  const cwd = mkdtempSync(join(tmpdir(), "funl-coq-"));
  try {
    const compile = (file: string, output: number | "ignore" = "ignore") =>
      execFileSync("coqc", [file], { cwd, stdio: ["ignore", output, "inherit"] });
    for (const file of ["Core.v", "MachineProbes.v"]) {
      copyFileSync(new URL(file, core), join(cwd, file));
      compile(file);
    }
    writeFileSync(
      join(cwd, "PrintProbes.v"),
      `From Coq Require Import String.
Open Scope string_scope.
Require Import MachineProbes.
Goal True.
  printProbes. exact I.
Qed.
`,
    );
    const rows = join(cwd, "probes.txt");
    const output = openSync(rows, "w");
    try {
      compile("PrintProbes.v", output);
    } finally {
      closeSync(output);
    }
    return readFileSync(rows, "utf8").trim().split(/\r?\n/u);
  } finally {
    rmSync(cwd, { recursive: true, force: true });
  }
}

type Comparison = "shared" | "nested" | "blocked" | "discarded";

function readProbe(line: string): {
  tag: Comparison;
  source: string;
  ending: "done" | "wrong";
  answers: string[];
} {
  // The printer emits a quoted line with no escaping in this fragment.
  assert.ok(line.startsWith('"probe#') && line.endsWith('"'), line);
  const fields = line.slice(1, -1).split("#");
  assert.equal(fields.length, 5, line);
  const [, tag, source, ending, results] = fields;
  assert.ok(tag === "shared" || tag === "nested" || tag === "blocked" || tag === "discarded", line);
  assert.ok(source && (ending === "done" || ending === "wrong"), line);
  assert.ok(results !== undefined && (results === "" || results.endsWith(";")), line);
  const answers = results === "" ? [] : results.slice(0, -1).split(";");
  return { tag, source, ending, answers };
}

// The four differences are checked, never skipped. A change on either
// side should trigger review even if it makes the outcomes agree.
function compare(line: string): Comparison {
  const { tag, source, ending, answers } = readProbe(line);
  const result = new Machine(parse(source)).run(500);
  const actual = result.answers.map((answer) => answer.text);
  assert.equal(ending, tag === "shared" ? "done" : "wrong", source);
  assert.equal(result.status, tag === "blocked" ? "stuck" : "complete", source);
  if (tag === "shared") {
    assert.deepEqual(actual, answers, source);
    return tag;
  }
  assert.deepEqual(answers, [], source);
  assert.deepEqual(actual, tag === "nested" ? ["((1, 2),)"] : [], source);
  if (tag === "blocked" || tag === "discarded") {
    assert.ok(
      result.events.some((event) => event.kind === "suspend"),
      source,
    );
  }
  if (tag === "discarded") {
    const { report, runs, mismatches, skipped } = replay(
      `f(u: int)<decides> := { ${source} }`,
      "f",
    );
    assert.equal(report.verdict, "inconclusive", source);
    assert.deepEqual(report.inconclusive, [{ kind: "waited" }], source);
    assert.ok(runs > 0, source);
    assert.deepEqual(mismatches, [], source);
    assert.deepEqual(skipped, [], source);
  }
  console.log(`[${tag}] ${source}  Coq Wrong, Machine ${result.status} ${JSON.stringify(actual)}`);
  return tag;
}

const counts: Record<Comparison, number> = { shared: 0, nested: 0, blocked: 0, discarded: 0 };
for (const line of referenceRows()) {
  counts[compare(line)]++;
}
assert.deepEqual(counts, { shared: 131, nested: 1, blocked: 2, discarded: 1 });
console.log(`${counts.shared} exact matches and 4 expected differences verified.`);
