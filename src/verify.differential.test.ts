import { describe, expect, it } from "vite-plus/test";
import {
  doubtRepros,
  knownGaps,
  oracleRepros,
  otherRepros,
  saysNothing,
} from "./testing/approximations.corpus.ts";
import { check, fuzz } from "./testing/differential.oracle.ts";
import type { Failure, FailureKind, Mode } from "./testing/differential.oracle.ts";

/*
 * The differential oracle (docs/verify.md, "Oracles"): generated programs,
 * and the corpus of hand-found repros, verified and held to the Machine. A
 * fixed range of seeds runs here; a longer one with FUNL_FUZZ=<count> (and
 * FUNL_FUZZ_SEED=<first seed>), which also runs tuples of length 3 over the
 * whole item pool.
 *
 * Failures found and not fixed are listed below, each by its program (the
 * shrunk one for a generated program), the kind of failure, the mode it was
 * found in, and its key, the disputed claim or blocker; with why. Every
 * distinct failure of a generated program is shrunk on its own, so a new
 * failure is never hidden behind a known one of the same program. A listed
 * failure that no longer happens is reported, so the list shrinks as
 * verify is fixed.
 */

const LONG = Number(process.env["FUNL_FUZZ"] ?? 0);
const FIRST = Number(process.env["FUNL_FUZZ_SEED"] ?? 0);
const COUNT = LONG > 0 ? LONG : 150;

interface Known {
  readonly source: string;
  readonly kind: FailureKind;
  readonly mode: Mode;
  readonly key: string;
  /** The argument it fails on, run again by the regression below. */
  readonly argument: string | null;
  readonly reason: string;
}

/** Gap 3: a world's blocker confirmed by a run stuck at another of its blockers only. */
const OTHER_BLOCKER =
  "known gap 3: a witness confirms a stuck finding by a run stuck at another blocker";
/**
 * Not yet in docs/verify.md: replay's witnesses of a tuple of unknown
 * length ignore what the world says of its items (Skolem.allowed) or of a
 * for's result: the witness is outside its world (src/world.witnesses.ts).
 */
const WITNESS_OUTSIDE = "new: a replay witness outside its world's every-item facts";
/** Gap 4: a witness lost while a generator runs (the snapshot has no for-result task yet). */
const LOST_WITNESS = "known gap 4: a for's stuck finding finds no example, though a run shows it";
/**
 * Not yet in docs/verify.md: verify's example search reads a body's count
 * per alternative of the parameter's matches from the checked form, whose
 * check stops at the first wrong count and holds the alternatives after
 * it: a count that only a later alternative breaks finds no example.
 */
const COUNT_EXAMPLE =
  "new: a count broken in a later alternative of the parameter's matches finds no example";

const KNOWN: readonly Known[] = [
  {
    source:
      "pt(n: int)<iterates> := n | (n + 1); d(n: int)<decides>: int := n; f(x: pt)<succeeds> := { q0 := d(x); q3 := all{ 1 }; k6 := { h7: any; h7[0] }; for (v: q3) { one{ () + 1 } }; (fail | fail) }",
    kind: "witness-site",
    mode: "program",
    key: "declared <succeeds>, but this function may get stuck: d(x) gave no result, but its results must be exactly one: the check is stuck. Application waits for its function or tuple. + adds two integers or appends two tuples, not one of each. for waits: round 1's body is unfinished, so its tuple is not complete yet. An earlier computation may still introduce a choice.",
    argument: "0",
    reason: OTHER_BLOCKER,
  },
  {
    source: "f(x: tuple)<decides> := { q2 := all{ for (c: x; 1) { () + 1 } } }",
    kind: "unreported",
    mode: "program",
    key: "stuck: + adds two integers or appends two tuples, not one of each.",
    argument: "(0,)",
    reason: LOST_WITNESS,
  },
  {
    source: "d(n: int)<decides>: int := n; f(x: int)<decides> := { d(x); () + 1 }",
    kind: "witness-site",
    mode: "program",
    key: "declared <decides>, but this function may get stuck: d(x) gave no result, but its results must be exactly one: the check is stuck. + adds two integers or appends two tuples, not one of each.",
    argument: "0",
    reason: OTHER_BLOCKER,
  },
  {
    source:
      "pt(n: int)<iterates> := n | (n + 1); d(n: int)<decides>: int := n; f(x: pt)<fails> := { q0 := d(x); q7 := all{ 1 }; for (v: q7) { one{ () + 1 } }; { h10: any; h10[0] }; (fail | fail) }",
    kind: "witness-site",
    mode: "program",
    key: "declared <fails>, but this function may get stuck: d(x) gave no result, but its results must be exactly one: the check is stuck. + adds two integers or appends two tuples, not one of each. for waits: round 1's body is unfinished, so its tuple is not complete yet. Application waits for its function or tuple. An earlier computation may still introduce a choice.",
    argument: "0",
    reason: OTHER_BLOCKER,
  },
  {
    source:
      "d(n:int)<decides>:int := n; f(x:int)<decides> := { if(d[x])then{1}else{ord(0)}; ()+1 }",
    kind: "witness-site",
    mode: "program",
    key: "declared <decides>, but this function may get stuck: ord only accepts characters, not integers. + adds two integers or appends two tuples, not one of each.",
    argument: "0",
    reason: OTHER_BLOCKER,
  },
  {
    source: "f(x:tuple)<decides> := { for(c:x; 1 | (()+1)){ord(0)}; 1 }",
    kind: "missed-example",
    mode: "program",
    key: "declared <decides>, but this function may get stuck (no example found): ord only accepts characters, not integers. + adds two integers or appends two tuples, not one of each.",
    argument: "(0,)",
    reason: LOST_WITNESS,
  },
  {
    source:
      "d(n:int)<decides>:int := n; f(x:int)<decides> := { y := if(d[x])then{1}else{()}; ord(y) }",
    kind: "witness-site",
    mode: "program",
    key: "declared <decides>, but this function may get stuck: ord only accepts characters, not tuples.",
    argument: "0",
    reason: OTHER_BLOCKER,
  },
  {
    source:
      "d(n:int)<decides>:int := n; f(x:int)<decides> := { p := if(d[x])then{(1,())}else{((),1)}; ord(p[0]); ord(p[1]) }",
    kind: "witness-site",
    mode: "program",
    key: "declared <decides>, but this function may get stuck: ord only accepts characters, not tuples. ord only accepts characters, not integers.",
    argument: "0",
    reason: OTHER_BLOCKER,
  },
  {
    source: "t(n:any)<iterates> := 0 | 1; f(x:t)<succeeds> := if(x=0)then{fail}else{1|2}",
    kind: "missed-example",
    mode: "program",
    key: "declared <succeeds>, but this function may give several results (no example found)",
    argument: "0",
    reason: COUNT_EXAMPLE,
  },
  {
    source:
      "d(n:int)<decides>:int := n; f(x:int)<decides> := check<succeeds>{if(d[x])then{1|2}else{fail}}",
    kind: "witness-site",
    mode: "program",
    key: "declared <decides>, but this function may get stuck: check<succeeds> { if (d[x]) the… gave no result, but its results must be exactly one: the check is stuck.",
    argument: "0",
    reason: OTHER_BLOCKER,
  },
  {
    source:
      "d(n:int)<decides>:int := n; f(x:tuple)<decides> := {x[0]; p:=if(d[1])then{1}else{()}; r:=for(c:x){ord(p)}; r}",
    kind: "witness-site",
    mode: "program",
    key: "declared <decides>, but this function may get stuck: ord only accepts characters, not tuples.",
    argument: "(0,)",
    reason: OTHER_BLOCKER,
  },
  {
    source: "t(n:any)<iterates> := 0|1; f(x:t)<fails> := if(x=0)then{1}else{ord(0)}",
    kind: "missed-example",
    mode: "program",
    key: "declared <fails>, but this function may succeed (no example found)",
    argument: "0",
    reason: COUNT_EXAMPLE,
  },
  {
    source: "f(x: tuple)<decides> := { r0 := for (c: x; { c = 0; () + 1 }) { 1 }; (1 | 2) }",
    kind: "replay",
    mode: "program",
    key: "the world says 2, the run stuck",
    argument: "(0, (1, 2))",
    reason: WITNESS_OUTSIDE,
  },
];

function shown(source: string, failure: Failure, seed?: number): string {
  const { kind, mode, argument, key, claim, machine } = failure;
  return `{ source: ${JSON.stringify(source)}, kind: "${kind}", mode: "${mode}", key: ${JSON.stringify(key)}, argument: ${JSON.stringify(argument)} }${seed === undefined ? "" : ` (seed ${seed})`}\n  f[${argument ?? "?"}]: verify: ${claim}\n  machine: ${machine}`;
}

function known(source: string, failure: Failure): boolean {
  return KNOWN.some(
    (entry) =>
      entry.source === source &&
      entry.kind === failure.kind &&
      entry.mode === failure.mode &&
      entry.key === failure.key,
  );
}

const corpus = [
  ...saysNothing.map((entry) => entry.source),
  ...otherRepros,
  ...knownGaps,
  ...oracleRepros,
  ...Object.values(doubtRepros),
];

describe("the differential oracle", () => {
  it(
    `finds no failure beyond the known ones over ${COUNT} programs from seed ${FIRST}`,
    () => {
      const result = fuzz(FIRST, COUNT, { exhaustive: LONG > 0 });
      const unexplained = result.failures.filter((found) => !known(found.source, found.failure));
      if (LONG > 0) {
        console.log(JSON.stringify({ ...result, failures: result.failures.length }));
      }
      // Generated programs parse, and enough of them are proved and run, or the run holds little.
      expect(result.verdicts["none"] ?? 0).toBe(0);
      // Over a sample large enough to say so: a single seed run alone may be of any verdict.
      if (COUNT >= 50) expect(result.provedAndRun).toBeGreaterThan(COUNT / 10);
      expect(unexplained.map((found) => shown(found.source, found.failure, found.seed))).toEqual(
        [],
      );
    },
    LONG > 0 ? 24 * 3_600_000 : 120_000,
  );

  it("finds no failure beyond the known ones in the corpus of hand-found repros", () => {
    const unexplained = corpus.flatMap((source) =>
      check(source)
        .failures.filter((found) => !known(source, found))
        .map((found) => shown(source, found)),
    );
    expect(unexplained).toEqual([]);
  }, 120_000);

  for (const entry of KNOWN) {
    it(`still fails (${entry.kind}, ${entry.mode}): ${entry.source}`, () => {
      const failures = check(
        entry.source,
        entry.argument === null ? {} : { only: [entry.argument] },
      ).failures;
      // Passing now: remove it from KNOWN.
      expect(
        failures.some(
          (found) =>
            found.kind === entry.kind &&
            found.mode === entry.mode &&
            found.key === entry.key &&
            found.argument === entry.argument,
        ),
        `${entry.reason}: no longer fails`,
      ).toBe(true);
    });
  }
});
