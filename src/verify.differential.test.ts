import { describe, expect, it } from "vite-plus/test";
import {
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

/** Gap 1 of docs/verify.md, "Known open gaps": a Skolemise step whose type forks, not marked. */
const SKOLEMISE_FORK = "known gap 1: a fork inside an ascription's assume does not mark the branch";
/** Gap 2: a run's effect order depends on the whole program, verify reads the definition. */
const REFERENCES =
  "known gap 2: a program that mentions alloc holds what the definition alone does not";
/** Gap 3: a world's blocker confirmed by a run stuck at another of its blockers only. */
const OTHER_BLOCKER =
  "known gap 3: a witness confirms a stuck finding by a run stuck at another blocker";
/**
 * Not yet in docs/verify.md: verify's own effect gate holds work behind a
 * for over a tuple of unknown length (its rounds may still use references,
 * in a program that has them), where a run's rounds have ended and hold
 * nothing: a world then waits or fails where the run does not.
 */
const EFFECT_GATE =
  "new: a for checked per item kind holds later work by the effect gate, which a run's ended rounds do not";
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
      "g(n: any)<fails>: int := fail; t(n: any) := 1 | fail; f(x: tuple)<fails> := { z: any; q0 := all{ { one{ z > 0 }; g[0] } }; for (v: (1,); q0 = ()) { one{ z > 0 } }; kz1: t := 1; z = kz1 }",
    kind: "unreported",
    mode: "program",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "()",
    reason: SKOLEMISE_FORK,
  },
  {
    source:
      "pt(n: any) := n; g(n: any)<fails>: int := fail; t(n: any) := 1 | fail; f(x: pt)<fails> := { z: any; q0 := all{ { one{ z > 0 }; g[x] } }; for (v: (1,); q0 = ()) { one{ z > 0 } }; kz2: t := 1; z = kz2 }",
    kind: "unreported",
    mode: "program",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "0",
    reason: SKOLEMISE_FORK,
  },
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
    source:
      "pt(n: any) := n; g(n: any)<fails>: int := fail; t(n: any) := 1 | fail; f(x: pt)<succeeds> := { z: any; q0 := all{ { one{ z > 0 }; g[0] } }; for (v: (1,); q0 = ()) { one{ z > 0 } }; kz1: t := 1; z = kz1 }",
    kind: "proved-violated",
    mode: "program",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "0",
    reason: SKOLEMISE_FORK,
  },
  {
    source:
      "pt(n: any) := n; g(n: any)<fails>: int := fail; t(n: any) := 1 | fail; f(x: pt)<succeeds> := { z: any; q0 := all{ { one{ z > 0 }; g[0] } }; for (v: (1,); q0 = ()) { one{ z > 0 } }; kz1: t := 1; z = kz1 }",
    kind: "proved-violated",
    mode: "alloc-context",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "0",
    reason: SKOLEMISE_FORK,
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
    source:
      "g(n: any)<fails>: int := fail; t(n: any) := 1 | fail; f(x: int)<decides> := { z: any; q0 := all{ { one{ z > 0 }; g[0] } }; for (q0 = ()) { one{ z > 0 } }; kz2: t := 1; z = kz2 }",
    kind: "proved-violated",
    mode: "program",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "0",
    reason: SKOLEMISE_FORK,
  },
  {
    source:
      "g(n: any)<fails>: int := fail; t(n: any) := 1 | fail; f(x: int)<decides> := { z: any; q0 := all{ { one{ z > 0 }; g[0] } }; for (q0 = ()) { one{ z > 0 } }; kz2: t := 1; z = kz2 }",
    kind: "proved-violated",
    mode: "alloc-context",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "0",
    reason: SKOLEMISE_FORK,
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
      "g(n:any)<fails>:int := fail; t(n:any) := 1 | fail; f(x:int)<succeeds> := { z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }",
    kind: "proved-violated",
    mode: "program",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "0",
    reason: SKOLEMISE_FORK,
  },
  {
    source:
      "g(n:any)<fails>:int := fail; t(n:any) := 1 | fail; f(x:int)<succeeds> := { z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }",
    kind: "proved-violated",
    mode: "alloc-context",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "0",
    reason: SKOLEMISE_FORK,
  },
  {
    source: "f(x:tuple)<decides> := { x[1]=0; for(c:x){if(c=0)then{fail}else{h:any; h[0]}} }",
    kind: "proved-violated",
    mode: "alloc-context",
    key: "stuck: Application waits for its function or tuple. for waits its turn: earlier work may still use references.",
    argument: "(-2, 0)",
    reason: REFERENCES,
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
      "g(n:any)<fails>:int := fail; t(n:any) := 1 | fail; f(x:tuple)<decides> := { x[3]=0; x[0]=7; z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }",
    kind: "proved-violated",
    mode: "program",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "(7, 0, 0, 0)",
    reason: SKOLEMISE_FORK,
  },
  {
    source:
      "g(n:any)<fails>:int := fail; t(n:any) := 1 | fail; f(x:tuple)<decides> := { x[3]=0; x[0]=7; z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }",
    kind: "proved-violated",
    mode: "alloc-context",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "(7, 0, 0, 0)",
    reason: SKOLEMISE_FORK,
  },
  {
    source:
      "g(n:any)<fails>:int := fail; t(n:any) := 1 | fail; f(x:int)<succeeds> := { x >= 0; z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }",
    kind: "unreported",
    mode: "program",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "0",
    reason: SKOLEMISE_FORK,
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
      "g(n:any)<fails>:int := fail; t(n:any) := 1 | fail; f(x:int)<decides> := if(x=0)then{ord(0)}else{ z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }",
    kind: "unreported",
    mode: "program",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "1",
    reason: SKOLEMISE_FORK,
  },
  {
    source:
      "g(n:any)<fails>:int := fail; t(n:any) := 1 | fail; f(x:int)<fails> := if(x=0)then{ z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }else{1}",
    kind: "unreported",
    mode: "program",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "0",
    reason: SKOLEMISE_FORK,
  },
  {
    source:
      "g(n:any)<fails>:int := fail; t(n:any) := 1 | fail; f(x:int)<fails> := if(x=0)then{ z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }else{1}",
    kind: "always",
    mode: "program",
    key: "declared <fails>, but this function succeeds",
    argument: "0",
    reason: SKOLEMISE_FORK,
  },
  {
    source:
      "g(n:any)<fails>:int := fail; t(n:any) := 1 | fail; f(x:tuple)<decides> := { x[3]=0; x[0]=1; z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }",
    kind: "proved-violated",
    mode: "program",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "(1, 0, 0, 0)",
    reason: SKOLEMISE_FORK,
  },
  {
    source:
      "g(n:any)<fails>:int := fail; t(n:any) := 1 | fail; f(x:tuple)<decides> := { x[3]=0; x[0]=1; z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }",
    kind: "proved-violated",
    mode: "alloc-context",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "(1, 0, 0, 0)",
    reason: SKOLEMISE_FORK,
  },
  {
    source:
      "g(n:any)<fails>:int := fail; t(n:any) := 1 | fail; f(x:tuple)<decides> := { x[3]=7; x[0]=8; x[1]=9; z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }",
    kind: "proved-violated",
    mode: "program",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "(8, 9, 0, 7)",
    reason: SKOLEMISE_FORK,
  },
  {
    source:
      "g(n:any)<fails>:int := fail; t(n:any) := 1 | fail; f(x:tuple)<decides> := { x[3]=7; x[0]=8; x[1]=9; z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }",
    kind: "proved-violated",
    mode: "alloc-context",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "(8, 9, 0, 7)",
    reason: SKOLEMISE_FORK,
  },
  {
    source:
      'label(n:any) := "alloc"; f(x:tuple)<decides> := { x[1]=0; for(c:x){if(c=0)then{fail}else{h:any; h[0]}} }',
    kind: "proved-violated",
    mode: "alloc-context",
    key: "stuck: Application waits for its function or tuple. for waits its turn: earlier work may still use references.",
    argument: "(-2, 0)",
    reason: REFERENCES,
  },
  {
    source:
      "g(n: any)<fails>: int := fail; t(n: any) := 1 | fail; f(x: tuple)<decides> := { z: any; q0 := all{ { one{ z > 0 }; g[x] } }; for (v: (1,); q0 = ()) { one{ z > 0 } }; kz1: t := 1; z = kz1 }",
    kind: "proved-violated",
    mode: "program",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "()",
    reason: SKOLEMISE_FORK,
  },
  {
    source:
      "g(n: any)<fails>: int := fail; t(n: any) := 1 | fail; f(x: tuple)<decides> := { z: any; q0 := all{ { one{ z > 0 }; g[x] } }; for (v: (1,); q0 = ()) { one{ z > 0 } }; kz1: t := 1; z = kz1 }",
    kind: "proved-violated",
    mode: "alloc-context",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "()",
    reason: SKOLEMISE_FORK,
  },
  {
    source:
      "m(n: any) := alloc(n); f(x: tuple)<fails> := { for (c: x) { () + 1 }; for (c: x) { one{ () + 1 } }; (fail | fail) }",
    kind: "replay",
    mode: "program",
    key: "the world says 0, the run stuck",
    argument: "(0,)",
    reason: EFFECT_GATE,
  },
  {
    source:
      "m(n: any) := alloc(n); f(x: tuple)<fails> := { for (c: x) { () + 1 }; for (c: x) { one{ () + 1 } }; (fail | fail) }",
    kind: "proved-violated",
    mode: "program",
    key: "stuck: + adds two integers or appends two tuples, not one of each.",
    argument: "(0,)",
    reason: EFFECT_GATE,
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
    source:
      "g(n:any)<fails>:int := fail; t(n:any) := 1 | fail; id(n:int) := n; f(x:tuple)<decides> := { x[3]=0; x[0]=id[7]; z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }",
    kind: "proved-violated",
    mode: "program",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "(7, 0, 0, 0)",
    reason: SKOLEMISE_FORK,
  },
  {
    source:
      "g(n:any)<fails>:int := fail; t(n:any) := 1 | fail; id(n:int) := n; f(x:tuple)<decides> := { x[3]=0; x[0]=id[7]; z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }",
    kind: "proved-violated",
    mode: "alloc-context",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "(7, 0, 0, 0)",
    reason: SKOLEMISE_FORK,
  },
  {
    source:
      "g(n:any)<fails>:int := fail; t(n:any) := 1 | fail; mark(n:int) := 7; f(x:tuple)<decides> := { x[3]=0; x[0]=mark[0]; z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }",
    kind: "proved-violated",
    mode: "program",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "(7, 0, 0, 0)",
    reason: SKOLEMISE_FORK,
  },
  {
    source:
      "g(n:any)<fails>:int := fail; t(n:any) := 1 | fail; mark(n:int) := 7; f(x:tuple)<decides> := { x[3]=0; x[0]=mark[0]; z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }",
    kind: "proved-violated",
    mode: "alloc-context",
    key: "stuck: > needs two known integer operands. An earlier computation may still introduce a choice. for waits: round 1's body is unfinished, so its tuple is not complete yet. one waits: an earlier alternative is unresolved.",
    argument: "(7, 0, 0, 0)",
    reason: SKOLEMISE_FORK,
  },
  {
    source: "f(x: tuple)<decides> := { r0 := for (c: x; { c = 0; () + 1 }) { 1 }; (1 | 2) }",
    kind: "replay",
    mode: "program",
    key: "the world says 2, the run stuck",
    argument: "(0, (1, 2))",
    reason: WITNESS_OUTSIDE,
  },
  {
    source:
      "f(x: tuple)<succeeds> := { r0 := for (c: x) { () + 1 }; r1 := for (c: x) { c > 0 }; if (1) then { 1 } else { var w := 0; w } }",
    kind: "replay",
    mode: "program",
    key: "the world says stuck, the run 0",
    argument: "(0,)",
    reason: EFFECT_GATE,
  },
  {
    source:
      "f(x: tuple)<succeeds> := { r0 := for (c: x) { () + 1 }; r1 := for (c: x) { c > 0 }; if (1) then { 1 } else { var w := 0; w } }",
    kind: "witness-site",
    mode: "program",
    key: "declared <succeeds>, but this function may get stuck: + adds two integers or appends two tuples, not one of each. for waits its turn: earlier work may still use references. if waits its turn: earlier work may still use references.",
    argument: "(1, 1)",
    reason: EFFECT_GATE,
  },
  {
    source:
      "f(x: tuple)<succeeds> := { r0 := for (c: x) { () + 1 }; r1 := for (c: x) { c > 0 }; if (1) then { 1 } else { var w := 0; w } }",
    kind: "unreported",
    mode: "program",
    key: "fails",
    argument: "(0,)",
    reason: EFFECT_GATE,
  },
  {
    source:
      "f(x: tuple)<succeeds> := { r0 := for (c: x) { () + 1 }; r1 := for (c: x) { c > 0 }; if (1) then { 1 } else { var w := 0; w } }",
    kind: "unreported",
    mode: "program",
    key: "stuck: + adds two integers or appends two tuples, not one of each.",
    argument: "(1, 1)",
    reason: EFFECT_GATE,
  },
  {
    source:
      "f(x: tuple)<succeeds> := { r0 := for (c: x) { () + 1 }; r1 := for (c: x) { c > 0 }; if (1) then { 1 } else { var w := 0; w } }",
    kind: "unreported",
    mode: "program",
    key: "stuck: + adds two integers or appends two tuples, not one of each. > only accepts integers.",
    argument: "((1, 2), 3)",
    reason: EFFECT_GATE,
  },
  {
    source:
      "f(x: tuple)<succeeds> := { r0 := for (c: x) { () + 1 }; r1 := for (c: x) { c > 0 }; if (1) then { 1 } else { var w := 0; w } }",
    kind: "unreported",
    mode: "program",
    key: "stuck: + adds two integers or appends two tuples, not one of each. > only accepts integers, not characters.",
    argument: '"ab"',
    reason: EFFECT_GATE,
  },
  {
    source:
      "f(x: tuple)<succeeds> := { r0 := for (c: x) { () + 1 }; r1 := for (c: x) { c > 0 }; if (1) then { 1 } else { var w := 0; w } }",
    kind: "unreported",
    mode: "program",
    key: "stuck: + adds two integers or appends two tuples, not one of each. > only accepts integers, not characters. > only accepts integers.",
    argument: "('a', ())",
    reason: EFFECT_GATE,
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
