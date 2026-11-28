/*
 * The reviewers' repros of docs/verify.md, "Verify's own approximations
 * are never evidence": programs verify says nothing of, each with how the
 * Machine runs it on some arguments. src/verify.approximations.test.ts
 * holds each to its verdict and runs; the differential oracle's corpus
 * (src/verify.differential.test.ts) runs each through its checks too.
 *
 * Copied from branch verify-unknown-length for the clean-worlds experiment
 * (src/verify.clean.test.ts). main has no `ord` built-in, so each `ord(e)`
 * of the branch is written `(e + 'a')` here: stuck on an integer or a
 * tuple, as `ord` is.
 */

// A later loop whose round holds: its one{…} waits, and (fail | fail) behind it.
export const holding = "for (v: q) { one{ () + 1 } }; (fail | fail)";
export const d = "d(n: int)<decides>: int := n; ";
const ranged = "g(n: int)<succeeds>: t := (0,); f(n: int)<fails> := g[n]";
// b's last choice binds z, which its first for waits on; on () a run's r is
// () at once, and the second for's one{…} holds the choice: stuck.
// b2's u comes from a for whose rounds run a for of their own, whose rounds
// fork; on ("a", "") a run's r is () at once, the one{…} holds that fork,
// and u never comes: stuck.
const nested =
  "b(x: tuple) := { t := x[1]; tuple[t]; z: any; r := for (c: t) { z > 0; c }; for (v: (1,); r = ()) { one{ z > 0 } }; u := for (n: x) { a := for (m: x) { 1 | fail }; 1 }; if (int[u[0]]) then { z = 1 } else { z = 1 }; 1 }; ";
const early =
  "b(x: tuple) := { z: any; r := for (c: x) { z > 0; c }; for (v: (1,); r = ()) { one{ z > 0 } }; ({ z = 1; 1 } | { z = 1; fail }); 1 }; ";

/** Programs verify says nothing of, with how the Machine runs them. */
export const saysNothing: readonly {
  readonly name: string;
  readonly source: string;
  readonly runs: readonly (readonly [string, string, readonly string[]])[];
}[] = [
  {
    name: "a filtered for that waits, inside an all",
    source: `f(x: tuple)<decides> := { x[1] = 0; q := all{ (for (c: x; 1 | (c = 1; () + 1)) { c = 1; (1 | 2) }) | 1 }; ${holding} }`,
    runs: [
      ["(0, 0)", "stuck", []],
      ["(1, 0)", "complete", []],
    ],
  },
  {
    name: "a for that waits, inside an all",
    source: `f(x: tuple)<decides> := { x[1] = 0; q := all{ (for (c: x) { if (c = 1) then { 1 | one{ () + 1 } } else { fail | fail } }) | 1 }; ${holding} }`,
    runs: [
      ["(0, 0)", "stuck", []],
      ["(1, 0)", "complete", []],
    ],
  },
  {
    name: "a for stuck only where a call fails, in a filter",
    source: `${d}f(x: tuple)<decides> := { s := for (c: x; if (c = 1) then { q := for (n: x) { d(n) }; ${holding} } else { 1 }) { fail }; s }`,
    runs: [
      ["(1, 0)", "stuck", []],
      ["(0, 1)", "complete", []],
    ],
  },
  {
    name: "a for stuck only where a call fails",
    source: `${d}f(x: tuple)<decides> := { q := for (n: x) { d(n) }; ${holding} }`,
    runs: [["(1,)", "stuck", []]],
  },
  {
    name: "a round stuck only inside such a for",
    source: `${d}f(x: tuple)<decides> := { x[0] = 0; r := for (c: x) { p := for (n: x) { d(n) }; p }; q := r + (1,); ${holding} }`,
    runs: [["(0,)", "stuck", []]],
  },
  {
    name: "a for that waits on what is never bound, which a run over () ends",
    source: `f(x: tuple)<decides> := exists y { r := for (c: x) { y > 0; c }; q := r + (1,); ${holding} }`,
    runs: [
      ["()", "stuck", []],
      ["(1,)", "complete", []],
    ],
  },
  {
    name: "a choice of work before a for that waits, which a binding wakes",
    source:
      "f(x: tuple)<decides> := { q: any; h: any; y: any; for (v: q) { one{ () + 1 } }; for (v: h) { fail | fail }; r := for (c: x; y > 0) { 1 }; q = r + (1,); h = (1,); 1 }",
    runs: [
      ["()", "stuck", []],
      ["(1,)", "complete", []],
    ],
  },
  {
    name: "a choice released while the for's filter is half done",
    source:
      "f(x: tuple)<decides> := { q: any; h: any; y: any; z: any; for (v: q) { one{ () + 1 } }; for (v: h) { fail | fail }; r := for (c: x; y > 0; z > 0) { 1 }; q = r + (1,); h = (1,); y = 1; 1 }",
    runs: [["()", "stuck", []]],
  },
  {
    name: "a call waiting to be taken by its declaration, inside an all",
    source: `g(n: any)<fails>: int := fail; f(x: tuple)<decides> := { q := all{ (one{ () + 1 }; g[x]) | 1 }; ${holding} }`,
    runs: [["()", "stuck", []]],
  },
  {
    name: "a call waiting on its parameter's matches for good, whose body fails",
    source: `nat(n: any) := { n >= 0; n }; g(n: nat)<decides>: int := if (int[n]) then { 1 } else { fail }; f(x: tuple)<decides> := { q := all{ (g[x]; 1) | 1 }; ${holding} }`,
    runs: [["()", "stuck", []]],
  },
  {
    name: "a call waiting to be taken by its declaration, before a failure held by effect order",
    source:
      "g(n: any)<fails>: int := { h: any; h[0]; (fail | fail) }; f(x: int)<decides> := { one{ () + 1 }; g[x]; if (1) then { fail } else { var z := 0; z } }",
    runs: [["0", "stuck", []]],
  },
  {
    name: "an ascription inside a callee, waiting to be skolemised",
    source: `${d}k(n: any)<fails> := { () + 1; :int = fail }; f(x: tuple)<decides> := { x[0] = 0; q := all{ (for (c: x) { if (c = 0) then { k[c] } else { d(c) } }) | 1 }; ${holding} }`,
    runs: [["(0,)", "stuck", []]],
  },
  {
    name: "an ascription of the function's own, waiting to be skolemised",
    source: `t(n: any) := n; f(x: int)<decides> := { q := all{ (one{ () + 1 }; a: t := 1; a > 2) | 1 }; ${holding} }`,
    runs: [["0", "stuck", []]],
  },
  {
    name: "a range discharged on a for that waits (one W loop)",
    source:
      "g(n: int)<succeeds>: ((r: tuple)<decides> => { for (c: r) { if (int[c]) then { () + 1 } else { y: any; y > 0 } }; r }) := (); f(n: int)<fails> := g[n]",
    runs: [["0", "complete", ["()"]]],
  },
  {
    name: "a range discharged on a for whose stuck rounds differ, one inside a for that waits",
    source: `t(r: tuple)<decides> := { r[0] = 0; for (a: r) { a = 0 }; y: any; for (c: r) { if (c = 0) then { for (n: r) { if (n = 0) then { 1 } else { (y > 0) | check<succeeds>{fail} } } } else { one{ check<fails>{1} } } }; r }; ${ranged}`,
    runs: [["0", "complete", ["(0,)"]]],
  },
  {
    name: "that range's guard on its own",
    source:
      "f(r: tuple)<decides> := { r[0] = 0; for (a: r) { a = 0 }; y: any; for (c: r) { if (c = 0) then { for (n: r) { if (n = 0) then { 1 } else { (y > 0) | check<succeeds>{fail} } } } else { one{ check<fails>{1} } } }; r }",
    runs: [["(0,)", "complete", ["(0,)"]]],
  },
  {
    name: "a range discharged on a stuck branch beside a for that waits",
    source: `t(r: tuple)<decides> := { r[0] = 0; all{ () + 1; for (c: r; if (c = 1) then { () + 1 } else { 1 }) { fail } }; r }; ${ranged}`,
    runs: [["0", "complete", ["(0,)"]]],
  },
  {
    name: "a choice that fires beside a for that waits, and binds what it waits on",
    source: `${early}f(x: tuple)<succeeds> := b[x]`,
    runs: [["()", "stuck", []]],
  },
  {
    name: "that choice, where f is declared <fails>",
    source: `${early}f(x: tuple)<fails> := b[x]`,
    runs: [["()", "stuck", []]],
  },
  {
    name: "a range discharged on that choice",
    source: `${early}t(x: tuple)<decides> := { all{ q := all{ b[x] }; ${holding} }; x }; g(n: int)<succeeds>: t := (); f(n: int)<fails> := g[n]`,
    runs: [["0", "complete", ["()"]]],
  },
  {
    name: "a match that fails after the call's body could have bound what it waits on",
    source:
      "t(n: any) := { y: any; for (i: y) { one{ () + 1 } }; (fail | fail); y }; g(v: t)<fails>: int := { v = (1,); 1 }; f(x: int)<decides> := { z: any; one{ z > 0 }; g[x]; z = 1; 1 }",
    runs: [["0", "stuck", []]],
  },
  {
    name: "a body failure beside an ascription that would bind what it waits on",
    source:
      "k(n: any)<fails> := { y: any; for (i: y) { one{ () + 1 } }; (fail | fail); :int = { y = (1,); 1 } }; f(x: int)<decides> := { z: any; one{ z > 0 }; k[x]; z = 1; 1 }",
    runs: [["0", "stuck", []]],
  },
  {
    name: "a round stuck beside an alternative that failed with an approximation unresolved",
    source: `g(n: any)<fails>: int := fail; f(x: tuple)<decides> := { x[0]; r := for (c: x) { { q := all{ (one{ () + 1 }; g[c]) | 1 }; ${holding} } | () + 1 }; (fail | fail) }`,
    runs: [["(0,)", "stuck", []]],
  },
  {
    name: "a call taken by declaration whose body would wait its turn with references",
    source:
      "g(n: any)<fails>: int := if (1) then { fail } else { var z := 0; z }; f(x: int)<fails> := { h: any; h[0]; g[x] }",
    runs: [["0", "stuck", []]],
  },
  {
    name: "a step with references that a declared call's body would hold back",
    source:
      "g(n: any)<fails>: int := { h: any; h[0]; (fail | fail) }; f(x: int)<fails> := { y: any; one{ y > 0 }; g[x]; if (1) then { y = 1 } else { var z := 0; z }; 1 }",
    runs: [["0", "stuck", []]],
  },
  {
    name: "a call taken by declaration whose body may fork, deciding beside a for that waits",
    source:
      "g(n: any)<succeeds>: any := 1 | fail; f(x: tuple)<succeeds> := { z: any; r := for (c: x) { z > 0; c }; for (v: (1,); r = ()) { one{ z > 0 } }; h := g[0]; if (int[h]) then { z = 1 } else { z = 1 }; 1 }",
    runs: [["()", "stuck", []]],
  },
  {
    name: "a fork in a round of a for nested in a round, beside a for that waits",
    source: `${nested}f(x: tuple)<decides> := b[x]`,
    runs: [['("a", "")', "stuck", []]],
  },
  {
    name: "a range discharged on that nested fork",
    source: `${nested}t(x: tuple)<decides> := { tuple[x[1]]; all{ q := all{ b[x] }; ${holding} }; x }; k(n: int)<succeeds>: t := (1, ()); f(n: int)<fails> := k[n]`,
    runs: [["0", "complete", ["(1, ())"]]],
  },
  {
    name: "a for stuck for good beside a cell whose round failed with an approximation unresolved",
    source: `g(n: any)<fails>: int := fail; b(c: any) := { q := all{ (one{ () + 1 }; g[c]) | 1 }; ${holding} }; f(x: tuple)<decides> := { x[0] = 0; r := for (c: x) { if (c = 0) then { () + 1 } else { b[c] | 1 } }; (fail | fail) }`,
    runs: [
      ["(0, 1)", "stuck", []],
      ["(0,)", "complete", []],
    ],
  },
  {
    name: "a for that moves past a choice which binds what it waits on, inside a for's condition",
    // A run over () gives r = () at once, and both alternatives finish:
    // this one costs a proof (docs/verify.md, "What it costs").
    source:
      "f(x: tuple)<succeeds> := { q := for (exists z { r := for (c: x) { z > 0; c }; ({ z = 1; 1 } | { z = 2; 2 }) }) { 1 }; q }",
    runs: [
      ["()", "complete", ["(1, 1)"]],
      ["(0,)", "complete", ["(1, 1)"]],
    ],
  },
];

/**
 * The other programs of src/verify.approximations.test.ts, whose verdicts
 * and findings that file holds; copied here for the differential corpus.
 */
export const otherRepros: readonly string[] = [
  `f(x: tuple)<succeeds> := { x[1] = 0; q := all{ (for (c: x; 1 | (c = 1; () + 1)) { c = 1; (1 | 2) }) | 1 }; ${holding} }`,
  `${d}f(x: tuple)<decides> := { x[0] = 'a'; q := for (n: x) { d(n) }; ${holding} }`,
  "g(n: any)<succeeds>: int := 1; f(x: tuple)<decides> := { for (v: x) { v = 'a' }; x[0]; r := for (c: x) { if (c = 'a') then { one{ (0 + 'a') } } else { one{ () + 1 }; g[c] } }; r }",
  "f(x: tuple)<decides> := { x[1] = 0; for (c: x) { if (c = 0) then { if (1) then { fail } else { var z := 0; z } } else { h: any; h[0] } } }",
  "d(n: int)<decides>: int := n; f(x: tuple)<decides> := { for (a: x) { int[a] }; x[0]; if (d[1]) then { 1 } else { q := for (c: x) { if (c = 0) then { (0 + 'a') } else { () + 2 } }; q }; () + 1 }",
  "h(n: any) := n + 1; d(n: int)<decides>: int := n; f(x: tuple)<decides> := { x[0] = 0; q: any; if (d[1]) then { 1 } else { q = x }; r := for (c: q) { if (c = 0) then { h[()] } else { (0 + 'a') } }; one{ h[()] } }",
  "d(n: int)<decides>: int := n; f(x: tuple)<decides> := { x[0]; if (d[1]) then { 1 } else { r := for (c: x) { (0 + 'a') }; r }; () + 1 }",
  "f(x: tuple)<decides> := { for (a: x) { a = 0 }; x[0]; r := for (c: x) { if (c = 0) then { () + 1 } else { (1 + 'a') } }; s := for (c: x) { if (c = 0) then { one{ () + 2 } } else { one{ (3 + 'a') } } }; 1 }",
  "f(x: tuple)<succeeds> := { z: any; r := for (c: x) { z > 0; c }; z = 1; if (1) then { r } else { var h := 0; h } }",
  "f(x: tuple)<decides> := { for (a: x) { a = 0 }; z: any; r := for (c: x) { z > 0; c }; q := for (c: x) { if (c = 0) then { 1 } else { 1 | fail } }; z = 1; r }",
  "d(n: int)<decides>: int := n; g(n: any)<succeeds>: int := 1; f(x: tuple)<decides> := { for (a: x) { a = 0 }; x[0]; r := for (c: x) { if (c = 0) then { c } else { d[c]; one{ (0 + 'a') }; g[c] } }; r }",
  "g(n: any)<succeeds>: int := 1; f(x: tuple)<decides> := { for (a: x) { a = 0 }; x[0]; r := for (c: x) { if (c = 0) then { c } else { one{ (0 + 'a') }; g[c] } }; r }",
  "f(x: tuple)<succeeds> := { y: any; r := for (a: x) { one{ y > 0 }; a }; for (b: x) { one{ y > 0 }; b }; y = 1; r }",
];

const g = "g(n:any)<fails>:int := fail; ";

/** The repros of docs/verify.md, "Known open gaps", in order. */
export const knownGaps: readonly string[] = [
  "f(x:tuple)<decides> := { x[1]=0; for(c:x){if(c=0)then{fail}else{h:any; h[0]}} }",
  "d(n:int)<decides>:int := n; f(x:int)<decides> := { if(d[x])then{1}else{(0 + 'a')}; ()+1 }",
  "f(x:tuple)<decides> := { for(c:x; 1 | (()+1)){(0 + 'a')}; 1 }",
  `${g}f(x:int)<succeeds> := { z:any; all{one{z>0}; g[0]}; if(1)then{1}else{var a:=0; a}; z=1 }`,
  // A stuck witness that reaches the right site on another blocker.
  "d(n:int)<decides>:int := n; f(x:int)<decides> := { y := if(d[x])then{1}else{()}; (y + 'a') }",
];

// The second for's one{…} holds (fail | fail) where a run's first for has
// ended; an unused alloc puts the program's effect order in play.
const endedFor =
  "m(n:any) := alloc(n); f(x:tuple)<fails> := { for(c:x; if(c=0)then{()+1}else{1}){()+2}; ";

/**
 * The repros of the reviews of rule D (docs/verify.md, "Verify's own
 * approximations are never evidence"), by name; src/verify.doubt.test.ts
 * holds each to its verdict and the Machine's runs.
 */
export const doubtRepros = {
  // Gap 1 of an earlier list: a fork in the Skolemise chain of `h:t` while
  // the all{…g[0]} beside it is unresolved; f[0] is stuck.
  skolemiseFork: `${g}t(n:any) := 1 | fail; f(x:int)<succeeds> := { z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }`,
  // The same behind guards a grid argument does not meet, and behind a
  // guard that makes the verdict violated.
  skolemiseForkGuarded: `${g}t(n:any) := 1 | fail; f(x:tuple)<decides> := { x[3]=0; x[0]=7; z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }`,
  skolemiseForkViolated: `${g}t(n:any) := 1 | fail; f(x:int)<succeeds> := { x >= 0; z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }`,
  // Gap 10: a fork inside one{…} while the for around it is unresolved.
  childFork:
    "f(x:tuple)<succeeds> := { y:any; r := for(c:x){ y>0; c }; s := r+(1,); q := one{ { for(s=(1,)){ one{()+1} }; (fail|fail) } | 7 }; y=1; q }",
  // Review 2's variants: a binding in a child search where a run aliases w
  // to the rigid outer first; an if, a one that commits, a for that
  // delivers its fallback round.
  childIf:
    "f(x:tuple)<succeeds> := { outer:any; y:any; v:any; r := for(c:x){ y>0; c }; q := if({ w:any; for(r=()){w=outer}; w=1; w=v }) then{8}else{7}; y=1; v=2; q }",
  childIfAtOnce:
    "f(x:tuple)<succeeds> := { outer:any; y:any; r := for(c:x){ y>0; c }; q := if({ w:any; for(r=()){w=outer}; w=1; w=2 }) then{8}else{7}; y=1; q }",
  childOne:
    "f(x:tuple)<succeeds> := { outer:any; y:any; r := for(c:x){ y>0; c }; q := one{ { w:any; for(r=()){w=outer}; w=1; w=2; 8 } | 7 }; y=1; q }",
  childFor:
    "f(x:tuple)<succeeds> := { outer:any; y:any; r := for(c:x){ y>0; c }; q := for({ w:any; for(r=()){w=outer}; w=1; w=2 } | 1){8}; y=1; q }",
  // Review 1: a failure by a binding a run makes after aliasing w to the rigid outer.
  rigidAlias:
    "f(x:tuple)<fails> := { outer:any; one{ y:any; w:any; r := for(c:x){ y>0; c }; for(r=()){ w=outer }; w=1; w=2 } }",
  rigidAliasFirstSuccess:
    "f(x:tuple)<succeeds> := { outer:any; one{ { y:any; w:any; r := for(c:x){ y>0; c }; for(r=()){ w=outer }; w=1; w=2 } | 7 } }",
  // Review 1: a for whose continuation, not its body, holds the if by effect order.
  forNextHolder:
    "m(n:any) := alloc(n); f(x:tuple)<fails> := { y:any; for(c:x; (1 | {y>0; 2})){1}; if(1)then{fail}else{var w:=0; w} }",
  // Review 3: a for's condition delivers a success marked by rule D; its body fails at once.
  delivery:
    "f(x:tuple)<fails> := { for(exists y { r := for(c:x){y>0; c}; all{ for(r=()){one{()+1}}; (fail|fail) }; y=1 }) { fail }; 1 }",
  // Review 3: a capture the program binds after the verification reached it
  // (the review's program called f[0] last, which is stuck).
  capture:
    "f(x:int)<succeeds> := { outer:any; if({w:any; for(t=1){w=outer}; w=1; w=2}) then{8}else{7} }; t:=1",
  // Review 3: h[0] holds the start of g's effectful if; g is proved.
  opaqueEffect:
    "g(n:any)<fails>:int := if(1)then{fail}else{var z:=0; z}; f(x:int)<fails> := {h:any; h[0]; g[x]}",
  // Review 3: an ended for whose filter or body is stuck, by the item; a
  // later for's one{…}, or an effectful if.
  endedForThenFor: `${endedFor}for(c:x){one{()+3}}; (fail|fail) }`,
  endedForThenIf: `${endedFor}if(1)then{fail}else{var w:=0; w} }`,
  // Review 2: the same cells, items in either order (a run holds the fork on (1, 0) only).
  itemOrder:
    "f(x:tuple)<fails> := { y:any; for(c:x; if(c=0)then{y>0}else{1}){ one{()+1} }; (fail|fail) }",
  // Implementation review 1, §1: a child left stuck with a mark, after its
  // for resolved, and a parent that fails past it without ending the
  // search; as a search start, and as a round's fork.
  markedChildFails:
    "f(x:tuple)<succeeds> := { outer:any; if({ p:any; q:=one{ { y:any; w:any; r:=for(c:x){y>0;c}; for(c:x){1|fail}; for(r=()){w=1}; w=outer; w=2; y=1 } | 7 }; for(q=7){p=outer}; p=1; p=2 })then{8}else{9} }",
  markedChildSearchStart:
    "f(x:tuple)<succeeds> := { outer:any; if({ p:any; q:=one{ { y:any; w:any; r:=for(c:x){y>0;c}; for(r=()){w=1}; w=outer; w=2; y=1 } | 7 }; for(q=7){if(1)then{p=outer}else{var a:=0;a}}; p=1; p=2 })then{8}else{9} }",
  markedChildRoundFork:
    "f(x:tuple,a:tuple)<succeeds> := { outer:any; if({ p:any; q:=one{ all{ { y:any; w:any; r:=for(c:x){y>0;c}; for(r=()){w=1}; w=outer; w=2; y=1 } | 7 } }; for(c:a){1|fail}; for(q=(7,)){p=outer}; p=1; p=2 })then{8}else{9} }",
  // §3: an index the program binds later, read by a lookup that never waits.
  openIndex: "f(x:int)<fails> := { outer:any; one{one{()+1}; w:=(outer,)[t]; w=1; w=2} }; t:=0",
  // §4: closures equal once the program aliases what they capture.
  openClosures:
    "t:any; v:any; make(a:any):=all{()=>a}; p:=make[t]; q:=make[v]; f(x:int)<fails> := { outer:any; one{w:any; for(p=q){w=outer}; w=1; w=2} }; t=v; v=1",
  // §5: an unbound cell reachable from a capture, never read.
  unreadCell: "unused:any; carrier(n:any):=1; f(x:int)<fails> := {h:any; h[carrier]; fail}",
  // §6: a filter done on every item, before an effectful if.
  doneFilter: "f(x:tuple)<fails> := { for(c:x; 1){()+2}; if(1)then{fail}else{var w:=0; w} }",
  // §7: closures equal in stages, beside a for that waits.
  stagedEquality:
    "t:any; v:any; make(a:any):=all{()=>a}; p:=make[t]; q:=make[v]; f(x:tuple)<succeeds> := {all{p=q; ()+1}; for(c:x){z>0;c}}; t=v; v=1; z:=1",
  // §7: a delivery that needs the mark of the alternative that failed before it.
  skippedAlternative:
    "f(x:tuple)<fails> := { outer:any; for({y:any; w:any; r:=for(c:x){y>0;c}; for(r=()){w=outer}; w=1; w=2} | 1){fail}; 1 }",
  // Review 2: a stuck finding whose witness () rule D gives up.
  lostWitness:
    "f(x:tuple)<succeeds> := { y:any; outer:any; r := for(c:x){y>0;c}; q := all{ w:any; for(r=0){one{()+1}}; ({w=outer}|fail); w=1; w=r }; y=1; q }",
} as const;

/**
 * Programs the oracle's own reviews found it mishandling, and ones the fuzz
 * found that a short run of seeds no longer generates: each must be read
 * right by src/testing/differential.oracle.ts.
 */
export const oracleRepros: readonly string[] = [
  // Two findings that swap which blocker is at which site.
  "d(n:int)<decides>:int := n; f(x:int)<decides> := { p := if(d[x])then{(1,())}else{((),1)}; (p[0] + 'a'); (p[1] + 'a') }",
  // A blocker beside a search that also waits.
  "f(x:int)<decides> := { one{(0 + 'a')}; ()+1 }",
  `m(n:any) := alloc(n); f(x:int)<decides> := 1 | 2`,
  // A parameter type with two alternatives, of which the second breaks the count.
  "t(n:any)<iterates> := 0 | 1; f(x:t)<succeeds> := if(x=0)then{fail}else{1|2}",
  // A stuck finding beside another stuck path no finding names; a false "always".
  `${g}t(n:any) := 1 | fail; f(x:int)<decides> := if(x=0)then{(0 + 'a')}else{ z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }`,
  `${g}t(n:any) := 1 | fail; f(x:int)<fails> := if(x=0)then{ z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }else{1}`,
  // Long tuples with the program's literals in every position.
  `${g}t(n:any) := 1 | fail; f(x:tuple)<decides> := { x[3]=0; x[0]=1; z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }`,
  `${g}t(n:any) := 1 | fail; f(x:tuple)<decides> := { x[3]=7; x[0]=8; x[1]=9; z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }`,
  // An example only past verify's search budget: a note, not a failure.
  "burn(n:int)<succeeds>:int := if(n>0)then{burn[n - 1]}else{1}; f(x:int)<decides> := {x=1000; burn[45]; (0 + 'a')}",
  // A string that says alloc is no reference; a helper named as the context's.
  `label(n:any) := "alloc"; f(x:tuple)<decides> := { x[1]=0; for(c:x){if(c=0)then{fail}else{h:any; h[0]}} }`,
  "mref(n:any) := n; f(x:int)<succeeds> := x",
  // Seed 561 of an earlier generator: gap 1 on (0, 0, 0, 0).
  "g(n: any)<fails>: int := fail; t(n: any) := 1 | fail; f(x: tuple)<decides> := { z: any; q0 := all{ { one{ z > 0 }; g[x] } }; for (v: (1,); q0 = ()) { one{ z > 0 } }; kz1: t := 1; z = kz1 }",
  // The effect gate: verify holds the second for behind the first, a run does not.
  "m(n: any) := alloc(n); f(x: tuple)<fails> := { for (c: x) { () + 1 }; for (c: x) { one{ () + 1 } }; (fail | fail) }",
  // A match that waits on what the body binds: no count per alternative to read.
  "t(n:int) := exists y { y >= 0; y }; f(x:t)<decides> := { x=1; 1|2 }",
  // Two closures of f, from a choice before its definition: each call read on its own.
  "d(x:int)<succeeds>:int := x; c := 0 | 1; f(x:int)<decides> := { d[x]; if(c=0)then{1}else{1|2} }",
  "c:=0|1; f(x:int)<succeeds> := if(c=0)then{1}else{fail}",
  // Two findings with one witness, of which the run shows one: a check's count, a round's blocker.
  "d(n:int)<decides>:int := n; f(x:int)<decides> := check<succeeds>{if(d[x])then{1|2}else{fail}}",
  "d(n:int)<decides>:int := n; f(x:tuple)<decides> := {x[0]; p:=if(d[1])then{1}else{()}; r:=for(c:x){(p + 'a')}; r}",
  // A call stuck after it published a result, against <fails>.
  "t(n:any)<iterates> := 0|1; f(x:t)<fails> := if(x=0)then{1}else{(0 + 'a')}",
  // A stuck finding that covers only part of a run's blockers.
  "f(x:int)<decides> := {(0 + 'a'); if(x=0)then{1}else{()+1}}",
  // Literals of the program in every position, written in a call or in a helper.
  `${g}t(n:any) := 1 | fail; id(n:int) := n; f(x:tuple)<decides> := { x[3]=0; x[0]=id[7]; z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }`,
  `${g}t(n:any) := 1 | fail; mark(n:int) := 7; f(x:tuple)<decides> := { x[3]=0; x[0]=mark[0]; z:any; q := all{one{z>0}; g[0]}; for(q=()){one{z>0}}; h:t := 1; z=h }`,
  // Replay's witness drawn outside its world's every-item facts (Skolem.allowed).
  "f(x: tuple)<decides> := { r0 := for (c: x; { c = 0; () + 1 }) { 1 }; (1 | 2) }",
  // The effect gate, with a var in f rather than alloc in the program.
  "f(x: tuple)<succeeds> := { r0 := for (c: x) { () + 1 }; r1 := for (c: x) { c > 0 }; if (1) then { 1 } else { var w := 0; w } }",
  // Gap 6's shape: a fork in a cell no item lies in, inside a for nested in a round.
  "f(x: tuple)<decides> := { for (a: x) { a = 0 }; z: any; r := for (c: x) { z > 0; c }; q := for (c: x) { for (n: x) { if (n = 0) then { 1 } else { 1 | fail } } }; z = 1; r }",
];
