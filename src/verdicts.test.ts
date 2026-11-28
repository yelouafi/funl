import { describe, expect, it } from "vite-plus/test";
import { infer } from "./infer.ts";
import { Machine } from "./machine.ts";
import { parse } from "./parser.ts";
import { VERDICT_LIMITS, conditionText, verdicts, whenText } from "./verdicts.ts";
import { inconclusiveText, verify } from "./verify.ts";
import type { Verdicts } from "./verdicts.ts";

function found(source: string, options: Parameters<typeof verdicts>[1] = {}): Verdicts {
  return verdicts(parse(source), { source, ...options });
}

/** Each row as `name: verdict`. */
const rows = (result: Verdicts): string[] =>
  result.functions.map((verdict) => `${verdict.name}: ${verdict.verdict}`);

const messages = (result: Verdicts): string[] =>
  result.diagnostics.map((diagnostic) => diagnostic.message);

describe("verdicts: running decides, or the verdict is inconclusive", () => {
  it("proves a split the analysis would join, and the analysis has no say", () => {
    // Each alternative may fail, so the analysis joins them to "may fail";
    // a split on x > 5 shows one always succeeds. The analysis feeds no verdict.
    const source = "h(x: int)<succeeds> := one { (x > 5; 1) | (x <= 5; 2) }; h[1]";
    expect(infer(parse(source)).diagnostics.map((diagnostic) => diagnostic.message)).toEqual([
      "declared <succeeds>, but this function may fail",
    ]);
    const result = found(source);
    expect(rows(result)).toEqual(["h: proved"]);
    expect(result.diagnostics).toEqual([]);
    expect(result.complete).toBe(true);
  });

  it("gives a violation as the consumers' diagnostic, with its path condition and a witness", () => {
    const source = "safe(n: int)<succeeds> := { n > 0; n }; safe[3]";
    const result = found(source);
    expect(rows(result)).toEqual(["safe: violated"]);
    const [diagnostic] = result.diagnostics;
    expect(diagnostic).toMatchObject({
      message: "declared <succeeds>, but this function may fail",
      kind: "violation",
      // Not "n is an integer": the parameter says so of every argument.
      when: ["n <= 0"],
      witness: "safe[0]",
      searched: false,
      unconfirmed: false,
      subject: "safe",
    });
    // The same shape as before: the function's range, and the code to blame.
    const text = (range: { start: number; end: number } | null) =>
      range === null ? null : source.slice(range.start, range.end);
    expect(text(diagnostic?.range ?? null)).toBe("(n: int)<succeeds> := { n > 0; n }");
    expect(diagnostic?.culprits.map(text)).toEqual(["n > 0"]);
    expect(result.functions[0]?.findings).toEqual(result.diagnostics);
  });

  it("reports a world that cannot finish as stuck, which the analysis calls a failure", () => {
    const source = "f(x: any)<succeeds> := x + 1; f[2]";
    expect(infer(parse(source)).diagnostics.map((diagnostic) => diagnostic.message)).toEqual([
      "declared <succeeds>, but this function may fail",
    ]);
    const result = found(source);
    expect(rows(result)).toEqual(["f: stuck"]);
    expect(result.diagnostics.map((diagnostic) => [diagnostic.kind, diagnostic.witness])).toEqual([
      ["stuck", "f[()]"],
    ]);
    expect(messages(result)).toEqual([
      "declared <succeeds>, but this function may get stuck: + only accepts integers.",
    ]);
  });

  it("is inconclusive where running cannot decide, and checks no heap effect", () => {
    // References are not modelled by the machine mode. Heap effects are
    // parsed and accepted, not checked: add's read of total is not reported.
    const source = `var total := 0;
count(n: int)<succeeds><computes> := { var t := 0; set t = t + n; t };
add(n: int)<succeeds><writes> := { set total = total + n; total };
bad(n: int)<succeeds> := { set total = total + n; n > 0; n };
count(2)`;
    const result = found(source);
    expect(rows(result)).toEqual(["count: inconclusive", "add: inconclusive", "bad: inconclusive"]);
    for (const verdict of result.functions) {
      expect(verdict.inconclusive).toEqual(["Verify does not model references yet."]);
      expect(verdict.budget).toBe(false);
      expect(verdict.findings).toEqual([]);
    }
    expect(result.diagnostics).toEqual([]);
    expect(result.complete).toBe(true);
    // A heap effect the body breaks changes nothing: unknown for the
    // reference alone, and proved where the body makes none.
    const pure = found("f(n: int)<succeeds><computes> := { r := alloc(n); read(r) }; 0");
    expect(rows(pure)).toEqual(["f: inconclusive"]);
    const counted = found("f(n: int)<succeeds><reads> := n + 1; 0");
    expect(rows(counted)).toEqual(["f: proved"]);
    expect(counted.diagnostics).toEqual([]);
  });

  it("says when a budget, not the mode, made the verdict inconclusive", () => {
    const source = "h(x: int)<succeeds> := one { (x > 5; 1) | (x <= 5; 2) }; h[1]";
    const limited = found(source, { limits: { steps: 4_000, worlds: 2, assumptions: 24 } });
    expect(rows(limited)).toEqual(["h: inconclusive"]);
    expect(limited.functions[0]?.budget).toBe(true);
    expect(limited.functions[0]?.inconclusive).toEqual([
      "Budget: more than 2 worlds in one verification.",
    ]);
    expect(limited.diagnostics).toEqual([]);
    expect(limited.complete).toBe(false);
    // The whole run's budget: the program never finishes, so nothing is made.
    const cut = found("f(x: int)<succeeds> := x; f[1]", { steps: 3 });
    expect(cut.functions.every((verdict) => verdict.verdict === "inconclusive")).toBe(true);
    expect(cut.functions.every((verdict) => verdict.budget)).toBe(true);
  });

  it("verifies a function with no effect as <succeeds>, as Verse does, and says so", () => {
    const source = "positive(n: int) := { n > 0; n }; positive[5] | positive(-1)";
    const result = found(source);
    expect(rows(result)).toEqual(["positive: violated"]);
    expect(result.diagnostics).toMatchObject([
      {
        message: "a function with no effect is <succeeds>, but this one may fail",
        witness: "positive[0]",
      },
    ]);
    expect(result.complete).toBe(true);
    // The reference rewriter's verdicts on the same two functions.
    expect(rows(found("three(n: int) := { n = 3; n }; 0"))).toEqual(["three: violated"]);
    expect(rows(found("id(n: int) := n; 0"))).toEqual(["id: proved"]);
    // So does a function with heap effects and no count.
    expect(rows(found("f(n: int)<computes> := { n > 0; n }; 0"))).toEqual(["f: violated"]);
  });

  it("checks no count against <iterates>, but a stuck run or a broken check inside it", () => {
    const proved = found(
      "range(lo: int, hi: int)<iterates> := { exists i { i = (0 | 1 | 2); lo + i <= hi; lo + i } }; 0",
    );
    expect(rows(proved)).toEqual(["range: proved"]);
    const stuck = found("f(x: any)<iterates> := (x + 1 | x); 0");
    expect(rows(stuck)).toEqual(["f: stuck"]);
    expect(messages(stuck)).toEqual([
      "declared <iterates>, but this function may get stuck: + only accepts integers.",
    ]);
    expect(new Machine(parse("f(x: any)<iterates> := (x + 1 | x); f[()]")).run().status).toBe(
      "stuck",
    );
    const broken = found("f(x: int)<iterates> := { y := (x | 0); check<succeeds>{ y > 0 } }; 0");
    expect(rows(broken)).toEqual(["f: stuck"]);
    expect(messages(broken)).toEqual([
      "declared <iterates>, but this function may get stuck: check<succeeds> { y > 0 } gave no result, but its results must be exactly one: the check is stuck.",
    ]);
    expect(broken.diagnostics[0]?.witness).toBe("f[1]");
    expect(
      new Machine(
        parse("f(x: int)<iterates> := { y := (x | 0); check<succeeds>{ y > 0 } }; f[1]"),
      ).run().status,
    ).toBe("stuck");
  });

  it("takes mutual recursion by the declared ranges", () => {
    const source = `nat(n: int)<decides> := { n >= 0; n };
even(n: nat)<succeeds>: int := if (n = 0) then { 1 } else { odd(n - 1) };
odd(n: nat)<succeeds>: int := if (n = 0) then { 0 } else { even(n - 1) };
even(2)`;
    const result = found(source);
    // even is made before odd is bound, so its captures are not known when
    // it is verified (clean worlds, "open-capture"); odd rests on even.
    expect(rows(result)).toEqual(["nat: proved", "even: inconclusive", "odd: inconclusive"]);
    expect(result.functions.map((verdict) => verdict.inconclusive)).toEqual([
      [],
      [inconclusiveText({ kind: "open-capture" }), inconclusiveText({ kind: "unverified-callee" })],
      [inconclusiveText({ kind: "unverified-callee" })],
    ]);
    expect(result.diagnostics).toEqual([]);
    // Without the ranges nothing stands for the recursive calls.
    const bare = found(source.replaceAll("<succeeds>: int", "<succeeds>"));
    expect(rows(bare)).toEqual(["nat: proved", "even: inconclusive", "odd: inconclusive"]);
  });

  it("proves nothing through a callee that breaks its declaration", () => {
    const source = `g(n: int)<succeeds>: ((r: any)<decides> => { n > 0; r }) := n;
f(x: int)<succeeds> := g[x];
f[1]`;
    const result = found(source);
    // The range is a function term too: verified, and proved. f is proved
    // only through callees that are proved (docs/verify.md).
    expect(rows(result)).toEqual(["g: stuck", "function at line 1: proved", "f: inconclusive"]);
    const [g, , f] = result.functions;
    expect(g?.relative).toBeNull();
    expect(f?.relative).toBeNull();
    expect(f?.inconclusive).toEqual([inconclusiveText({ kind: "unverified-callee" })]);
    expect(f?.reliedOn).toEqual([{ name: "g", verdict: "stuck", self: false }]);
    // Only g is reported: f's worlds rest on g's broken declaration.
    expect(result.diagnostics.map((diagnostic) => diagnostic.subject)).toEqual(["g"]);
  });

  it("proves nothing through a broken callee of a callee", () => {
    // t is stuck on a tuple; u takes t's declaration, and f takes u's:
    // f[()] is stuck in t.
    const source = `
t(n: any)<decides>: any := { n >= 0; n };
u(n: any)<decides>: any := t[n];
f(x: u)<succeeds> := 1;
0`;
    expect(new Machine(parse(source.replace(/0$/, "f[()]"))).run().status).toBe("stuck");
    const result = found(source);
    expect(rows(result)).toEqual(["t: stuck", "u: inconclusive", "f: inconclusive"]);
    expect(result.functions.map((verdict) => verdict.relative)).toEqual([null, null, null]);
    // What f took by declaration itself is still u alone.
    expect(result.functions[2]?.reliedOn).toEqual([
      { name: "u", verdict: "inconclusive", self: false },
    ]);
    // Mutual recursion ends, and names neither function relative to itself.
    const mutual = found(`even(n: int)<succeeds>: int := if (n < 1) then { 1 } else { odd[n - 1] };
odd(n: int)<succeeds>: int := if (n < 1) then { 0 } else { even[n - 1] };
0`);
    expect(mutual.functions.map((verdict) => verdict.relative)).toEqual([null, null]);
  });

  it("lists what a verdict relies on, a function's own recursion included", () => {
    const source = "f(n: int)<succeeds>: int := if (n < 1) then { 0 } else { n + f[n - 1] }; f[2]";
    const [f] = found(source).functions;
    expect(f?.verdict).toBe("proved");
    expect(f?.reliedOn).toEqual([{ name: "f", verdict: "proved", self: true }]);
    expect(f?.relative).toBeNull();
  });

  it("names a function type by its text, and a proof relative to it as such", () => {
    const source = `apply(f: type{(:int)<succeeds> => :int}, x: int)<succeeds> := f[f[x]];
nat(n: int)<decides> := { n >= 0; n };
gg(x: nat) := 1;
apply[gg, 2]`;
    const result = found(source);
    expect(rows(result)).toEqual([
      "apply: proved",
      "(:int)<succeeds> => :int: violated",
      "nat: proved",
      "gg: proved",
    ]);
    expect(result.functions[0]?.relative).toBe(
      "relative to the type (:int)<succeeds> => :int, a function of which may fail",
    );
    // A function type cannot be run on an argument, so its finding shows no
    // example (an example is always a run); the relative clause leaves that out.
    expect(messages(result)).toEqual([
      "declared <succeeds>, but a function of this type may fail (no example found)",
    ]);
    expect(result.diagnostics[0]).toMatchObject({ witness: null, unconfirmed: true });
  });

  it("is plain data, in source order", () => {
    const source = `safe(n: int)<succeeds> := { n > 0; n };
f(x: any)<succeeds> := x + 1;
positive(n: int)<decides> := { n > 0; n };
positive(-1)`;
    const result = found(source);
    expect(structuredClone(result)).toEqual(result);
    expect(() => JSON.stringify(result)).not.toThrow();
    expect(result.functions.map((verdict) => verdict.id)).toEqual([0, 1, 2]);
    const starts = result.diagnostics.map((diagnostic) => diagnostic.range?.start ?? 0);
    expect(starts).toEqual([...starts].sort((left, right) => left - right));
    expect(result.diagnostics.map((diagnostic) => diagnostic.kind)).toEqual(["violation", "stuck"]);
  });

  it("words a path condition for the page", () => {
    expect(whenText([])).toBe("");
    expect(whenText(["x is an integer", "x <= 0"])).toBe("when x is an integer and x ≤ 0");
    expect(conditionText("1 >= n")).toBe("1 ≥ n");
    // A parameter the source does not name is "the argument"; its parts keep their place.
    expect(whenText(["argument is a tuple of 2", "0 < argument"])).toBe(
      "when the argument is a tuple of 2 and 0 < the argument",
    );
    expect(conditionText("argument.0 < g[argument]")).toBe("argument.0 < g[argument]");
  });

  it("shows a path condition without what its other assumptions or the parameter imply", () => {
    const when = (source: string) => found(source).diagnostics.map((item) => whenText(item.when));
    // x <= 5 was assumed first; x <= 3 says it.
    expect(
      when(
        "f(x: int)<succeeds> := if (x <= 5) then { if (x <= 3) then { fail } else { 1 } } else { 1 }; 0",
      ),
    ).toEqual(["when x ≤ 3"]);
    // The pattern is a pair of integers for every call: only y's bound is news.
    expect(when("f(x: int, y: int)<succeeds> := { y > 0; 1 }; 0")).toEqual(["when y ≤ 0"]);
    // Without the annotation, that x is an integer is an assumption like any other.
    expect(when("f(x: any)<succeeds> := { x > 0; 1 }; 0")).toEqual([
      "when x is an integer and x ≤ 0",
      "when x is not an integer",
    ]);
    // Every call fails: the parameter alone describes the arguments.
    expect(when("f(x: int)<succeeds> := fail; 0")).toEqual([""]);
    // The report keeps the whole condition, in the order assumed.
    const [report] = verify(
      parse("f(x: int)<succeeds> := if (x <= 5) then { x > 3; 1 } else { 1 }; 0"),
    ).functions;
    expect(report?.findings[0]?.assumptions).toEqual(["x is an integer", "x <= 5", "x <= 3"]);
    expect(report?.findings[0]?.condition).toEqual(["x <= 3"]);
  });

  it("names a part of the argument the source leaves unnamed by its place, not by an internal name", () => {
    // The type's parameter is `:int`, which the parser calls '1.
    const source = `apply(f: type{(:int)<succeeds> => :int}, x: int)<succeeds> := f[f[x]];
nat(n: int) := { n >= 0; n };
gg(x: nat) := 1;
apply[gg, 2]`;
    const [finding] = found(source).diagnostics;
    expect(whenText(finding?.when ?? [])).toBe("when the argument < 0");
    const unnamed = found("f(:int, y: any)<succeeds> := { y > 0; 1 }; 0").diagnostics;
    expect(unnamed.map((item) => whenText(item.when))).toEqual([
      "when y is an integer and y ≤ 0",
      "when y is not an integer",
    ]);
    const [whole] = verify(parse("f(:int, y: any)<succeeds> := { y > 0; 1 }; 0")).functions;
    expect(whole?.worlds.flatMap((world) => world.assumptions).join(" ")).not.toContain("'");
    expect(whole?.worlds.at(-2)?.assumptions).toContain("argument.0 is not an integer");
  });

  it("says why a function the run creates no closure of is inconclusive, and keeps it apart from a failure", () => {
    // h is made only when g runs, inside g's verification, where nothing is
    // verified: running has no verdict of its own for it.
    const nested = found("g(u: int)<succeeds> := { h(v: int)<succeeds> := { v > 0; v }; h[u] }; 0");
    expect(rows(nested)).toEqual(["g: violated", "h: inconclusive"]);
    const h = nested.functions[1];
    expect(h?.inconclusive).toEqual([
      "defined inside another function, and the run created no closure of it; not verified on its own",
    ]);
    expect([h?.unmade, h?.budget, h?.findings]).toEqual([true, false, []]);
    // Its call is run in g's verification, so g's finding does not rest on h's declaration.
    expect(nested.functions[0]?.reliedOn).toEqual([]);
    expect(nested.diagnostics.map((item) => item.subject)).toEqual(["g"]);
    expect(nested.complete).toBe(true);
    // Where only an unknown call may have made it, it is not verified either.
    const reached = found(
      "g(u: any) := { h(v: int)<succeeds> := { v > 0; v }; h }; exists q { q[g]; 0 }",
    );
    expect(rows(reached)).toEqual(["g: proved", "h: inconclusive"]);
    expect(reached.functions[1]?.inconclusive).toEqual([
      "defined inside another function, and the run created no closure of it; not verified on its own",
    ]);
    // Once the program itself calls g, its run makes h, and the mode verifies it.
    const made = found("g(u: any) := { h(v: int)<succeeds> := { v > 0; v }; h }; g[1]");
    expect(rows(made)).toEqual(["g: proved", "h: violated"]);
    expect(made.functions[1]?.unmade).toBe(false);
    // Not inside a function, but on a path the run does not take.
    const untaken = found("if (1 = 2) then { k(v: int)<succeeds> := v; 1 } else { 2 }");
    expect(untaken.functions[0]?.inconclusive).toEqual([
      "the run never evaluated its definition, or only where it fails first; not verified on its own",
    ]);
    // A run cut by its budget says so instead: the function may only not have been reached.
    const cut = found("f(x: int)<succeeds> := x; f[1]", { steps: 3 });
    expect(cut.functions[0]).toMatchObject({ unmade: false, budget: true });
    // The budget left it unchecked.
    expect(cut.complete).toBe(false);
  });

  it("never says proved where running has no verdict: it is inconclusive (F2)", () => {
    // Running decides none of them, and each has a call that does not keep
    // the effect: the first is stuck on f[(y => (y | y)), 1], the others
    // wait for good.
    const sources = [
      `g(h: type{(:int)<succeeds> => :int}, n: int)<succeeds>: int := h[n];
f(h: any, x: int)<succeeds> := g(h, x);
0`,
      "f(x: any)<decides> := { var c := 0; x > 0; 1 }; 0",
      "f(h: any)<decides> := { one{ h[1] } }; 0",
    ];
    for (const source of sources) {
      const result = found(source);
      const f = result.functions.find((verdict) => verdict.name === "f");
      expect(f).toMatchObject({ verdict: "inconclusive", findings: [] });
      // The machine mode's reason is kept: it says why there is no proof.
      expect(f?.inconclusive.length).toBeGreaterThan(0);
      // Nothing was found, so nothing is listed, and no budget was involved.
      expect(result.diagnostics.filter((item) => item.subject === "f")).toEqual([]);
      expect(result.complete).toBe(true);
    }
    expect(
      new Machine(parse(`${sources[0]?.replace(/0$/, "")}f[((y: any) => (y | y)), 1]`)).run()
        .status,
    ).toBe("stuck");
    expect(new Machine(parse("f(h: any)<decides> := { one{ h[1] } }; f[5]")).run().status).toBe(
      "stuck",
    );
  });

  it("checks no heap effect: a function whose count is proved stays proved (F4)", () => {
    // h may write, which <computes> forbids; heap effects are not checked.
    const source =
      "f(h: type{(:int)<succeeds><writes> => :int}, x: int)<succeeds><computes> := h[x]; 0";
    const result = found(source);
    expect(rows(result)).toEqual(["f: proved"]);
    expect(result.diagnostics).toEqual([]);
  });

  it("lists nothing of a check inside a function running cannot decide (F4)", () => {
    // f reads a reference, so the mode has no verdict of it: f's check
    // positive(x) is not reported on its own.
    const source = `positive(n: int)<decides> := { n > 0; n };
f(x: int)<decides> := { var c := 0; positive(x) };
g(x: int)<decides> := positive(x);
0`;
    const result = found(source);
    expect(rows(result)).toEqual(["positive: proved", "f: inconclusive", "g: stuck"]);
    expect(result.diagnostics.map((item) => item.subject)).toEqual(["g"]);
  });

  it("proves nothing through a callee that may get stuck (F4)", () => {
    const source = `g(n: any)<succeeds>: int := n + 1;
f(x: int)<succeeds> := g[x];
0`;
    const result = found(source);
    expect(rows(result)).toEqual(["g: stuck", "f: inconclusive"]);
    expect(result.functions[1]?.relative).toBeNull();
    expect(result.functions[1]?.reliedOn).toEqual([{ name: "g", verdict: "stuck", self: false }]);
  });

  it("is complete unless a budget left a function inconclusive (F4)", () => {
    const source = "h(x: int)<succeeds> := one { (x > 5; 1) | (x <= 5; 2) }; h[1]";
    // Something the mode does not model is not a budget: nothing more would be checked.
    const unmodelled = found("f(x: any)<decides> := { var c := 0; x > 0; 1 }; 0");
    expect(unmodelled.functions[0]).toMatchObject({ verdict: "inconclusive", budget: false });
    expect(unmodelled.complete).toBe(true);
    // A budget: the function is unknown, and the verdicts are not complete.
    const limited = found(source, { limits: { steps: 4_000, worlds: 2, assumptions: 24 } });
    expect(limited.functions[0]).toMatchObject({ verdict: "inconclusive", budget: true });
    expect(limited.complete).toBe(false);
    const quiet =
      "f(x: int)<decides> := if (x > 5) then { 1 } else { if (x > 3) then { 2 } else { 3 } }; 0";
    expect(found(quiet)).toMatchObject({ complete: true, functions: [{ verdict: "proved" }] });
    const cut = found(quiet, { limits: { steps: 4_000, worlds: 2, assumptions: 24 } });
    expect(cut.functions[0]).toMatchObject({ verdict: "inconclusive", budget: true });
    expect(cut.complete).toBe(false);
  });

  it("proves nothing of a function whose captures are unknown as it is made (F3)", () => {
    // Every world sees c as the program ends up binding it, and has one
    // result. The call f[0] runs while c is unknown and binds it itself,
    // once per alternative: two answers.
    const source = `exists c {
  g(u: int)<succeeds> := (1, c);
  f(x: int)<succeeds> := { r := g[x]; ((r = (1, 2)) | (r = (1, 3))); 1 };
  f[0]
}`;
    expect(new Machine(parse(source)).run().answers.map((answer) => answer.text)).toEqual([
      "1",
      "1",
    ]);
    const result = found(source);
    // g and f (which captures g) are made while c is unknown: their
    // captures are not known as they are verified (clean worlds).
    for (const verdict of result.functions) {
      expect(verdict.verdict).toBe("inconclusive");
      expect(verdict.inconclusive).toEqual([inconclusiveText({ kind: "open-capture" })]);
    }
    expect(result.diagnostics).toEqual([]);
    // Bound before the call but after g is made, c is still unknown as g
    // is verified: inconclusive all the same.
    const bound = source.replace("  f[0]", "  c = 2;\n  f[0]");
    expect(new Machine(parse(bound)).run().answers.map((answer) => answer.text)).toEqual(["1"]);
    expect(rows(found(bound))).toEqual(["g: inconclusive", "f: inconclusive"]);
    const uncalled = source.replace("  f[0]", "  c = 2;\n  0");
    expect(rows(found(uncalled))).toEqual(["g: inconclusive", "f: inconclusive"]);
    // Bound before g is made, it is known: proved.
    const before = source.replace("exists c {", "exists c {\n  c = 2;");
    expect(rows(found(before))).toEqual(["g: proved", "f: proved"]);
    // A function captures itself before it is bound, and is verified once
    // it is; so is the second of two mutually recursive functions, not the
    // first, which captures the second before it is made.
    const recursive =
      "f(n: int)<succeeds>: int := if (n < 1) then { 0 } else { n + f[n - 1] }; f[2]";
    expect(rows(found(recursive))).toEqual(["f: proved"]);
    const mutual = `nat(n: int)<decides> := { n >= 0; n };
even(n: nat)<succeeds>: int := if (n = 0) then { 1 } else { odd(n - 1) };
odd(n: nat)<succeeds>: int := if (n = 0) then { 0 } else { even(n - 1) };
even(2)`;
    expect(rows(found(mutual))).toEqual(["nat: proved", "even: inconclusive", "odd: inconclusive"]);
    // Called early through a caller that reaches it: the caller captures the unknown too.
    const through = `exists c {
  g(u: int)<succeeds> := { c = u; 1 };
  k(u: int)<succeeds> := g[u];
  (k[2] | k[3])
}`;
    for (const verdict of found(through).functions) {
      expect(verdict.inconclusive).toEqual([inconclusiveText({ kind: "open-capture" })]);
    }
  });

  it("marks a finding no argument was found for, and words it as a may", () => {
    // x * x is never negative, which bounds do not say: the world is one no argument takes.
    const source =
      "f(x: int)<succeeds> := { y := x * x; if (y < 0) then { fail } else { 1 } }; f[2]";
    const result = found(source);
    expect(rows(result)).toEqual(["f: violated"]);
    expect(result.diagnostics).toMatchObject([
      {
        message: "declared <succeeds>, but this function may fail (no example found)",
        kind: "violation",
        witness: null,
        searched: false,
        unconfirmed: true,
      },
    ]);
    // Stuck there instead, the world waited: with no run to show it, nothing is said.
    const stuck = found(source.replace("{ fail }", "{ () + 1 }"));
    expect(rows(stuck)).toEqual(["f: inconclusive"]);
    expect(stuck.diagnostics).toEqual([]);
    expect(stuck.functions[0]?.inconclusive).toEqual([
      "It may get stuck, but only where its verification waited, and no run was found that shows it.",
    ]);
    // A world relative to a declaration gives no witness; running the function does.
    // (The program ends in a value: after a last expression with no
    // result, as the `f[1]` this test had, no call can be run. Round 9.)
    const relative = found(`g(n: int)<succeeds>: int := n;
f(x: int)<succeeds> := { g[x]; fail };
0`);
    expect(relative.diagnostics).toMatchObject([
      {
        message: "declared <succeeds>, but this function fails",
        witness: "f[0]",
        searched: true,
        unconfirmed: false,
      },
    ]);
  });
});

describe("verdicts: budgets and edge cases", () => {
  const digits = "1|2|3|4|5|6|7|8|9";
  /** A loop of some 900 steps, between a function's definition and the rest of the program. */
  const loop = `for (i := ${digits}) { for (j := ${digits}) { i + j } }`;

  it("reads nothing from a run its step budget cut: no proof, and not complete (A)", () => {
    // The first alternative of c makes a closure of f that keeps its effect;
    // the run is cut before the second makes the one that breaks it.
    const source = `c := (1 | 0);
w := ${loop};
f(x: int)<succeeds> := { c > 0; x };
all{f[1]}`;
    const run = new Machine(parse(source)).run(5_000);
    expect(run.status).toBe("complete");
    expect(run.answers.map((answer) => answer.text)).toEqual(["(1,)", "()"]);
    // 1,200 steps: past the first closure's verification, short of the second closure.
    const cut = found(source, { steps: 1_200 });
    expect(rows(cut)).toEqual(["f: inconclusive"]);
    expect(cut.functions[0]).toMatchObject({
      budget: true,
      unmade: false,
      inconclusive: [inconclusiveText({ kind: "run-cut" })],
    });
    expect(cut.complete).toBe(false);
    // With the steps to finish, the machine mode has the finding itself.
    const whole = found(source, { steps: 5_000 });
    expect(rows(whole)).toEqual(["f: violated"]);
    expect(whole.diagnostics[0]?.message).toContain("this function may fail");
    expect(whole.complete).toBe(true);
  });

  it("proves nothing of a function the run would call early after the cut (A)", () => {
    // g's worlds all have one result; f[0], past the loop, calls g's caller
    // while c is unknown (F3), which the cut run never gets to note.
    const source = `exists c {
  g(u: int)<succeeds> := (1, c);
  f(x: int)<succeeds> := { r := g[x]; ((r = (1, 2)) | (r = (1, 3))); 1 };
  w := ${loop};
  f[0]
}`;
    const cut = found(source, { steps: 500 });
    for (const verdict of cut.functions) {
      expect(verdict).toMatchObject({ verdict: "inconclusive", budget: true });
    }
    expect(cut.complete).toBe(false);
    const whole = verify(parse(source), { steps: 5_000 });
    expect(whole.cut).toBe(false);
    for (const report of whole.functions) {
      expect(report.inconclusive).toEqual([{ kind: "open-capture" }]);
    }
  });

  it("reads no finding from a cut run either, though the verification ended (A)", () => {
    const source = `f(x: int)<succeeds> := { x > 0; x }; w := ${loop}; 0`;
    const program = parse(source);
    const report = verify(program, { steps: 500 });
    expect(report.cut).toBe(true);
    expect(report.functions).toMatchObject([
      {
        verdict: "inconclusive",
        findings: [],
        inconclusive: [{ kind: "run-cut" }],
        notes: [],
        reliedOn: [],
      },
    ]);
    // The verification itself was done long before the cut.
    expect(report.functions[0]?.worlds.every((world) => world.status !== "running")).toBe(true);
    // Not cut, the same worlds are read.
    const whole = verify(program);
    expect([whole.cut, whole.functions[0]?.verdict]).toEqual([false, "violated"]);
    // A cut run is never complete, and its every row is unknown.
    expect(found(source, { steps: 500 })).toMatchObject({
      complete: false,
      diagnostics: [],
      functions: [{ verdict: "inconclusive", budget: true }],
    });
  });

  it("never throws or runs away looking for an example (C)", () => {
    // Each call doubles its argument: a step that prints it would need gigabytes.
    const source = "f(x: any)<decides>: any := ((1 | 2) | f[(x, x)]); 0";
    const result = found(source);
    expect(rows(result)).toEqual(["f: violated"]);
    expect(result.diagnostics).toMatchObject([
      {
        message:
          "declared <decides>, but this function may give several results (no example found)",
        witness: null,
        unconfirmed: true,
      },
    ]);
  });

  it("shows no example outside a parameter's function type (D)", () => {
    // (h = h holds, as any value equals itself: a different function is compared.)
    const inline =
      "f(h: type{(:int)<succeeds> => :int}, n: int)<succeeds> := { h = ((q: int) => q); 1 }; 0";
    const named = `t := type{(:int)<succeeds> => :int};
f(h: t, n: int)<succeeds> := { h = ((q: int) => q); 1 };
0`;
    for (const source of [inline, named]) {
      const result = found(source);
      // Stuck only with a run that shows it: none is run of a function type.
      expect(rows(result)[0]).toBe("f: inconclusive");
      expect(result.diagnostics).toEqual([]);
      expect(result.functions[0]?.inconclusive).toEqual([
        "It may get stuck, but only where its verification waited, and no run was found that shows it.",
      ]);
    }
    // Without the function type, the same body has its example.
    const untyped = found("f(h: any, n: int)<succeeds> := { h = ((q: int) => q); 1 }; 0");
    expect(untyped.diagnostics.some((diagnostic) => diagnostic.witness !== null)).toBe(true);
  });

  it("shows no name the source does not write (E)", () => {
    // The parser names the callee of `(h | h)[n]` $3, and the argument of f((y | y)) $1.
    const source = `exists c {
  f(x: int)<succeeds> := { x > 0; x };
  g(y: int)<decides> := f((y | y));
  k(h: type{(:int)<decides> => :int}, n: int)<succeeds> := { (h | h)[n] };
  m(x: int)<succeeds> := { x = c; 1 };
  0
}`;
    const result = found(source);
    const shown = result.diagnostics.flatMap((diagnostic) => [
      diagnostic.message,
      ...diagnostic.when,
    ]);
    for (const text of shown) expect(text).not.toMatch(/[$#?]|(^|[^\w'])'\w/);
    expect(shown).toContain(
      "declared <decides>, but this function may get stuck: f(…) gave no result, but its results must be exactly one: the check is stuck.",
    );
    expect(shown).toContain("…[n] fails");
    expect(shown).toContain(
      "declared <succeeds>, but this function may get stuck: Outer variable c can be checked but not bound inside this search; waiting for the enclosing branch to supply it.",
    );
    // The machine's own trace keeps its names: an ordinary run is as it was.
    const run = new Machine(parse("f(x: int) := { x > 0; x }; all{ f((0 | 0)) }")).run();
    expect(run.snapshot.branches[0]?.diagnostic).toContain("f($1) gave no result");
  });

  it("names a function by the definition that binds it, and no other by that name (E)", () => {
    const source = `p := ((x: int)<succeeds> => { x > 0; x }, 1);
q(y: int)<succeeds> := y;
all{
  ((z: int)<decides> => z)[1]
}`;
    const result = found(source);
    expect(result.functions.map((verdict) => verdict.name)).toEqual([
      "function at line 1",
      "q",
      "function at line 4",
    ]);
    // An example of a function with no name is its argument alone.
    expect(result.diagnostics[0]).toMatchObject({ subject: "function at line 1" });
    // Without the program's text there is no line to name: the code stands for it.
    const [unnamed] = verdicts(parse(source)).functions;
    expect(unnamed?.name).toContain("=>");
  });

  it("does not call a recursive function's verdict relative to itself (M14)", () => {
    const source = "f(n: int)<succeeds>: int := if (n < 1) then { fail } else { f[n - 1] }; f[2]";
    const [f] = found(source).functions;
    expect(f).toMatchObject({ verdict: "violated", relative: null });
    expect(f?.reliedOn).toEqual([{ name: "f", verdict: "violated", self: true }]);
  });
});

describe("unfolding recursion (VerifyLimits.unfoldRecursion)", () => {
  const source = "f(n: int)<succeeds> :=\n  if (n < 1) then { 0 } else { n + f[n - 1] };\nf[2]";
  const reasons = (unfoldRecursion: boolean) =>
    verdicts(parse(source), { source, limits: { ...VERDICT_LIMITS, unfoldRecursion } }).functions[0]
      ?.inconclusive;

  it("is off by default: a recursive call with no range gives up its world", () => {
    expect(reasons(false)).toEqual([
      "Verify does not unfold recursion, and this recursive function declares no range to take its call by.",
    ]);
  });

  it("runs the recursive call instead, splitting again at each level until a budget", () => {
    expect(reasons(true)).toEqual([
      `Budget: more than ${VERDICT_LIMITS.assumptions} assumptions on one path.`,
    ]);
  });

  it("inlines a recursive call with a range too, whose body's ascription Skolemise ends", () => {
    // As in the reference rewriter: the recursive call is inlined, and the
    // range its body ends in is skolemised there, so the unfolding stops
    // at one level and the function is proved either way.
    const declared = source.replace("f(n: int)<succeeds> :=", "f(n: int)<succeeds>: int :=");
    const found = (unfoldRecursion: boolean) =>
      verdicts(parse(declared), {
        source: declared,
        limits: { ...VERDICT_LIMITS, unfoldRecursion },
      }).functions[0]?.verdict;
    expect(found(false)).toBe("proved");
    expect(found(true)).toBe("proved");
  });
});

// A parameter is a term (Essential Verse): its match, an occurrence, a choice
// or a where condition included, is the domain, outside the checked count.
describe("verdicts: parameters as terms", () => {
  it.each([
    ["x := 3; f(x)<succeeds> := 1; 0", ["f: proved"], []],
    ["x := 3; f(x)<fails> := 1; 0", ["f: violated"], ["f[3]"]],
    ["f(1 | 2)<succeeds> := 77; 0", ["f: proved"], []],
    ["f(1 | 2)<succeeds> := (3 | 4); 0", ["f: violated"], ["f[1]"]],
    // x > 7 waits for x: int, and verify proves nothing that waits.
    ["f(x > 7; x: int)<succeeds> := x + 1; 0", ["f: inconclusive"], []],
    ["f(x: int where y := 2 * x)<succeeds> := y; 0", ["f: proved"], []],
    ["f(x: int where x > 0)<succeeds> := { x > 5; x }; 0", ["f: violated"], ["f[1]"]],
    ["f(x: any, :any)<succeeds> := any[x]; 0", ["f: proved"], []],
    ["f(_, y: int)<succeeds> := y; 0", ["f: proved"], []],
    // The body's own x is not the outer x the parameter refers to: the
    // check keeps the body's exists inside, after the match '1 = x.
    ["x := 3; f(x)<succeeds> := { x := 4; x }; f(3)", ["f: proved"], []],
    // Here the body's x is a new unknown, so the run is stuck, as verify says.
    ["x := 5; f(x)<succeeds> := { x: int; x > 4; x }; f[5]", ["f: stuck"], ["f[5]"]],
    ["f(x)<succeeds> := { x: int; x + 1 }; x := 5; f[5]", ["f: stuck"], ["f[5]"]],
  ] satisfies [string, string[], string[]][])(
    "gives %s its verdict",
    (source, expected, witnesses) => {
      const result = found(source);
      expect(rows(result)).toEqual(expected);
      expect(result.diagnostics.map((diagnostic) => diagnostic.witness)).toEqual(witnesses);
    },
  );

  it("checks a function term's wrapper against the argument, not its own parameter", () => {
    // The wrapper once called its own '1, so (1) => 3 "may get stuck".
    expect(rows(found("f((1) => 3) := 7; f[(n: int) => n + 2]"))).toEqual([
      "f: proved",
      "(1) => 3: proved",
      "function at line 1: proved",
    ]);
    expect(rows(found("f(x: int, ((1) => 3)) := 7; f[(1, (n: int) => n + 2)]"))).toEqual([
      "f: proved",
      "(1) => 3: proved",
      "function at line 1: proved",
    ]);
    // A wrong argument is still caught: 1 + 1 is not 3.
    expect(rows(found("f((1) => 3) := 7; f[(n: int) => n + 1]"))).toEqual([
      "f: proved",
      "(1) => 3: violated",
      "function at line 1: proved",
    ]);
  });
});

describe("verdicts: if and for terms in a parameter", () => {
  it("narrows an unknown argument through a for term: a tuple of the condition's length", () => {
    // Each :int waits for its item, and verify proves nothing that waits.
    expect(rows(found("f(xs := for (y := 1 | 2) { :int }) := xs; f[(1, 2)]"))).toEqual([
      "f: inconclusive",
    ]);
    // The domain's choices are not the body's: each world is one call.
    expect(rows(found("k(xs := for (y := 1 | 2) { 0 | 1 }) := xs; k[(0, 1)]"))).toEqual([
      "k: proved",
    ]);
    const result = found("h(xs := for (y := 1 | 2) { :int }) := { xs[1] > 5; 0 }; h[(1, 7)]");
    expect(rows(result)).toEqual(["h: violated"]);
    expect(result.diagnostics).toMatchObject([
      {
        message: "a function with no effect is <succeeds>, but this one may fail",
        witness: "h[(0, 0)]",
        when: [
          "argument is a tuple of 2",
          "argument.0 is an integer",
          "argument.1 is an integer",
          "argument.1 <= 5",
        ],
      },
    ]);
  });

  it("narrows an unknown argument through the branch an if term takes", () => {
    const result = found("g(y := if (1 = 1) then { :int } else { 0 }) := { y > 0; y }; g[1]");
    expect(rows(result)).toEqual(["g: violated"]);
    expect(result.diagnostics).toMatchObject([
      { witness: "g[0]", when: ["argument is an integer", "argument <= 0"] },
    ]);
    expect(
      rows(found("g(y := if (1 = 1) then { :int } else { 0 })<decides> := { y > 0; y }; g[1]")),
    ).toEqual(["g: proved"]);
  });
});
