import { describe, expect, it } from "vite-plus/test";
import { infer } from "./infer.ts";
import { parse } from "./parser.ts";
import { conditionText, isBudgetReason, verdicts, whenText } from "./verdicts.ts";
import type { Verdicts } from "./verdicts.ts";

function found(source: string, options: Parameters<typeof verdicts>[1] = {}): Verdicts {
  return verdicts(parse(source), { source, ...options });
}

/** Each row as `name: verdict via verifier`. */
const rows = (result: Verdicts): string[] =>
  result.functions.map((verdict) => `${verdict.name}: ${verdict.verdict} via ${verdict.via}`);

const messages = (result: Verdicts): string[] =>
  result.diagnostics.map((diagnostic) => diagnostic.message);

describe("verdicts: the machine mode first, the analysis where it says unknown", () => {
  it("drops the analysis's diagnostic where the machine mode proves the function", () => {
    // Each alternative may fail, so the analysis joins them to "may fail";
    // a split on x > 5 shows one always succeeds.
    const source = "h := (x: int)<succeeds> => one { (x > 5; 1) | (x <= 5; 2) }; h[1]";
    expect(infer(parse(source)).diagnostics.map((diagnostic) => diagnostic.message)).toEqual([
      "declared <succeeds>, but this function may fail",
    ]);
    const result = found(source);
    expect(rows(result)).toEqual(["h: proved via machine"]);
    expect(result.diagnostics).toEqual([]);
    expect(result.complete).toBe(true);
  });

  it("gives a violation as the consumers' diagnostic, with its path condition and a witness", () => {
    const source = "safe := (n: int)<succeeds> => { n > 0; n }; safe[3]";
    const result = found(source);
    expect(rows(result)).toEqual(["safe: violated via machine"]);
    const [diagnostic] = result.diagnostics;
    expect(diagnostic).toMatchObject({
      message: "declared <succeeds>, but this function may fail",
      kind: "violation",
      via: "machine",
      fallback: false,
      when: ["n is an integer", "n <= 0"],
      witness: "safe[0]",
      subject: "safe",
    });
    // The same shape as before: the function's range, and the code to blame.
    const text = (range: { start: number; end: number } | null) =>
      range === null ? null : source.slice(range.start, range.end);
    expect(text(diagnostic?.range ?? null)).toBe("(n: int)<succeeds> => { n > 0; n }");
    expect(diagnostic?.culprits.map(text)).toEqual(["n > 0"]);
    expect(result.functions[0]?.findings).toEqual(result.diagnostics);
  });

  it("reports a world that cannot finish as stuck, which the analysis calls a failure", () => {
    const source = "f := (x)<succeeds> => x + 1; f[2]";
    expect(infer(parse(source)).diagnostics.map((diagnostic) => diagnostic.message)).toEqual([
      "declared <succeeds>, but this function may fail",
    ]);
    const result = found(source);
    expect(rows(result)).toEqual(["f: stuck via machine"]);
    expect(result.diagnostics.map((diagnostic) => [diagnostic.kind, diagnostic.witness])).toEqual([
      ["stuck", "f[()]"],
    ]);
    expect(messages(result)).toEqual([
      "declared <succeeds>, but this function may get stuck: + only accepts integers.",
    ]);
  });

  it("falls back to the analysis where the machine mode says unknown, and says so", () => {
    // References are not modelled by the machine mode.
    const source = `var total := 0;
count := (n: int)<succeeds><computes> => { var t := 0; set t = t + n; t };
add := (n: int)<succeeds><writes> => { set total = total + n; total };
bad := (n: int)<succeeds> => { set total = total + n; n > 0; n };
count(2)`;
    const result = found(source);
    expect(rows(result)).toEqual([
      "count: proved via analysis",
      "add: violated via analysis",
      "bad: violated via analysis",
    ]);
    for (const verdict of result.functions) {
      expect(verdict.unknown).toEqual(["Verify does not model references yet."]);
      expect(verdict.budget).toBe(false);
    }
    expect(
      result.diagnostics.map((diagnostic) => [diagnostic.message, diagnostic.fallback]),
    ).toEqual([
      // A heap effect is the analysis's own job, not a stand-in for the machine's.
      ["declared <writes>, but this function may read state from outside it", false],
      ["declared <succeeds>, but this function may fail", true],
    ]);
    expect(result.diagnostics.every((diagnostic) => diagnostic.via === "analysis")).toBe(true);
  });

  it("says when a budget, not the mode, made the machine's verdict unknown", () => {
    const source = "h := (x: int)<succeeds> => one { (x > 5; 1) | (x <= 5; 2) }; h[1]";
    const limited = found(source, { limits: { steps: 4_000, worlds: 2, assumptions: 24 } });
    expect(rows(limited)).toEqual(["h: violated via analysis"]);
    expect(limited.functions[0]?.budget).toBe(true);
    expect(limited.functions[0]?.unknown).toEqual([
      "Budget: more than 2 worlds in one verification.",
    ]);
    expect(limited.diagnostics.map((diagnostic) => diagnostic.fallback)).toEqual([true]);
    // The whole run's budget: the program never finishes, so nothing is made.
    const cut = found("f := (x: int)<succeeds> => x; f[1]", { steps: 3 });
    expect(cut.functions.every((verdict) => verdict.via === "analysis")).toBe(true);
    expect(isBudgetReason("Budget: more than 2 worlds in one verification.")).toBe(true);
    expect(isBudgetReason("Verify does not model references yet.")).toBe(false);
  });

  it("passes on what the analysis lists outside any declared function", () => {
    const source = "positive := n => { n > 0; n }; positive[5] | positive(-1)";
    const result = found(source);
    expect(result.functions).toEqual([]);
    expect(result.diagnostics).toMatchObject([
      { message: "may error: its body gives 0 to 1 results", kind: "note", via: "analysis" },
    ]);
    expect(messages(result)).toEqual(
      infer(parse(source)).diagnostics.map((diagnostic) => diagnostic.message),
    );
  });

  it("drops a check's note inside a function the machine mode decided", () => {
    // The analysis reports a false "may error" on odd(n - 1) and even(n - 1).
    const source = `nat := (n: int) => { n >= 0; n };
even := (n: nat)<succeeds> => if (n = 0) then { 1 } else { odd(n - 1) };
odd := (n: nat)<succeeds> => if (n = 0) then { 0 } else { even(n - 1) };
even(2)`;
    expect(infer(parse(source)).diagnostics.length).toBeGreaterThan(0);
    const result = found(source);
    expect(rows(result)).toEqual(["even: proved via machine", "odd: proved via machine"]);
    expect(result.diagnostics).toEqual([]);
  });

  it("says prominently when a proof rests on a callee that breaks its declaration", () => {
    const source = `g := (n: int)<succeeds>: (r => { n > 0; r }) => n;
f := (x: int)<succeeds> => g[x];
f[1]`;
    const result = found(source);
    expect(rows(result)).toEqual(["g: violated via machine", "f: proved via machine"]);
    const [g, f] = result.functions;
    expect(g?.relative).toBeNull();
    expect(f?.relative).toBe("relative to g, which may fail");
    expect(f?.reliedOn).toEqual([{ name: "g", verdict: "violated", self: false }]);
    // Only g is reported: f keeps its effect wherever g keeps its own.
    expect(result.diagnostics.map((diagnostic) => diagnostic.subject)).toEqual(["g"]);
  });

  it("lists what a verdict relies on, a function's own recursion included", () => {
    const source = "f := (n: int)<succeeds> => if (n < 1) then { 0 } else { n + f[n - 1] }; f[2]";
    const [f] = found(source).functions;
    expect(f?.verdict).toBe("proved");
    expect(f?.reliedOn).toEqual([{ name: "f", verdict: "proved", self: true }]);
    expect(f?.relative).toBeNull();
  });

  it("names a function type by its text, and a proof relative to it as such", () => {
    const source = `apply := (f: type{(:int)<succeeds> => :int}, x: int)<succeeds> => f[f[x]];
nat := (n: int) => { n >= 0; n };
gg := (x: nat) => 1;
apply[gg, 2]`;
    const result = found(source);
    expect(rows(result)).toEqual([
      "apply: proved via machine",
      "(:int)<succeeds> => :int: violated via machine",
    ]);
    expect(result.functions[0]?.relative).toBe(
      "relative to the type (:int)<succeeds> => :int, a function of which may fail",
    );
    expect(messages(result)).toEqual([
      "declared <succeeds>, but a function of this type may fail",
      "declared <succeeds>, but this call may fail with this argument",
    ]);
  });

  it("is plain data, in source order", () => {
    const source = `safe := (n: int)<succeeds> => { n > 0; n };
f := (x)<succeeds> => x + 1;
positive := n => { n > 0; n };
positive(-1)`;
    const result = found(source);
    expect(structuredClone(result)).toEqual(result);
    expect(() => JSON.stringify(result)).not.toThrow();
    expect(result.functions.map((verdict) => verdict.id)).toEqual([0, 1]);
    const starts = result.diagnostics.map((diagnostic) => diagnostic.range?.start ?? 0);
    expect(starts).toEqual([...starts].sort((left, right) => left - right));
    expect(result.diagnostics.map((diagnostic) => diagnostic.kind)).toEqual([
      "violation",
      "stuck",
      "note",
    ]);
  });

  it("words a path condition for the page", () => {
    expect(whenText([])).toBe("");
    expect(whenText(["x is an integer", "x <= 0"])).toBe("when x is an integer and x ≤ 0");
    expect(conditionText("1 >= n")).toBe("1 ≥ n");
  });
});
