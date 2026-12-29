import { describe, expect, it } from "vite-plus/test";
import { compare } from "./compare.ts";
import { approveAll } from "./core.ts";
import { approved, explain } from "./explain.ts";
import { proveProgram } from "./prove.ts";

const split = `for (i: int; z := xs[i]; i > 0) { z }`;
const append = `app(xs: any, ys: any)<iterates> :=
  ((xs = (); ys) | (exists h, t { xs = (h, t); (h, app[t, ys]) }));`;
const fold = `fold(f: type{(:int, :int) => :int}, z: int, xs: tuple, i: int)<decides>: int :=
  { i >= 0; if (x := int[xs[i]]) then { fold[f, f[z, x], xs, i + 1] } else { z } };`;

/** Programs of which every function is proved. */
const proved: Readonly<Record<string, string>> = {
  "a natural number that gets smaller": `nat(x: int)<decides> := { x >= 0; x };
    fib(n: nat): nat := if (n < 2) then { n } else { fib[n - 1] + fib[n - 2] }; fib[7]`,
  "two arguments, one after the other": `ack(m: int, n: int)<decides>: int := {
      m >= 0; n >= 0;
      if (m = 0) then { n + 1 }
      else { if (n = 0) then { ack[m - 1, 1] } else { ack[m - 1, ack[m, n - 1]] } } };
    ack[2, 2]`,
  "what another function returns": `mod(a: int, b: int)<decides>: int :=
      { a >= 0; b > 0; if (a < b) then { a } else { mod[a - b, b] } };
    gcd(a: int, b: int)<decides>: int :=
      { a >= 0; b >= 0; if (b = 0) then { a } else { gcd[b, mod[a, b]] } };
    gcd[12, 18]`,
  "a tuple inside a tuple":
    "tree(t: any)<decides> := if (int[t]) then { t } else { for (x: t) { tree[x] } }; tree[(1, (2, 3))]",
  "a loop that leaves something out": `rev(xs: tuple): tuple :=
      if (x := xs[0]) then { rest := ${split}; rev[rest] + (x,) } else { () };
    rev[(1, 2, 3)]`,
  "either of two arguments": `ints(a: tuple)<decides> := for (x: a) { int[x] };
    tail(xs: ints): ints := ${split};
    merge(xs: ints, ys: ints): ints :=
      if (x := xs[0]) then {
        if (y := ys[0]) then {
          if (x <= y) then { (x,) + merge[tail[xs], ys] } else { (y,) + merge[xs, tail[ys]] }
        } else { xs }
      } else { ys };
    merge[(1, 4), (2, 3)]`,
  "a function given to a recursive function": `${fold} fold[((a: int, b: int) => a + b), 0, (1, 2), 0]`,
  "one that mentions a local value": `${fold}
    scale(k: int, xs: tuple)<decides>: int := fold[((a: int, b: int) => a + k * b), 0, xs, 0];
    scale[2, (1, 2, 3)]`,
  "a function run from its result": `${append} all { exists a, b { (1, (2, ())) = app[a, b]; (a, b) } }`,
};
/** Programs with a function that goes wrong, and the call that shows it. */
const wrong: Readonly<Record<string, readonly [string, string]>> = {
  "never ends": [
    "fact(n: int): int := if (n = 0) then { 1 } else { n * fact[n - 1] }; fact[3]",
    "fact[-1] does not end within the step limit",
  ],
  "gives two answers": ["f(x: int): int := (x | 2); f[1]", "f[0] gives 2 answers"],
  "may give no answer": ["f(x: int): int := { x > 0; x }; f[1]", "f[0] gives no answer"],
};

describe("the proved checker", () => {
  it.each(Object.entries(proved))("proves %s", { timeout: 30_000 }, (_, source) => {
    const proofs = proveProgram(source);
    expect(proofs.map(({ name, outcome }) => [name, outcome.kind])).toEqual(
      proofs.map(({ name }) => [name, "proved"]),
    );
    expect(approved(proofs)).toBe(true);
    // The proof is about a translation, so the Machine has to agree.
    expect(proofs.flatMap((proof) => compare(source, proof, 30).problems)).toEqual([]);
  });

  it.each(Object.entries(wrong))("finds a call where it %s", (_, [source, call]) => {
    const proofs = proveProgram(source);
    const texts = proofs.map((proof) => explain(source, proof, proofs));
    expect(texts[0]).toContain(`WRONG: ${call}`);
  });

  it("does not approve a promise that was not proved", () => {
    const never = { kind: "constant", value: 0n } as const;
    const loop = (measure: readonly (typeof never)[]) => ({
      name: "loop",
      promises: [{ inputs: [], needs: [], count: "succeeds" as const, gives: [], measure }],
      body: { kind: "call" as const, callee: "loop", args: [] },
    });
    expect(approveAll([loop([])])).toBe(false);
    expect(approveAll([loop([never])])).toBe(false);
  });

  it("says that it does not cover a program with references", () => {
    const source = "r := ref[1]; r";
    const proofs = proveProgram(source);
    expect(proofs.map(({ outcome }) => outcome.kind)).toEqual(["unsupported"]);
  });
});
