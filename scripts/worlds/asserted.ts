/**
 * Which calls `f[x]` always give f what its types accept.
 *
 * `f[x]` may fail because x is rejected, so a run without needless tests keeps those of the
 * parameters. In `exec[c, s]` that is most of the work. To find out whether they can go, each such
 * call gets a test in front that has to succeed, `f'accepts(x); f[x]`, and the program is proved once
 * more. Where that is proved, the test never fails, so the types never reject x.
 */
import { bodySpine, exists, sequence } from "../../src/ast.ts";
import type { Atom, Expression } from "../../src/index.ts";
import { mainName } from "./translate.ts";
import { partsOf, withParts } from "./program.ts";
import type { Lambda } from "./program.ts";
import { proveProgram, unprovedCallee } from "./prove.ts";

const accepting = (name: string): string => `${name}'accepts`;
/** A function with the parameters of this one, that only tests them. */
function accepts({ parameter, body, declared }: Lambda): Lambda {
  const { names, matches } = bodySpine(body, declared?.domain ?? 0);
  const [first, ...others] = [...matches, { kind: "integer", value: 0n } satisfies Atom];
  if (first === undefined) throw new Error("A function without a body.");
  return {
    kind: "lambda",
    parameter,
    body: exists(names, sequence(first, ...others)),
    declared: { effect: "succeeds", domain: declared?.domain ?? 0 },
  };
}

/** The calls in a program, and the program with a test before each of those in these functions. */
function withTests(
  program: Expression,
  inside: ReadonlySet<string>,
): { readonly tested: Expression; readonly calls: ReadonlySet<Expression> } {
  const { functions } = partsOf(program);
  const calls = new Set<Expression>();
  const inBody = (part: Expression): Expression => {
    if (part.kind === "lambda") return part;
    if (part.kind === "check" && part.effect === "succeeds" && part.body.kind === "apply")
      return part;
    if (part.kind !== "apply") return withParts(part, inBody);
    const { callee } = part;
    if (part.typeCheck === true || callee.kind !== "variable" || !functions.has(callee.name))
      return part;
    calls.add(part);
    const test: Expression = {
      ...part,
      callee: { kind: "variable", name: accepting(callee.name) },
    };
    return sequence({ kind: "check", effect: "succeeds", body: test }, part);
  };
  const inFunction = (lambda: Lambda): Lambda => {
    const { names, matches, rest } = bodySpine(lambda.body, lambda.declared?.domain ?? 0);
    const [first, ...others] = [...matches, inBody(rest)];
    return first === undefined
      ? lambda
      : { ...lambda, body: exists(names, sequence(first, ...others)) };
  };
  const inProgram = (part: Expression): Expression => {
    if (part.kind === "exists") return { ...part, body: inProgram(part.body) };
    const isInside = inside.has(mainName);
    if (part.kind !== "sequence") return isInside ? inBody(part) : part;
    const { first, second } = part;
    if (first.kind !== "equal" || first.left.kind !== "variable" || first.right.kind !== "lambda")
      return { ...part, first: isInside ? inBody(first) : first, second: inProgram(second) };
    const { left, right } = first;
    const own = { ...first, right: inside.has(left.name) ? inFunction(right) : right };
    const test: Expression = {
      kind: "equal",
      left: { kind: "variable", name: accepting(left.name) },
      right: accepts(right),
    };
    return sequence(test, own, inProgram(second));
  };
  const names = [...functions.keys()].map(accepting);
  return { tested: exists(names, inProgram(program)), calls };
}

/** The calls `f[x]` of a proved program for which it is proved that f accepts x. */
export function acceptedCalls(program: Expression): ReadonlySet<Expression> {
  const { names, functions } = partsOf(program);
  if (new Set(names).size < names.length) return new Set();
  let inside = new Set([...functions.keys(), mainName]);
  for (;;) {
    const { tested, calls } = withTests(program, inside);
    if (calls.size === 0) return calls;
    const proofs = proveProgram(tested);
    const unproved = proofs.filter(({ outcome }) => outcome.kind !== "proved");
    // All has to be proved together, as each proof relies on what the others promise.
    if (unproved.length === 0) return calls;
    // One that only uses a function that isn't proved may still be right.
    const causes = unproved.filter((proof) => unprovedCallee(proof, proofs) === undefined);
    const names = new Set((causes.length > 0 ? causes : unproved).map(({ name }) => name));
    const left = [...inside].filter((name) => !names.has(name));
    if (left.length === inside.size) return new Set();
    inside = new Set(left);
  }
}
