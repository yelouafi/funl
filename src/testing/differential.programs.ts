/*
 * Generated programs for the differential oracle
 * (src/testing/differential.oracle.ts): small definitions of `f`, composed
 * from the fragments that broke verify in review (docs/verify.md, "Verify's
 * own approximations are never evidence"), kept as a tree so a failing
 * program can be shrunk. Used by the tests; it is not part of verify.
 *
 * The fragments: a for over x (a tuple of unknown length), with or without
 * a filter; holders (`one{ () + 1 }`, `one{ z > 0 }`), stuck steps
 * (`() + 1`, `0[0]`; the branch had `ord(0)`, a built-in main lacks), an ungated `fail` and a gated `(fail | fail)`, forks
 * `(1 | 2)`, comparisons of an item that split it in cells, `int[c]`;
 * wrappers `all{ (…) | 1 }`, `one{…}`, `if`; an outer `z: any` bound after
 * the for, by a plain step or by a choice; a later for whose round holds;
 * declared callees of each effect, called in a body or a filter; an
 * ascription to a user type that may fork; guards on x; steps that may use
 * references; and, now and then, an unused definition that mentions
 * `alloc`, which changes how the whole program orders its effects.
 */

/** A deterministic generator of numbers in [0, 1) (mulberry32), so a seed gives the same programs. */
export function prng(seed: number): () => number {
  let state = seed >>> 0;
  return () => {
    state = (state + 0x6d2b79f5) >>> 0;
    let mixed = state;
    mixed = Math.imul(mixed ^ (mixed >>> 15), mixed | 1);
    mixed ^= mixed + Math.imul(mixed ^ (mixed >>> 7), mixed | 61);
    return ((mixed ^ (mixed >>> 14)) >>> 0) / 4294967296;
  };
}

/**
 * A piece of the function's body. Text is a fragment the shrinker treats
 * as a whole; the others are the shapes it may take apart.
 */
export type Node =
  | { readonly kind: "text"; readonly text: string }
  /** `{ a; b }`, or the function's body itself. */
  | { readonly kind: "block"; readonly items: readonly Node[] }
  | { readonly kind: "choice"; readonly left: Node; readonly right: Node }
  | { readonly kind: "one"; readonly body: Node }
  /**
   * `all{ (body) | 1 }`, whose search ends only when its body does, or
   * `all{ body }` (`plain`).
   */
  | { readonly kind: "all"; readonly body: Node; readonly plain: boolean }
  | {
      readonly kind: "if";
      readonly condition: Node;
      readonly consequent: Node;
      readonly otherwise: Node;
    }
  | {
      readonly kind: "for";
      readonly item: string;
      /** What it iterates over: x, a tuple bound earlier, or a literal. */
      readonly over: string;
      readonly filter: Node | null;
      readonly body: Node;
    }
  /** `name := value`, or `name: type := value` for an ascription. */
  | {
      readonly kind: "bind";
      readonly name: string;
      readonly type: string | null;
      readonly value: Node;
    };

export type Effect = "decides" | "succeeds" | "fails";
export type Parameter = "tuple" | "int" | "typed";

/** Declarations the body may call or ascribe to, each with variants. */
export const HELPERS = {
  d: ["d(n: int)<decides>: int := n"],
  g: [
    "g(n: any)<fails>: int := fail",
    "g(n: any)<fails>: int := { h: any; h[0]; (fail | fail) }",
    "g(n: any)<fails>: int := if (1) then { fail } else { var w := 0; w }",
  ],
  s: ["s(n: any)<succeeds>: int := 1", "s(n: any)<succeeds>: any := { one{ () + 1 } | 1 }"],
  t: ["t(n: any) := 1 | fail", "t(n: any) := n", "t(n: any) := (n | fail)"],
  // A parameter whose type's match interacts with the body that binds it.
  p: [
    "tp(n: any) := { y: any; for (i: y) { one{ () + 1 } }; (fail | fail); y }; p(v: tp)<fails>: int := { v = (1,); 1 }",
    "tp(n: any) := n; p(v: tp)<decides>: int := v",
  ],
  // A declared callee with an ascription of its own.
  k: ["kk(n: any)<fails> := { () + 1; :int = fail }", "kk(n: any)<succeeds> := { :int = 1 }"],
  // f's parameter type, where it is not int or tuple: one that may give
  // several alternatives, each of which f's effect is checked on alone.
  pt: [
    "pt(n: any) := n",
    "pt(n: any)<iterates> := 0 | 1",
    "pt(n: int)<iterates> := n | (n + 1)",
    "pt(n: int) := { n >= 0; n }",
  ],
  // A helper with no effect, run inline, with an ascription inside.
  b: ["b(n: any) := { a: t := n; a }", "b(n: any) := { a: t := 1; n }"],
} as const;

export type HelperName = keyof typeof HELPERS;
/** Each helper with the name a body calls it by, in the order they are written; t is ascribed to. */
const HELPER_CALLS: readonly (readonly [HelperName, string | null])[] = [
  ["d", "d"],
  ["g", "g"],
  ["s", "s"],
  ["t", null],
  ["p", "p"],
  ["k", "kk"],
  ["b", "b"],
];

export interface Program {
  /**
   * f's parameter: `x: tuple`, `x: int`, or `x: pt`, a type of the
   * program's own (HELPERS.pt), which may give several alternatives.
   */
  readonly parameter: Parameter;
  readonly effect: Effect;
  /** The variant of each helper (an index into HELPERS); a helper is written only where used. */
  readonly variants: Readonly<Record<HelperName, number>>;
  /** Whether the program defines an unused `m(n: any) := alloc(n)`. */
  readonly alloc: boolean;
  /**
   * A tuple literal, where the body is not f's but a range type's: `tr(x:
   * tuple)<decides> := body; rg(n: int)<succeeds>: tr := range; f(n:
   * int)<effect> := rg[n]`, so that the range may discharge a world of f.
   */
  readonly range: string | null;
  /** The function's body: a block of statements. */
  readonly body: Node;
}

const text = (value: string): Node => ({ kind: "text", text: value });

/** The program's source: the helpers it uses, then f. */
export function render(program: Program): string {
  const body = renderNode(program.body);
  const calls = (name: string): boolean => new RegExp(`\\b${name}[[(]`).test(body);
  const used = HELPER_CALLS.filter(([helper, call]) =>
    call === null ? /:\s*t\s*:=/.test(body) || (helper === "t" && calls("b")) : calls(call),
  ).map(([helper]) => helper);
  const typed =
    program.parameter === "typed" ? [HELPERS.pt[program.variants.pt] ?? HELPERS.pt[0]] : [];
  const helpers = [
    ...typed,
    ...used.map((name) => HELPERS[name][program.variants[name]] ?? HELPERS[name][0] ?? ""),
  ];
  const parameter = `x: ${program.parameter === "typed" ? "pt" : program.parameter}`;
  const defined =
    program.range === null
      ? [`f(${parameter})<${program.effect}> := ${body}`]
      : [
          `tr(${parameter})<decides> := ${body}`,
          `rg(n: int)<succeeds>: tr := ${program.range}`,
          `f(n: int)<${program.effect}> := rg[n]`,
        ];
  return [...(program.alloc ? ["m(n: any) := alloc(n)"] : []), ...helpers, ...defined].join("; ");
}

function renderNode(node: Node): string {
  switch (node.kind) {
    case "text":
      return node.text;
    case "block":
      return `{ ${node.items.map(renderNode).join("; ")} }`;
    case "choice":
      return `(${renderNode(node.left)} | ${renderNode(node.right)})`;
    case "one":
      return `one{ ${renderNode(node.body)} }`;
    case "all":
      return node.plain
        ? `all{ ${renderNode(node.body)} }`
        : `all{ (${renderNode(node.body)}) | 1 }`;
    case "if":
      return `if (${renderNode(node.condition)}) then { ${renderNode(node.consequent)} } else { ${renderNode(node.otherwise)} }`;
    case "for": {
      const filter = node.filter === null ? "" : `; ${renderNode(node.filter)}`;
      return `for (${node.item}: ${node.over}${filter}) { ${renderNode(node.body)} }`;
    }
    case "bind":
      return node.type === null
        ? `${node.name} := ${renderNode(node.value)}`
        : `${node.name}: ${node.type} := ${renderNode(node.value)}`;
  }
}

/** What an expression may name where it is generated. */
interface Scope {
  readonly parameter: Parameter;
  /** The item of the innermost for, or x for an integer parameter at top level. */
  readonly operand: string | null;
  /** Items of the fors around, innermost last, for naming a nested for's item. */
  readonly items: readonly string[];
  /** The outer unknowns declared `: any` and bound late: z, and sometimes y. */
  readonly unknowns: readonly string[];
  /** Names bound to tuples earlier in the body. */
  readonly tuples: readonly string[];
}

class ProgramGenerator {
  private readonly next: () => number;
  private fresh = 0;

  constructor(seed: number) {
    this.next = prng(seed);
  }

  chance(probability: number): boolean {
    return this.next() < probability;
  }

  pick<T>(items: readonly T[]): T {
    const item = items[Math.floor(this.next() * items.length)];
    if (item === undefined) throw new Error("pick from an empty list");
    return item;
  }

  /** A name no other binding of the body has. */
  name(prefix: string): string {
    return `${prefix}${this.fresh++}`;
  }

  /** A fragment with nothing inside to take apart. */
  leaf(scope: Scope): Node {
    const operand = scope.operand;
    const unknowns = scope.unknowns;
    const choices: string[] = [
      "1",
      "one{ () + 1 }",
      "() + 1",
      "0[0]",
      "fail",
      "(fail | fail)",
      "(1 | 2)",
    ];
    const h = this.name("h");
    choices.push(`{ ${h}: any; ${h}[0] }`);
    // Waiting on an unknown that the body binds later is what a later
    // choice that binds it interacts with: weighted up.
    for (const name of unknowns) choices.push(`one{ ${name} > 0 }`, `${name} > 0`, `${name} > 0`);
    if (operand !== null) {
      const k = this.name("k");
      choices.push(
        operand,
        `${operand} > 0`,
        `${operand} = 0`,
        `${operand} = 1`,
        `int[${operand}]`,
        `d[${operand}]`,
        `d(${operand})`,
        `g[${operand}]`,
        `s[${operand}]`,
        `p[${operand}]`,
        `kk[${operand}]`,
        `b[${operand}]`,
        `{ ${k}: t := ${operand}; ${k} }`,
      );
    } else {
      choices.push("d[x]", "g[x]", "s[x]", "p[x]", "kk[x]", "b[x]");
    }
    for (const tuple of scope.tuples) choices.push(`for (v: ${tuple}) { one{ () + 1 } }`);
    return text(this.pick(choices));
  }

  /** A condition for an if: a comparison, a type test, or a call that decides. */
  condition(scope: Scope): Node {
    const operand = scope.operand;
    const choices = ["1", "(1 | 2)", "one{ () + 1 }"];
    for (const name of scope.unknowns) choices.push(`${name} > 0`);
    if (operand !== null) {
      choices.push(`${operand} = 0`, `${operand} = 1`, `${operand} > 0`, `int[${operand}]`);
      choices.push(`d[${operand}]`, `d[${operand}]`);
    }
    return text(this.pick(choices));
  }

  expression(scope: Scope, depth: number): Node {
    if (depth <= 0 || this.chance(0.35)) return this.leaf(scope);
    const inner = (): Node => this.expression(scope, depth - 1);
    const shapes: (() => Node)[] = [
      () => ({ kind: "block", items: [inner(), inner()] }),
      () => ({ kind: "choice", left: inner(), right: inner() }),
      () => ({ kind: "one", body: inner() }),
      () => ({ kind: "all", body: inner(), plain: this.chance(0.3) }),
      () => ({
        kind: "if",
        condition: this.condition(scope),
        consequent: inner(),
        otherwise: inner(),
      }),
    ];
    if (scope.parameter === "tuple" && scope.items.length < 2) {
      // A nested for may run over a part of x: a tuple read from x[1].
      shapes.push(() => this.forOver(this.pick(["x", "x", "x[1]"]), scope, depth - 1));
    }
    // A step that may wait, fail or hold, then a value: twice as likely as
    // the others, since it is how a round waits on z, splits its item in
    // cells, or holds a later choice.
    const guarded = (): Node => this.guarded(scope);
    shapes.push(guarded, guarded);
    return this.pick(shapes)();
  }

  /**
   * A for's filter: any expression; or one that gives a result in one
   * alternative and may be stuck or fail in another (`1 | { c = 1; () + 1
   * }`), which holds back the items after it; or, with two unknowns about,
   * a filter that waits on both, which are bound apart.
   */
  filter(scope: Scope, depth: number): Node {
    const [first, second] = scope.unknowns;
    if (first !== undefined && second !== undefined && this.chance(0.3)) {
      return { kind: "block", items: [text(`${second} > 0`), text(`${first} > 0`)] };
    }
    switch (Math.floor(this.next() * 3)) {
      case 0:
        return this.expression(scope, Math.min(depth, 2));
      case 1:
        return {
          kind: "choice",
          left: text(this.pick(["1", scope.operand ?? "1"])),
          right: this.chance(0.3)
            ? text(this.pick(["() + 1", "0[0]"]))
            : this.split(scope, ["() + 1", "0[0]"]),
        };
      default:
        return this.guarded(scope);
    }
  }

  /** `{ step; value }`, a step that may wait, fail or hold before a value. */
  guarded(scope: Scope): Node {
    const operand = scope.operand;
    const steps = ["one{ () + 1 }", "(fail | fail)"];
    const values = ["1", "(1 | 2)", "() + 1"];
    for (const name of scope.unknowns) steps.push(`${name} > 0`, `one{ ${name} > 0 }`);
    if (operand !== null) {
      steps.push(`${operand} = 1`, `${operand} = 0`, `${operand} > 0`, `int[${operand}]`);
      values.push(operand);
    }
    return { kind: "block", items: [text(this.pick(steps)), text(this.pick(values))] };
  }

  /**
   * `{ c = 1; value }`: a comparison that splits the item's kind in cells,
   * then one of these values (a fork, or a stuck step), so that rounds of
   * different cells end differently.
   */
  split(scope: Scope, values: readonly string[]): Node {
    const operand = scope.operand ?? "x";
    const comparison = this.pick([`${operand} = 1`, `${operand} = 0`, `${operand} > 0`]);
    return { kind: "block", items: [text(comparison), text(this.pick(values))] };
  }

  /**
   * A for's body: any expression; or a split of its item's cells; or, with
   * an unknown about, a wait on it, which a later choice that binds it wakes.
   */
  forBody(scope: Scope, depth: number): Node {
    const item = scope.operand ?? "x";
    const [unknown] = scope.unknowns;
    if (unknown !== undefined && this.chance(0.25)) {
      return this.pick<Node>([
        text(`${unknown} > 0`),
        { kind: "block", items: [text(`${unknown} > 0`), text(item)] },
      ]);
    }
    if (this.chance(0.3)) return this.split(scope, ["(1 | 2)", `(${item} | 1)`, "1", item]);
    return this.expression(scope, depth);
  }

  /** A for over a tuple, its item fresh, with a filter now and then. */
  forOver(over: string, scope: Scope, depth: number): Node {
    const item = ["c", "n", "e"][scope.items.length] ?? "e";
    const inside: Scope = { ...scope, operand: item, items: [...scope.items, item] };
    return {
      kind: "for",
      item,
      over,
      filter: this.chance(0.35) ? this.filter(inside, depth) : null,
      body: this.forBody(inside, depth),
    };
  }

  program(): Program {
    const parameter = this.pick<Parameter>(["tuple", "tuple", "tuple", "tuple", "int", "typed"]);
    const effect = this.pick<Effect>(["decides", "decides", "succeeds", "fails"]);
    const z = this.chance(0.5);
    const unknowns = z ? (this.chance(0.3) ? ["z", "y"] : ["z"]) : [];
    let scope: Scope = {
      parameter,
      operand: parameter === "tuple" ? null : "x",
      items: [],
      unknowns,
      tuples: [],
    };
    const statements: Node[] = [];
    const later: Node[] = [];
    if (parameter === "tuple") {
      const guards = ["x[0] = 0", "x[1] = 0", "x[0]", "for (a: x) { a = 0 }", "x[3] = 0"];
      while (this.chance(0.4)) statements.push(text(this.pick(guards)));
      if (this.chance(0.1)) statements.push(text(`x[0] = ${this.pick(["7", "'a'", "()"])}`));
    } else if (this.chance(0.3)) {
      statements.push(text(this.pick(["x > 0", "x = 0", "x >= 0"])));
    }
    for (const name of unknowns) statements.push(text(`${name}: any`));
    // An earlier generator that a later binding wakes: `qe: any; for (v:
    // qe) { one{ () + 1 } }`, then `qe = r + (1,)`.
    const early = parameter === "tuple" && this.chance(0.12);
    if (early) statements.push(text("qe: any"), text("for (v: qe) { one{ () + 1 } }"));
    // The shapes of most reviewers' repros, each a scenario: a for that
    // waits on z, a later for whose round holds on z, then a choice that
    // binds z; or a pending declared call collected into a tuple a holder
    // iterates, then z bound through an ascription to a type that forks.
    const scenario = z ? this.pick(["none", "none", "waits", "collected"] as const) : "none";
    const waitsOnZ = scenario === "waits" && parameter === "tuple";
    if (waitsOnZ) {
      const name = this.name("r");
      const inside: Scope = { ...scope, operand: "c", items: ["c"] };
      statements.push({
        kind: "bind",
        name,
        type: null,
        value: {
          kind: "for",
          item: "c",
          over: "x",
          filter: this.chance(0.3) ? this.filter(inside, 1) : null,
          body: this.pick<Node>([
            text("z > 0"),
            { kind: "block", items: [text("z > 0"), text("c")] },
            { kind: "block", items: [text("one{ z > 0 }"), text("c")] },
          ]),
        },
      });
      scope = { ...scope, tuples: [...scope.tuples, name] };
    }
    if (scenario === "collected") {
      const name = this.name("q");
      statements.push({
        kind: "bind",
        name,
        type: null,
        value: {
          kind: "all",
          plain: true,
          body: {
            kind: "block",
            items: [text("one{ z > 0 }"), text(this.pick(["g[0]", "g[x]", "s[0]", "kk[0]"]))],
          },
        },
      });
      scope = { ...scope, tuples: [...scope.tuples, name] };
    }
    // Mostly one or two main statements: each more adds ways to fail first.
    const count = scenario !== "none" ? this.pick([0, 0, 1]) : this.pick([1, 1, 2, 2, 3]);
    for (let index = 0; index < count; index++) {
      const statement = this.statement(scope);
      statements.push(statement);
      if (statement.kind === "bind" && statement.type === null) {
        scope = { ...scope, tuples: [...scope.tuples, statement.name] };
      }
    }
    if (early) {
      const [tuple] = scope.tuples;
      later.push(text(`qe = ${tuple ?? "()"} + (1,)`));
    }
    // The later steps: a for whose round holds, the unknowns bound, and an ending.
    if (scope.tuples.length > 0 && (scenario !== "none" || this.chance(0.5))) {
      const [first] = scope.tuples;
      const tuple = scenario !== "none" && first !== undefined ? first : this.pick(scope.tuples);
      later.push(
        text(
          z && (scenario !== "none" || this.chance(0.6))
            ? this.pick([
                `for (${tuple} = ()) { one{ z > 0 } }`,
                `for (v: (1,); ${tuple} = ()) { one{ z > 0 } }`,
              ])
            : `for (v: ${tuple}) { one{ () + 1 } }`,
        ),
      );
    } else if (this.chance(0.2)) {
      later.push(text("for (v: (1,)) { one{ () + 1 } }"));
    }
    if (this.chance(0.2)) {
      const h = this.name("h");
      later.push(
        text(
          this.pick([
            "if (1) then { 1 } else { var w := 0; w }",
            `{ ${h}: any; ${h}[0] }`,
            `${this.name("k")}: t := 1`,
            "s[0]",
            "g[0]",
          ]),
        ),
      );
    }
    statements.push(...later);
    if (unknowns.includes("y")) statements.push(text("y = 1"));
    if (z) {
      const kz = this.name("kz");
      statements.push(
        text(
          scenario === "collected"
            ? this.pick([`${kz}: t := 1; z = ${kz}`, "z = 1"])
            : this.pick([
                "z = 1",
                "({ z = 1; 1 } | { z = 1; fail })",
                "({ z = 1; 1 } | { z = 2; 2 })",
                "if (one{ (1 | 2) }) then { z = 1 } else { z = 1 }",
                // An ascription whose skolemise step may fork, then z bound to it.
                `${kz}: t := 1; z = ${kz}`,
              ]),
        ),
      );
    }
    const range =
      parameter === "tuple" && this.chance(0.08) ? this.pick(["(0,)", "()", "(1, ())"]) : null;
    const endings = ["(fail | fail)", "1", "x", "(1 | 2)", ...scope.tuples];
    if (range !== null) statements.push(text("x"));
    else if (this.chance(0.7)) statements.push(text(this.pick(endings)));
    return {
      parameter,
      effect,
      variants: {
        d: 0,
        g: scenario === "collected" ? 0 : Math.floor(this.next() * HELPERS.g.length),
        s: Math.floor(this.next() * HELPERS.s.length),
        t: scenario === "collected" ? 0 : Math.floor(this.next() * HELPERS.t.length),
        p: Math.floor(this.next() * HELPERS.p.length),
        k: Math.floor(this.next() * HELPERS.k.length),
        b: Math.floor(this.next() * HELPERS.b.length),
        pt: Math.floor(this.next() * HELPERS.pt.length),
      },
      alloc: this.chance(0.15),
      range,
      body: { kind: "block", items: statements },
    };
  }

  /** One of the body's main statements. */
  statement(scope: Scope): Node {
    const shapes: (() => Node)[] = [
      () => this.expression(scope, 2),
      () => ({ kind: "bind", name: this.name("q"), type: null, value: this.searched(scope) }),
      () => ({ kind: "bind", name: this.name("k"), type: "t", value: this.leaf(scope) }),
    ];
    if (scope.parameter === "tuple") {
      const bound = (): Node => ({
        kind: "bind",
        name: this.name("r"),
        type: null,
        value: this.forOver("x", scope, 2),
      });
      shapes.push(bound, bound, () => this.forOver("x", scope, 2));
    }
    return this.pick(shapes)();
  }

  /** An `all{ (…) | 1 }` around a for or another expression: a tuple of what its body gives. */
  searched(scope: Scope): Node {
    const body =
      scope.parameter === "tuple" && this.chance(0.6)
        ? this.forOver("x", scope, 2)
        : this.expression(scope, 2);
    return { kind: "all", body, plain: this.chance(0.3) };
  }
}

/** The program a seed gives. */
export function generate(seed: number): Program {
  return new ProgramGenerator(seed).program();
}

/**
 * The programs one step simpler than this one, most drastic first: a
 * statement or part removed, a wrapper replaced by what it wraps, a
 * fragment replaced by `1`, a filter dropped, the `alloc` definition
 * dropped, a helper's first variant. Some do not parse (a name left
 * unbound): the shrinker discards them.
 */
export function* simpler(program: Program): Generator<Program> {
  for (const body of simplerNodes(program.body, true)) yield { ...program, body };
  if (program.alloc) yield { ...program, alloc: false };
  if (program.range !== null && program.range !== "()") yield { ...program, range: "()" };
  for (const name of [...HELPER_CALLS.map(([helper]) => helper), "pt" as const]) {
    if (program.variants[name] !== 0) {
      yield { ...program, variants: { ...program.variants, [name]: 0 } };
    }
  }
}

function* simplerNodes(node: Node, top = false): Generator<Node> {
  switch (node.kind) {
    case "text":
      if (node.text !== "1") yield text("1");
      return;
    case "block": {
      const { items } = node;
      for (let index = 0; index < items.length; index++) {
        const rest = items.filter((_, at) => at !== index);
        if (rest.length === 0) continue;
        const [only] = rest;
        yield !top && rest.length === 1 && only !== undefined ? only : { ...node, items: rest };
      }
      for (let index = 0; index < items.length; index++) {
        const item = items[index];
        if (item === undefined) continue;
        for (const replaced of simplerNodes(item)) {
          yield { ...node, items: items.map((found, at) => (at === index ? replaced : found)) };
        }
      }
      return;
    }
    case "choice":
      yield node.left;
      yield node.right;
      for (const left of simplerNodes(node.left)) yield { ...node, left };
      for (const right of simplerNodes(node.right)) yield { ...node, right };
      return;
    case "one":
      yield node.body;
      for (const body of simplerNodes(node.body)) yield { ...node, body };
      return;
    case "all":
      yield node.body;
      if (!node.plain) yield { ...node, plain: true };
      for (const body of simplerNodes(node.body)) yield { ...node, body };
      return;
    case "if":
      yield node.consequent;
      yield node.otherwise;
      for (const condition of simplerNodes(node.condition)) yield { ...node, condition };
      for (const consequent of simplerNodes(node.consequent)) yield { ...node, consequent };
      for (const otherwise of simplerNodes(node.otherwise)) yield { ...node, otherwise };
      return;
    case "for":
      if (node.filter !== null) yield { ...node, filter: null };
      if (node.filter !== null) {
        for (const filter of simplerNodes(node.filter)) yield { ...node, filter };
      }
      for (const body of simplerNodes(node.body)) yield { ...node, body };
      return;
    case "bind":
      if (node.type !== null) yield { ...node, type: null };
      for (const value of simplerNodes(node.value)) yield { ...node, value };
      return;
  }
}
