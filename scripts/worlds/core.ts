// The language of experiments/checked-core/worlds, and calls to its proved
// checker and evaluator. A program there is a list of relations over
// numbered places: the arguments, then the result, then local variables.
import checker from "./worlds.cjs";

export type Operator = "+" | "-" | "*";
export type Target = "self" | number;
export type Goal =
  | { readonly kind: "yes" | "no" }
  | { readonly kind: "same"; readonly left: number; readonly right: number }
  | { readonly kind: "literal"; readonly place: number; readonly value: bigint }
  | { readonly kind: "pack"; readonly place: number; readonly items: readonly number[] }
  | {
      readonly kind: "arithmetic";
      readonly operator: Operator;
      readonly left: number;
      readonly right: number;
      readonly result: number;
    }
  | {
      readonly kind: "at most" | "below";
      readonly left: number;
      readonly right: number;
    }
  | { readonly kind: "number"; readonly place: number }
  | {
      readonly kind: "item";
      readonly tuple: number;
      readonly index: number;
      readonly result: number;
    }
  | { readonly kind: "or"; readonly left: Goal; readonly right: Goal }
  | { readonly kind: "and"; readonly goals: readonly Goal[] }
  | { readonly kind: "call"; readonly callee: Target; readonly args: readonly number[] }
  /** `own` is the first place that belongs to the construct itself. */
  | {
      readonly kind: "if";
      readonly own: number;
      readonly condition: Goal;
      readonly thenGoal: Goal;
      readonly elseGoal: Goal;
    }
  | {
      readonly kind: "once";
      readonly mayFail: boolean;
      readonly own: number;
      readonly goal: Goal;
    }
  | {
      readonly kind: "all";
      readonly own: number;
      readonly goal: Goal;
      readonly item: number;
      readonly whole: number;
    }
  | {
      readonly kind: "for";
      readonly own: number;
      readonly condition: Goal;
      readonly goal: Goal;
      readonly item: number;
      readonly whole: number;
    };

/** A symbolic value. In a promise, place k stands for argument or result k. */
export type Term =
  | { readonly kind: "place"; readonly place: number }
  | { readonly kind: "constant"; readonly value: bigint }
  | { readonly kind: "tuple"; readonly items: readonly Term[] }
  | { readonly kind: "part"; readonly tuple: Term; readonly index: Term }
  | { readonly kind: "length" | "size"; readonly of: Term }
  | {
      readonly kind: "arithmetic";
      readonly operator: Operator;
      readonly left: Term;
      readonly right: Term;
    }
  | { readonly kind: "result"; readonly call: Call; readonly place: number };
/** An answer of a call; `answer` tells apart calls that may have many. */
export interface Call {
  readonly callee: Target;
  readonly args: readonly (Term | null)[];
  readonly answer: "first" | number;
}
export type Claim = { readonly truth: boolean } & (
  | { readonly kind: "integer"; readonly of: Term }
  | { readonly kind: "at most" | "equal"; readonly left: Term; readonly right: Term }
  | { readonly kind: "answers"; readonly call: Call }
);
export type Count = "succeeds" | "decides" | "iterates" | "never";
export interface CorePromise {
  readonly inputs: readonly boolean[];
  readonly needs: readonly Claim[];
  readonly count: Count;
  readonly gives: readonly Claim[];
  readonly measure: Term;
}
export interface Relation {
  readonly promises: readonly CorePromise[];
  readonly body: Goal;
}
export type Value = bigint | readonly Value[];
export type Row = readonly (Value | null)[];

const reasons = [
  "Waiting",
  "NotAnInteger",
  "NotATuple",
  "OuterUnknown",
  "WrongCount",
  "NoDirection",
  "NotSmaller",
  "ManyAnswers",
  "BrokenEffect",
  "BrokenRange",
  "BadName",
  "TooDeep",
] as const;
export type Reason = (typeof reasons)[number];

const list = (texts: readonly string[]) => `[${texts.join(" ")}]`;
function integerText(value: bigint): string {
  if (value === 0n) return "0";
  return value > 0n ? `+${value.toString(2)}` : `-${(-value).toString(2)}`;
}
function goalText(goal: Goal): string {
  switch (goal.kind) {
    case "yes":
    case "no":
      return goal.kind;
    case "same":
      return `(same ${goal.left} ${goal.right})`;
    case "literal":
      return `(lit ${goal.place} ${integerText(goal.value)})`;
    case "pack":
      return `(pack ${goal.place} ${list(goal.items.map(String))})`;
    case "arithmetic":
      return `(arith ${goal.operator} ${goal.left} ${goal.right} ${goal.result})`;
    case "at most":
      return `(atmost ${goal.left} ${goal.right})`;
    case "below":
      return `(below ${goal.left} ${goal.right})`;
    case "number":
      return `(number ${goal.place})`;
    case "item":
      return `(item ${goal.tuple} ${goal.index} ${goal.result})`;
    case "or":
      return `(or ${goalText(goal.left)} ${goalText(goal.right)})`;
    case "and": {
      const [first, ...rest] = goal.goals;
      if (first === undefined) return "yes";
      if (rest.length === 0) return goalText(first);
      return `(and ${goalText(first)} ${goalText({ kind: "and", goals: rest })})`;
    }
    case "call":
      return `(use ${goal.callee} ${list(goal.args.map(String))})`;
    case "if":
      return `(if ${goal.own} ${goalText(goal.condition)} ${goalText(goal.thenGoal)} ${goalText(goal.elseGoal)})`;
    case "once":
      return `(once ${goal.mayFail} ${goal.own} ${goalText(goal.goal)})`;
    case "all":
      return `(all ${goal.own} ${goalText(goal.goal)} ${goal.item} ${goal.whole})`;
    case "for":
      return `(for ${goal.own} ${goalText(goal.condition)} ${goalText(goal.goal)} ${goal.item} ${goal.whole})`;
  }
}
function termText(term: Term): string {
  switch (term.kind) {
    case "place":
      return `(arg ${term.place})`;
    case "constant":
      return `(const ${integerText(term.value)})`;
    case "tuple":
      return list(term.items.map(termText));
    case "part":
      return `(part ${termText(term.tuple)} ${termText(term.index)})`;
    case "length":
      return `(len ${termText(term.of)})`;
    case "size":
      return `(size ${termText(term.of)})`;
    case "arithmetic":
      return `(op ${term.operator} ${termText(term.left)} ${termText(term.right)})`;
    case "result":
      throw new Error("A promise cannot speak of a call.");
  }
}
function claimText(claim: Claim): string {
  switch (claim.kind) {
    case "integer":
      return `((int ${termText(claim.of)}) ${claim.truth})`;
    case "at most":
      return `((le ${termText(claim.left)} ${termText(claim.right)}) ${claim.truth})`;
    case "equal":
      return `((eq ${termText(claim.left)} ${termText(claim.right)}) ${claim.truth})`;
    case "answers":
      throw new Error("A promise cannot speak of a call.");
  }
}
function promiseText(promise: CorePromise): string {
  const { inputs, needs, count, gives, measure } = promise;
  return `(${list(inputs.map(String))} ${list(needs.map(claimText))} ${count} ${list(gives.map(claimText))} ${termText(measure)})`;
}
const relationText = ({ promises, body }: Relation) =>
  `(${list(promises.map(promiseText))} ${goalText(body)})`;

type Tree = string | { readonly list: boolean; readonly items: readonly Tree[] };
function parseTree(text: string): Tree {
  const tokens = text.match(/[()[\]]|[^\s()[\]]+/g) ?? [];
  let at = 0;
  const next = (): Tree => {
    const token = tokens[at++];
    if (token === undefined) throw new Error(`Unexpected end: ${text}`);
    if (token !== "(" && token !== "[") return token;
    const items: Tree[] = [];
    while (tokens[at] !== ")" && tokens[at] !== "]") items.push(next());
    at++;
    return { list: token === "[", items };
  };
  return next();
}
const unexpected = (tree: Tree): Error => new Error(`Unexpected answer: ${JSON.stringify(tree)}`);
function word(tree: Tree | undefined): string {
  if (typeof tree !== "string") throw unexpected(tree ?? "nothing");
  return tree;
}
function items(tree: Tree | undefined): readonly Tree[] {
  if (tree === undefined || typeof tree === "string") throw unexpected(tree ?? "nothing");
  return tree.items;
}
function integerOf(text: string): bigint {
  if (text === "0") return 0n;
  const magnitude = BigInt(`0b${text.slice(1)}`);
  return text.startsWith("-") ? -magnitude : magnitude;
}
function valueOf(tree: Tree): Value {
  return typeof tree === "string" ? integerOf(tree) : tree.items.map(valueOf);
}
function targetOf(tree: Tree | undefined): Target {
  const text = word(tree);
  return text === "self" ? "self" : Number(text);
}
function callOf(parts: readonly Tree[]): Call {
  const [callee, args, which] = parts;
  return {
    callee: targetOf(callee),
    args: items(args).map((arg) => (arg === "none" ? null : termOf(arg))),
    answer: which === "first" ? "first" : Number(word(which)),
  };
}
function termOf(tree: Tree | undefined): Term {
  const parts = items(tree);
  if (typeof tree === "object" && tree.list) return { kind: "tuple", items: parts.map(termOf) };
  const [head, first, second, third] = parts;
  switch (head) {
    case "arg":
      return { kind: "place", place: Number(word(first)) };
    case "const":
      return { kind: "constant", value: integerOf(word(first)) };
    case "part":
      return { kind: "part", tuple: termOf(first), index: termOf(second) };
    case "len":
      return { kind: "length", of: termOf(first) };
    case "size":
      return { kind: "size", of: termOf(first) };
    case "op": {
      const operator = word(first);
      if (operator !== "+" && operator !== "-" && operator !== "*") throw unexpected(operator);
      return { kind: "arithmetic", operator, left: termOf(second), right: termOf(third) };
    }
    case "res":
      return { kind: "result", call: callOf(parts.slice(1, 4)), place: Number(word(parts[4])) };
    default:
      throw unexpected(tree ?? "nothing");
  }
}
function claimOf(tree: Tree): Claim {
  const [query, truthText] = items(tree);
  const truth = truthText === "true";
  const [head, ...rest] = items(query);
  switch (head) {
    case "int":
      return { kind: "integer", of: termOf(rest[0]), truth };
    case "le":
      return { kind: "at most", left: termOf(rest[0]), right: termOf(rest[1]), truth };
    case "eq":
      return { kind: "equal", left: termOf(rest[0]), right: termOf(rest[1]), truth };
    case "has":
      return { kind: "answers", call: callOf(rest), truth };
    default:
      throw unexpected(tree);
  }
}
function reasonOf(text: string): Reason {
  const found = reasons.find((reason) => reason === text);
  if (found === undefined) throw new Error(`The checker said: ${text}`);
  return found;
}

function ask(request: string): Tree {
  const text = checker.answer(request);
  if (text.startsWith("error:")) throw new Error(`The checker said: ${text}`);
  return parseTree(text);
}

/** Why a promise cannot be kept, and the latest fact first of a case where. */
export interface Complaint {
  readonly reason: Reason;
  readonly world: readonly Claim[];
}
/**
 * Ask the proved checker whether a relation keeps a promise, if the calls in
 * its body keep theirs. `library` has the promises of the definitions before
 * it, newest first.
 */
export function complaint(
  library: readonly (readonly CorePromise[])[],
  relation: Relation,
  promise: CorePromise,
): Complaint | null {
  const promises = list(library.map((each) => list(each.map(promiseText))));
  const said = ask(`(check ${promises} ${relationText(relation)} ${promiseText(promise)})`);
  if (said === "ok") return null;
  const [reason, world] = items(said);
  return { reason: reasonOf(word(reason)), world: items(world).map(claimOf) };
}
/** The check that the theorem is about, on a whole program, newest first. */
export function approveAll(code: readonly Relation[]): boolean {
  return ask(`(approve ${list(code.map(relationText))})`) === "true";
}
/** Run the first relation; a string says why the run stops. */
export function run(
  budget: number,
  code: readonly Goal[],
  args: Row,
): { readonly rows: readonly Row[] } | { readonly stopped: Reason } {
  const value = (each: Value): string =>
    typeof each === "bigint" ? integerText(each) : list(each.map(value));
  const row = list(args.map((arg) => (arg === null ? "none" : value(arg))));
  const said = ask(`(run ${budget} ${list(code.map(goalText))} ${row})`);
  if (typeof said === "string") return { stopped: reasonOf(said) };
  return {
    rows: said.items.map((each) =>
      items(each).map((cell) => (cell === "none" ? null : valueOf(cell))),
    ),
  };
}
