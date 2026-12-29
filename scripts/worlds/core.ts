// The language of experiments/checked-core/worlds, and calls to its proved
// checker and evaluator. A program there is a list of relations over
// numbered places: the arguments, then the result, then local variables.
import checker from "./worlds.cjs";

export type Operator = "+" | "-" | "*";
/**
 * What a call takes of the callee's answers, when not each of them in turn:
 * the tuple of all results, or the first answer.
 */
export type Take = "all" | "first";
export type Goal =
  | { readonly kind: "yes" | "no" }
  /** Does nothing. What follows came from a function that is called here. */
  | { readonly kind: "called" }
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
  | {
      readonly kind: "call";
      readonly callee: string;
      readonly args: readonly number[];
      readonly take?: Take;
    }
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
  | { readonly kind: "join"; readonly left: Term; readonly right: Term }
  | { readonly kind: "result"; readonly call: Call; readonly place: number };
/** An answer of a call; `answer` tells apart calls that may have many. */
export interface Call {
  readonly callee: string;
  readonly take?: Take;
  readonly args: readonly (Term | null)[];
  readonly answer: "first" | number;
}
export type Claim = { readonly truth: boolean } & (
  | { readonly kind: "integer"; readonly of: Term }
  | { readonly kind: "at most" | "equal"; readonly left: Term; readonly right: Term }
  /** Every item of a tuple satisfies a claim. In it place 0 is the item, and place k + 1 is what place k is outside. */
  | { readonly kind: "each"; readonly of: Term; readonly item: Claim }
  | { readonly kind: "answers"; readonly call: Call }
);
export type Count = "succeeds" | "decides" | "iterates" | "never";
export interface CorePromise {
  readonly inputs: readonly boolean[];
  readonly needs: readonly Claim[];
  readonly count: Count;
  readonly gives: readonly Claim[];
  /** Compared like words in a dictionary; smaller at each recursive call. */
  readonly measure: readonly Term[];
}
/** Relations call each other by name; a program lists the newest first. */
export interface Relation {
  readonly name: string;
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
const takenText = (target: string, take: Take | undefined): string =>
  take === undefined ? target : `(${take === "all" ? "listed" : "headed"} ${target})`;
/** The target that a relation's calls to a name have. */
type Targets = (callee: string) => string;
function goalText(goal: Goal, targets: Targets): string {
  const text = (inner: Goal) => goalText(inner, targets);
  switch (goal.kind) {
    case "yes":
    case "no":
      return goal.kind;
    case "called":
      return "yes";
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
      return `(or ${text(goal.left)} ${text(goal.right)})`;
    case "and": {
      const [first, ...rest] = goal.goals;
      if (first === undefined) return "yes";
      if (rest.length === 0) return text(first);
      return `(and ${text(first)} ${text({ kind: "and", goals: rest })})`;
    }
    case "call":
      return `(use ${takenText(targets(goal.callee), goal.take)} ${list(goal.args.map(String))})`;
    case "if":
      return `(if ${goal.own} ${text(goal.condition)} ${text(goal.thenGoal)} ${text(goal.elseGoal)})`;
    case "once":
      return `(once ${goal.mayFail} ${goal.own} ${text(goal.goal)})`;
    case "all":
      return `(all ${goal.own} ${text(goal.goal)} ${goal.item} ${goal.whole})`;
    case "for":
      return `(for ${goal.own} ${text(goal.condition)} ${text(goal.goal)} ${goal.item} ${goal.whole})`;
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
    case "join":
      return `(join ${termText(term.left)} ${termText(term.right)})`;
    case "arithmetic":
      return `(op ${term.operator} ${termText(term.left)} ${termText(term.right)})`;
    case "result":
      throw new Error("A promise cannot speak of a call.");
  }
}
function queryText(claim: Claim): string {
  switch (claim.kind) {
    case "integer":
      return `(int ${termText(claim.of)})`;
    case "at most":
      return `(le ${termText(claim.left)} ${termText(claim.right)})`;
    case "equal":
      return `(eq ${termText(claim.left)} ${termText(claim.right)})`;
    case "each":
      return `(each ${termText(claim.of)} ${queryText(claim.item)} ${claim.item.truth})`;
    case "answers":
      throw new Error("A promise cannot speak of a call.");
  }
}
const claimText = (claim: Claim): string => `(${queryText(claim)} ${claim.truth})`;
function promiseText(promise: CorePromise): string {
  const { inputs, needs, count, gives, measure } = promise;
  return `(${list(inputs.map(String))} ${list(needs.map(claimText))} ${count} ${list(gives.map(claimText))} ${list(measure.map(termText))})`;
}
/** The names that the relation at `index` can call, as the core's targets. */
function targetsAt(names: readonly string[], index: number): Targets {
  return (callee) => {
    const at = names.indexOf(callee, index);
    if (at < 0) throw new Error(`${names[index]} cannot call ${callee}`);
    return at === index ? "self" : String(at - index - 1);
  };
}
const relationText = ({ promises, body }: Relation, targets: Targets) =>
  `(${list(promises.map(promiseText))} ${goalText(body, targets)})`;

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
/** Reads what the checker says of the calls of the first of these relations. */
class Answers {
  private readonly names: readonly string[];
  constructor(names: readonly string[]) {
    this.names = names;
  }
  private callOf(parts: readonly Tree[]): Call {
    const [first] = parts;
    // (listed f) or (headed f); the translation never nests them.
    const [form, inside] = typeof first === "object" ? first.items : [undefined, first];
    const target = word(inside);
    const callee = this.names[target === "self" ? 0 : Number(target) + 1];
    if (callee === undefined) throw unexpected(target);
    const [, args, which] = parts;
    return {
      callee,
      ...(form === undefined ? {} : { take: form === "listed" ? "all" : "first" }),
      args: items(args).map((arg) => (arg === "none" ? null : this.termOf(arg))),
      answer: which === "first" ? "first" : Number(word(which)),
    };
  }
  private termOf(tree: Tree | undefined): Term {
    const parts = items(tree);
    if (typeof tree === "object" && tree.list)
      return { kind: "tuple", items: parts.map((part) => this.termOf(part)) };
    const [head, first, second, third] = parts;
    switch (head) {
      case "arg":
        return { kind: "place", place: Number(word(first)) };
      case "const":
        return { kind: "constant", value: integerOf(word(first)) };
      case "part":
        return { kind: "part", tuple: this.termOf(first), index: this.termOf(second) };
      case "len":
        return { kind: "length", of: this.termOf(first) };
      case "size":
        return { kind: "size", of: this.termOf(first) };
      case "join":
        return { kind: "join", left: this.termOf(first), right: this.termOf(second) };
      case "op": {
        const operator = word(first);
        if (operator !== "+" && operator !== "-" && operator !== "*") throw unexpected(operator);
        return {
          kind: "arithmetic",
          operator,
          left: this.termOf(second),
          right: this.termOf(third),
        };
      }
      case "res":
        return {
          kind: "result",
          call: this.callOf(parts.slice(1, 4)),
          place: Number(word(parts[4])),
        };
      default:
        throw unexpected(tree ?? "nothing");
    }
  }
  claimOf(tree: Tree): Claim {
    const [query, truthText] = items(tree);
    return this.queryOf(query, truthText === "true");
  }
  private queryOf(query: Tree | undefined, truth: boolean): Claim {
    const [head, ...rest] = items(query);
    switch (head) {
      case "int":
        return { kind: "integer", of: this.termOf(rest[0]), truth };
      case "le":
        return { kind: "at most", left: this.termOf(rest[0]), right: this.termOf(rest[1]), truth };
      case "eq":
        return { kind: "equal", left: this.termOf(rest[0]), right: this.termOf(rest[1]), truth };
      case "each":
        return {
          kind: "each",
          of: this.termOf(rest[0]),
          item: this.queryOf(rest[1], rest[2] === "true"),
          truth,
        };
      case "has":
        return { kind: "answers", call: this.callOf(rest), truth };
      default:
        throw unexpected(query ?? "nothing");
    }
  }
}
function reasonOf(text: string): Reason {
  const found = reasons.find((reason) => reason === text);
  if (found === undefined) throw new Error(`The checker said: ${text}`);
  return found;
}

/** Answers so far. A search asks the same thing again with other guesses. */
const known = new Map<string, Tree>();
const mostKnown = 5_000;
class GaveUp extends Error {}
let questionsLeft = Infinity;
/**
 * Stop a search after so many questions, and give null. Questions are counted
 * rather than time, so that every machine gives up at the same point.
 */
export function within<Result>(questions: number, search: () => Result): Result | null {
  const before = questionsLeft;
  questionsLeft = questions;
  try {
    return search();
  } catch (error) {
    if (error instanceof GaveUp) return null;
    throw error;
  } finally {
    questionsLeft = before;
  }
}
function ask(request: string): Tree {
  if (questionsLeft-- <= 0) throw new GaveUp();
  const before = known.get(request);
  if (before !== undefined) return before;
  const text = checker.answer(request);
  if (text.startsWith("error:")) throw new Error(`The checker said: ${text}`);
  const answer = parseTree(text);
  if (known.size >= mostKnown) known.clear();
  known.set(request, answer);
  return answer;
}

/** Why a promise cannot be kept, and the latest fact first of a case where. */
export interface Complaint {
  readonly reason: Reason;
  readonly world: readonly Claim[];
}
/**
 * Ask the proved checker whether a relation keeps a promise, if the calls in
 * its body keep theirs. `library` is what it can call, newest first.
 */
export function complaint(
  library: readonly Relation[],
  relation: Relation,
  promise: CorePromise,
): Complaint | null {
  const names = [relation.name, ...library.map(({ name }) => name)];
  const promises = list(library.map((each) => list(each.promises.map(promiseText))));
  const own = relationText(relation, targetsAt(names, 0));
  const said = ask(`(check ${promises} ${own} ${promiseText(promise)})`);
  if (said === "ok") return null;
  const [reason, world] = items(said);
  const answers = new Answers(names);
  return {
    reason: reasonOf(word(reason)),
    world: items(world).map((claim) => answers.claimOf(claim)),
  };
}
/**
 * The claims that seem true after every run that ends, or, given a callee, at
 * every call of it. Nothing is proved about this: it is a source of guesses.
 */
export function plausible(
  library: readonly Relation[],
  relation: Relation,
  promise: CorePromise,
  claims: readonly Claim[],
  callee?: string,
): readonly Claim[] {
  const names = [relation.name, ...library.map(({ name }) => name)];
  const promises = list(library.map((each) => list(each.promises.map(promiseText))));
  const own = relationText(relation, targetsAt(names, 0));
  const asked = `${promises} ${own} ${promiseText(promise)}`;
  const texts = list(claims.map(claimText));
  const said =
    callee === undefined
      ? ask(`(after ${asked} ${texts})`)
      : ask(`(at ${asked} ${targetsAt(names, 0)(callee)} ${texts})`);
  const truths = items(said);
  return claims.filter((_, at) => truths[at] === "true");
}
/** The check that the theorem is about, on a whole program, newest first. */
export function approveAll(code: readonly Relation[]): boolean {
  const names = code.map(({ name }) => name);
  const texts = code.map((relation, at) => relationText(relation, targetsAt(names, at)));
  return ask(`(approve ${list(texts)})`) === "true";
}
/** Run the first relation; a string says why the run stops. */
export function run(
  budget: number,
  code: readonly Relation[],
  args: Row,
): { readonly rows: readonly Row[] } | { readonly stopped: Reason } {
  const value = (each: Value): string =>
    typeof each === "bigint" ? integerText(each) : list(each.map(value));
  const row = list(args.map((arg) => (arg === null ? "none" : value(arg))));
  const names = code.map(({ name }) => name);
  const goals = code.map(({ body }, at) => goalText(body, targetsAt(names, at)));
  const said = ask(`(run ${budget} ${list(goals)} ${row})`);
  if (typeof said === "string") return { stopped: reasonOf(said) };
  return {
    rows: said.items.map((each) =>
      items(each).map((cell) => (cell === "none" ? null : valueOf(cell))),
    ),
  };
}
