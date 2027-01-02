// The language of experiments/checked-core/worlds, and calls to its proved
// checker and evaluator. A program there is a list of relations over
// numbered places: the arguments, then the result, then local variables.
import type { SourceRange } from "../../src/source.ts";
import type { Layout } from "./groups.ts";
import type { Memory } from "./memory.ts";
import loadQuick from "./quick.cjs";
import loadChecker from "./worlds.cjs";

export type Operator = "+" | "-" | "*";
/**
 * What a call takes of the callee's answers, when not each of them in turn:
 * the tuple of all results, or the first answer. With `each`, that argument is
 * a tuple, and the call has one answer if the callee has one for every item.
 */
export type Take = "all" | "first" | { readonly each: number };
/**
 * What a goal was translated from, for messages: the calls that lead to it,
 * each in the body of the one before, and then the expression itself.
 */
export type Origin = readonly SourceRange[];
export type Goal = { readonly origin?: Origin } & Step;
type Step =
  | { readonly kind: "yes" | "no" }
  /** Does nothing. What follows came from a function that is called here. */
  | { readonly kind: "called" }
  | { readonly kind: "same"; readonly left: number; readonly right: number }
  | { readonly kind: "literal"; readonly place: number; readonly value: bigint }
  | { readonly kind: "letter"; readonly place: number; readonly letter: Letter }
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
  /** Whether it is an integer, or a character. */
  | { readonly kind: "number" | "character"; readonly place: number }
  | {
      readonly kind: "item";
      readonly tuple: number;
      readonly index: number;
      readonly result: number;
    }
  /** The result is `all { i: int; i > 0; tuple[i] }`: all items but the first. */
  | { readonly kind: "tail"; readonly tuple: number; readonly result: number }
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
      /** Nobody wrote this `if`: it is how a test such as `tuple` is put. */
      readonly isTest?: true;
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
  | { readonly kind: "letter"; readonly letter: Letter }
  | { readonly kind: "tuple"; readonly items: readonly Term[] }
  | { readonly kind: "part"; readonly tuple: Term; readonly index: Term }
  /** The rest is a tuple without its first item. */
  | { readonly kind: "length" | "size" | "rest"; readonly of: Term }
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
export type Claim = { readonly truth: boolean } &
  /** What is neither is a tuple: see `tuple` in claims.ts. */
  (
    | { readonly kind: "integer" | "character"; readonly of: Term }
    | { readonly kind: "at most" | "equal"; readonly left: Term; readonly right: Term }
    /** Every item of a tuple satisfies a claim. In it place 0 is the item, and place k + 1 is what place k is outside. */
    | { readonly kind: "each"; readonly of: Term; readonly item: Claim }
    | { readonly kind: "answers"; readonly call: Call }
    /** The program's own function `by`, used as a type, has an answer for these. */
    | { readonly kind: "accepted"; readonly by: string; readonly args: readonly Term[] }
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
  /** The functions and loops in it, if claims may speak of what they accept. */
  readonly tests?: ReadonlyMap<string, Layout>;
  /** How deep inside a value claims about types are looked into. */
  readonly depth?: number;
  /**
   * How far from known values the arguments of a call may be for the body of the callee to be
   * looked into, where its promises don't say enough. 0 is not at all.
   */
  readonly callsDepth?: number;
}
/** A character, as the one code point that it is. */
export interface Letter {
  readonly letter: string;
}
export const isLetter = (value: Value): value is Letter =>
  typeof value === "object" && "letter" in value;
/** The items of a tuple. Any other value has none. */
export const itemsOf = (value: Value): readonly Value[] =>
  typeof value === "bigint" || isLetter(value) ? [] : value;
export type Value = bigint | Letter | readonly Value[];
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
const letterText = ({ letter }: Letter): string => integerText(BigInt(letter.codePointAt(0) ?? 0));
function takenText(target: string, take: Take | undefined): string {
  if (take === undefined) return target;
  if (typeof take === "object") return `(everywhere ${take.each} ${target})`;
  return `(${take === "all" ? "listed" : "headed"} ${target})`;
}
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
    case "letter":
      return `(spell ${goal.place} ${letterText(goal.letter)})`;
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
    case "character":
      return `(lettered ${goal.place})`;
    case "item":
      return `(item ${goal.tuple} ${goal.index} ${goal.result})`;
    case "tail":
      return `(tail ${goal.tuple} ${goal.result})`;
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
    case "letter":
      return `(letter ${letterText(term.letter)})`;
    case "tuple":
      return list(term.items.map(termText));
    case "part":
      return `(part ${termText(term.tuple)} ${termText(term.index)})`;
    case "length":
      return `(len ${termText(term.of)})`;
    case "size":
      return `(size ${termText(term.of)})`;
    case "rest":
      return `(rest ${termText(term.of)})`;
    case "join":
      return `(join ${termText(term.left)} ${termText(term.right)})`;
    case "arithmetic":
      return `(op ${term.operator} ${termText(term.left)} ${termText(term.right)})`;
    case "result":
      throw new Error("A promise cannot speak of a call.");
  }
}
/** Finds the relation of a function that is used as a type, by its number. */
type Types = (name: string) => { readonly number: number; readonly layout: Layout };
/** A function in a relation with a tag is meant by that tag. */
function acceptedText(by: string, args: readonly Term[], types: Types): string {
  const { number, layout } = types(by);
  const { tag, inputs, width } = layout;
  const integer = (value: number): Term => ({ kind: "constant", value: BigInt(value) });
  const unused = Array.from({ length: width - inputs }, () => integer(0));
  const all = tag === null ? args : [integer(tag), ...args, ...unused];
  return `(is ${number} ${list(all.map(termText))})`;
}
function queryText(claim: Claim, types: Types): string {
  switch (claim.kind) {
    case "integer":
      return `(int ${termText(claim.of)})`;
    case "character":
      return `(char ${termText(claim.of)})`;
    case "at most":
      return `(le ${termText(claim.left)} ${termText(claim.right)})`;
    case "equal":
      return `(eq ${termText(claim.left)} ${termText(claim.right)})`;
    case "each":
      return `(each ${termText(claim.of)} ${queryText(claim.item, types)} ${claim.item.truth})`;
    case "accepted":
      return acceptedText(claim.by, claim.args, types);
    case "answers":
      throw new Error("A promise cannot speak of a call.");
  }
}
const claimText = (claim: Claim, types: Types): string =>
  `(${queryText(claim, types)} ${claim.truth})`;
function promiseText(promise: CorePromise, types: Types): string {
  const { inputs, needs, count, gives, measure } = promise;
  const claims = (all: readonly Claim[]) => list(all.map((claim) => claimText(claim, types)));
  return `(${list(inputs.map(String))} ${claims(needs)} ${count} ${claims(gives)} ${list(measure.map(termText))})`;
}
/** The names that the relation at `index` can call, as the core's targets. */
function targetsAt(names: readonly string[], index: number): Targets {
  return (callee) => {
    const at = names.indexOf(callee, index);
    if (at < 0) throw new Error(`${names[index]} cannot call ${callee}`);
    return at === index ? "self" : String(at - index - 1);
  };
}
/** Types are numbered from the oldest relation, so later ones change nothing. */
const typesIn =
  (code: readonly Relation[]): Types =>
  (name) => {
    for (const [at, { tests }] of code.entries()) {
      const layout = tests?.get(name);
      if (layout !== undefined) return { number: code.length - 1 - at, layout };
    }
    throw new Error(`${name} is not proved to be a type.`);
  };
/** The relation at `index`. Only the first one, types, and calls if it says so, are looked into. */
function relationText(code: readonly Relation[], index: number, whole = false): string {
  const relation = code[index];
  if (relation === undefined) throw new Error("No such relation.");
  const { promises, body, tests, depth = 1, callsDepth = 0 } = relation;
  const types = typesIn(code);
  const isType = tests !== undefined;
  const targets = targetsAt(
    code.map(({ name }) => name),
    index,
  );
  const goal = whole || isType || index === 0 ? goalText(body, targets) : "no";
  const texts = list(promises.map((promise) => promiseText(promise, types)));
  return `(${texts} ${goal} ${isType} ${depth} ${callsDepth})`;
}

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
const treeText = (tree: Tree | undefined): string => {
  if (typeof tree === "string") return tree;
  const inner = items(tree).map(treeText).join(" ");
  return tree?.list === true ? `[${inner}]` : `(${inner})`;
};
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
const letterOf = (text: string): Letter => ({
  letter: String.fromCodePoint(Number(integerOf(text))),
});
function valueOf(tree: Tree): Value {
  if (typeof tree === "string") return integerOf(tree);
  return tree.list ? tree.items.map(valueOf) : letterOf(word(tree.items[1]));
}
/** Reads what the checker says of the first of these relations. */
class Answers {
  private readonly code: readonly Relation[];
  constructor(code: readonly Relation[]) {
    this.code = code;
  }
  private callOf(parts: readonly Tree[]): Call {
    const [first] = parts;
    // (listed f), (headed f) or (everywhere n f); the translation never nests them.
    const [form, ...rest] = typeof first === "object" ? first.items : [];
    const target = word(typeof first === "object" ? rest.at(-1) : first);
    const takes = new Map<Tree | undefined, Take>([
      ["listed", "all"],
      ["headed", "first"],
      ["everywhere", { each: Number(rest[0]) }],
    ]);
    const take = takes.get(form);
    const callee = this.code[target === "self" ? 0 : Number(target) + 1]?.name;
    if (callee === undefined) throw unexpected(target);
    const [, args, which] = parts;
    return {
      callee,
      ...(take === undefined ? {} : { take }),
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
      case "letter":
        return { kind: "letter", letter: letterOf(word(first)) };
      case "part":
        return { kind: "part", tuple: this.termOf(first), index: this.termOf(second) };
      case "len":
        return { kind: "length", of: this.termOf(first) };
      case "size":
        return { kind: "size", of: this.termOf(first) };
      case "rest":
        return { kind: "rest", of: this.termOf(first) };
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
      case "char":
        return { kind: "character", of: this.termOf(rest[0]), truth };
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
      case "is": {
        const relation = this.code[this.code.length - 1 - Number(word(rest[0]))];
        if (relation === undefined) throw unexpected(query ?? "nothing");
        const args = items(rest[1]).map((arg) => this.termOf(arg));
        const [tag] = args;
        for (const [by, layout] of relation.tests ?? [])
          if (tag?.kind === "constant" && tag.value === BigInt(layout.tag ?? -1))
            return { kind: "accepted", by, args: args.slice(1, layout.inputs + 1), truth };
        return { kind: "accepted", by: relation.name, args, truth };
      }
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

/**
 * The two versions of the checker, and whether programs have characters. Most have none, and then no
 * value is one: each then is an integer or a tuple, and there is less to ask. Both are proved.
 */
const loaded = <Checker>(load: (letters: boolean) => Checker): ((letters: boolean) => Checker) => {
  const checkers = new Map<boolean, Checker>();
  return (letters) => {
    const checker = checkers.get(letters) ?? load(letters);
    checkers.set(letters, checker);
    return checker;
  };
};
const quick = loaded((letters) => {
  const checker = loadQuick(letters);
  checker.stopWhen(() => casesLeft-- <= 0 || isTimeOver());
  return checker;
});
const proved = loaded(loadChecker);
let withLetters = false;
export const hasLetters = (): boolean => withLetters;
/** Say whether the program that is asked about from now on has characters. */
export function useLetters(areThere: boolean): void {
  withLetters = areThere;
}
/** The same text is another question where there are characters. */
const keyOf = (request: string): string => (withLetters ? `with letters ${request}` : request);

/** Answers so far. A search asks the same thing again with other guesses. */
const known = new Map<string, Tree>();
const mostKnown = 5_000;
let memory: Memory | undefined;
/** Use the answers of earlier runs, and keep those that took long to find. */
export function rememberIn(earlier: Memory): void {
  memory = earlier;
}
/** Ask everything again. An earlier answer may come from a file that was changed. */
export function forgetAnswers(): void {
  memory?.forget();
  known.clear();
}
/** What is found faster than this, in milliseconds, isn't worth a line in the memory. */
const isQuick = 5;
class GaveUp extends Error {}
/** What the checker may say when it stops for a reason of its own, and what to call it. */
const checkerStops: ReadonlyMap<string, string> = new Map([
  ["error: stack overflow", "the checker ran out of stack"],
  // The fast version is exact only up to 2^53.
  ["error: a number is too large", "a number is too large for the search"],
]);
function giveUpIfStopped(said: string): void {
  const why = checkerStops.get(said);
  if (why !== undefined) throw new GaveUp(why);
}
const outOfTime = "error: out of time";
let questionsLeft = Infinity;
let searchEnds = Infinity;
/** Ask nothing new after so many seconds. What is found by then can still be approved. */
export function limitSearch(seconds: number): void {
  searchEnds = Date.now() + seconds * 1_000;
}
let wasStopped = false;
/** Whether something was left out because of that limit. */
export const isSearchStopped = (): boolean => wasStopped;
/** Whether the time for all of the search is over. */
export const isTimeOver = (): boolean => Date.now() > searchEnds;
/**
 * A check that looks into calls has no end of cases to look at, and what it was going to find it
 * finds early. Without this limit each function that can't be proved takes all of the time.
 */
const mostWithCalls = 3_000;
let limitWithCalls = mostWithCalls;
/** Search with checks that look into calls stopped after this many cases. */
export function withFewCases<Result>(cases: number, search: () => Result): Result {
  const before = limitWithCalls;
  limitWithCalls = Math.min(cases, mostWithCalls);
  try {
    return search();
  } finally {
    limitWithCalls = before;
  }
}
/** How many cases one check may look at, and how many are left of these. */
let mostCases = Infinity;
let mostListed = Infinity;
let casesLeft = Infinity;
let wasCut = false;
/**
 * First search with little patience: a check with more cases than this is refused, so that
 * another way is tried, which may need far fewer. With all of them it may take minutes.
 *
 * In `all { c: person; parentOf[c] = p; c }` each of eight persons is in the result or isn't,
 * which makes 256 results. Of more persons than `listed` only what is so of every answer is said.
 */
export function lookAtMost(cases: number, listed = Infinity): void {
  mostCases = cases;
  mostListed = listed;
  wasCut = false;
}
/** Whether to go through all the lists that so many choices can make. */
export function isListed(choices: number): boolean {
  if (choices <= mostListed) return true;
  wasCut = true;
  return false;
}
/**
 * Whether to look into calls: not at first. What is found that way comes with fewer facts, and
 * what calls the function may need these, so every other way comes before.
 */
export function isLookedInto(): boolean {
  if (mostCases >= mostWithCalls) return true;
  wasCut = true;
  return false;
}
/** Whether something was left out only because of that limit since it was set. */
export const wasAnyCut = (): boolean => wasCut;
/** Search with a part of the time that is left, so that one slow function leaves some for others. */
export function withinShare<Result>(share: number, search: () => Result): Result {
  const before = searchEnds;
  searchEnds = Date.now() + (searchEnds - Date.now()) * share;
  try {
    return search();
  } finally {
    searchEnds = before;
  }
}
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
/**
 * Ask the fast version of the checker, which counts with machine integers. What
 * it proves is only taken as proved after `approveAll`, which asks the other.
 */
function ask(request: string, patience?: { readonly most: number }): Tree {
  if (questionsLeft-- <= 0) throw new GaveUp();
  const key = keyOf(request);
  const before = known.get(key);
  if (before !== undefined) return before;
  casesLeft = patience === undefined ? Infinity : Math.min(patience.most, mostCases);
  const allowed = casesLeft;
  const cut = (): Tree => {
    // More patience helps only if that was the limit.
    if (patience !== undefined && mostCases < patience.most) wasCut = true;
    return "cut";
  };
  const remembered = memory?.recall(key);
  const wasCutAt = remembered?.startsWith(cutAt) ? Number(remembered.slice(cutAt.length)) : 0;
  if (wasCutAt >= allowed) return cut();
  const isKnown = remembered !== undefined && wasCutAt === 0;
  const started = Date.now();
  const text = isKnown ? remembered : isTimeOver() ? outOfTime : quick(withLetters).answer(request);
  const isSlow = !isKnown && Date.now() - started >= isQuick;
  if (text === outOfTime) {
    if (casesLeft < 0 && !isTimeOver()) {
      if (isSlow) memory?.keep(key, `${cutAt}${allowed}`);
      return cut();
    }
    wasStopped = true;
    throw new GaveUp();
  }
  // A search that goes too deep has no answer, like one that takes too long.
  giveUpIfStopped(text);
  if (text.startsWith("error:")) throw new Error(`The checker said: ${text}`);
  if (isSlow) memory?.keep(key, text);
  const answer = parseTree(text);
  if (known.size >= mostKnown) known.clear();
  known.set(key, answer);
  return answer;
}
/** How the memory writes that an answer wasn't found after so many cases. */
const cutAt = "cut at ";

/**
 * The relations that a question is about: those that are reached from the first one. So a change
 * elsewhere in the program leaves the question the same.
 */
function reachedFrom(
  code: readonly Relation[],
  promise: CorePromise,
  claims: readonly Claim[] = [],
): readonly Relation[] {
  const names = code.map(({ name }) => name);
  const looksInside = (code[0]?.callsDepth ?? 0) > 0;
  const reached = new Set([0]);
  const addTypes = (some: readonly Claim[]): void => {
    for (const claim of some) {
      if (claim.kind === "each") addTypes([claim.item]);
      if (claim.kind === "accepted")
        reached.add(code.findIndex((each) => each.tests?.has(claim.by)));
    }
  };
  addTypes([...promise.needs, ...promise.gives, ...claims]);
  // A set that grows while it is gone through gives the new ones too.
  for (const at of reached) {
    const relation = code[at];
    if (relation === undefined) continue;
    for (const { needs, gives } of relation.promises) addTypes([...needs, ...gives]);
    const isBodyAsked = at === 0 || relation.tests !== undefined || looksInside;
    if (isBodyAsked)
      for (const name of calleesOf(relation.body)) reached.add(names.indexOf(name, at));
  }
  return code.filter((_, at) => reached.has(at));
}
const calleesOf = (goal: Goal): readonly string[] =>
  goal.kind === "call" ? [goal.callee] : innerGoals(goal).flatMap(calleesOf);
const innerGoals = (goal: Goal): readonly Goal[] =>
  goal.kind === "and" ? goal.goals : partsOf(goal);

/** What the first relation can call, then the relation itself. */
const questionText = (code: readonly Relation[]): string => {
  const looksInside = (code[0]?.callsDepth ?? 0) > 0;
  const library = code.slice(1).map((_, at) => relationText(code, at + 1, looksInside));
  return `${list(library)} ${relationText(code, 0)}`;
};
/** Why a promise cannot be kept, and the latest fact first of a case where. */
export interface Complaint {
  readonly reason: Reason;
  readonly world: readonly Claim[];
  /** The world as the checker wrote it. */
  readonly text: string;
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
  const code = reachedFrom([relation, ...library], promise);
  const said = ask(`(check ${questionText(code)} ${promiseText(promise, typesIn(code))})`, {
    most: (relation.callsDepth ?? 0) > 0 ? limitWithCalls : Infinity,
  });
  if (said === "ok") return null;
  if (said === "cut") return { reason: "TooDeep", world: [], text: "" };
  const [reason, world] = items(said);
  const answers = new Answers(code);
  return {
    reason: reasonOf(word(reason)),
    world: items(world).map((claim) => answers.claimOf(claim)),
    text: treeText(world),
  };
}
export interface Blamed {
  readonly goal: Goal;
  readonly origin: Origin;
}
/** The first step of the relation's body that is to blame, if one can be told. */
export function blamedGoal(
  all: readonly Relation[],
  promise: CorePromise,
  { reason, text }: Complaint,
): Blamed | null {
  // The text of the world speaks of relations by where they are among these.
  const code = reachedFrom(all, promise);
  const [relation] = code;
  if (relation === undefined || !blamesStep.has(reason)) return null;
  const said = ask(
    `(where ${questionText(code)} ${promiseText(promise, typesIn(code))} ${text} ${reason})`,
  );
  if (said === "none") return null;
  let goal = relation.body;
  let origin = goal.origin ?? [];
  for (const step of items(said)) {
    goal = partsOf(goal)[Number(word(step))] ?? goal;
    origin = goal.origin ?? origin;
  }
  return { goal, origin };
}
/** These are about a step, and the others about the whole body or the search. */
const blamesStep: ReadonlySet<Reason> = new Set([
  "Waiting",
  "NotAnInteger",
  "NotATuple",
  "OuterUnknown",
  "WrongCount",
  "NoDirection",
  "NotSmaller",
  "ManyAnswers",
  "BrokenEffect",
]);
/** The parts of a goal, in the order in which `goalText` writes them. */
function partsOf(goal: Goal): readonly Goal[] {
  switch (goal.kind) {
    case "and": {
      const [first, ...rest] = goal.goals;
      if (first === undefined) return [];
      return rest.length === 0 ? partsOf(first) : [first, { kind: "and", goals: rest }];
    }
    case "or":
      return [goal.left, goal.right];
    case "if":
      return [goal.condition, goal.thenGoal, goal.elseGoal];
    case "once":
    case "all":
      return [goal.goal];
    case "for":
      return [goal.condition, goal.goal];
    default:
      return [];
  }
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
  const code = reachedFrom([relation, ...library], promise, claims);
  const types = typesIn(code);
  const asked = `${questionText(code)} ${promiseText(promise, types)}`;
  const texts = list(claims.map((claim) => claimText(claim, types)));
  const names = code.map(({ name }) => name);
  const said =
    callee === undefined
      ? ask(`(after ${asked} ${texts})`)
      : ask(`(at ${asked} ${targetsAt(names, 0)(callee)} ${texts})`);
  const truths = items(said);
  return claims.filter((_, at) => truths[at] === "true");
}
/**
 * The check that the theorem is about, on a whole program, newest first. A program is approved
 * if each relation is approved after those that it can call: `approve_step` in Approved.v.
 * Those that are `assumed` are not asked about, so that is then no proof about a whole program.
 */
export function approveAll(
  code: readonly Relation[],
  assumed: ReadonlySet<string> = new Set(),
): boolean {
  const texts = code.map((_, at) => relationText(code, at, true));
  // A relation speaks of others only by how far before it they are, and of types by their place
  // from the oldest. So the same text after the same rest always means the same.
  for (const at of [...texts.keys()].reverse()) {
    if (assumed.has(code[at]?.name ?? "")) continue;
    const rest = list(texts.slice(at + 1));
    const whole = list(texts.slice(at));
    if (approvedCode.has(keyOf(whole))) continue;
    const said = proved(withLetters).answer(`(approve ${texts[at] ?? ""} ${rest})`);
    giveUpIfStopped(said);
    if (said !== "true") return false;
    approvedCode.add(keyOf(whole));
  }
  return true;
}
const approvedCode = new Set<string>();
/** Run the first relation; a string says why the run stops. */
export function run(
  budget: number,
  code: readonly Relation[],
  args: Row,
): { readonly rows: readonly Row[] } | { readonly stopped: Reason } {
  const value = (each: Value): string => {
    if (typeof each === "bigint") return integerText(each);
    return isLetter(each) ? `(letter ${letterText(each)})` : list(each.map(value));
  };
  const row = list(args.map((arg) => (arg === null ? "none" : value(arg))));
  const names = code.map(({ name }) => name);
  const goals = code.map(({ body }, at) => goalText(body, targetsAt(names, at)));
  const said = within(1, () => ask(`(run ${budget} ${list(goals)} ${row})`));
  if (said === null) return { stopped: "TooDeep" };
  if (typeof said === "string") return { stopped: reasonOf(said) };
  return {
    rows: said.items.map((each) =>
      items(each).map((cell) => (cell === "none" ? null : valueOf(cell))),
    ),
  };
}
