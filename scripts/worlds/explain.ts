// Say in words what was proved of a program, or why something was not.
//
// A refusal alone does not say that the program is wrong: the checker may just
// fail to see that it is right. So a refused function is run on small
// arguments, and a call that goes wrong is shown if there is one.
import {
  character,
  constant,
  each,
  equal,
  integer,
  length,
  moveClaim,
  part,
  place,
  same,
  upTo,
  aTuple,
} from "./claims.ts";
import {
  acceptedIn,
  coreRun,
  holds,
  isGivenUp,
  machineRun,
  needsTheRest,
  nestedTooDeep,
  canTell,
  mayBeRejected,
  rowsFrom,
  samplesForEach,
  timeOfProgram,
  valueText,
} from "./compare.ts";
import type { Run } from "./compare.ts";
import {
  blamedGoal,
  complaint,
  hasLetters,
  isLetter,
  isTimeOver,
  within,
  withinShare,
} from "./core.ts";
import type { SourceRange } from "../../src/source.ts";
import type { Claim, CorePromise, Count, Origin, Reason, Relation, Term, Value } from "./core.ts";
import { fromLayout, inputCount, isMeant, toLayout } from "./groups.ts";
import type { Layout } from "./groups.ts";
import { argumentNames, askedFor } from "./meaning.ts";
import { partsOfRefused } from "./parts.ts";
import { impossible, tooLong, unprovedCallee } from "./prove.ts";
import type { Conditions, Definition } from "./meaning.ts";
import type { Case, Proof, Refusal } from "./prove.ts";
import { givesFunction, mainName } from "./translate.ts";
import { loopOf } from "./vars.ts";
import { changed, numbersNear, randomFrom, smaller } from "./variants.ts";

type Names = readonly string[];
/** The source name of each argument, then the result. */
function namesOf({ lambda, backwards, special }: Definition): Names {
  const args = argumentNames(lambda);
  const names = args.map((name, at) => {
    const written = name?.replace(/('\d*)+$/, "") ?? "";
    if (written !== "" && !written.startsWith("'")) return written;
    return args.length === 1 ? "the argument" : `argument ${at + 1}`;
  });
  const extra = Array.from({ length: special?.captured ?? 0 }, (_, at) => `outer value ${at + 1}`);
  if (backwards === undefined) return [...names, ...extra, "the result"];
  const all = [...names, "the result"];
  const side = (known: boolean) => all.filter((_, at) => backwards.known[at] === known);
  const [only, ...more] = side(false);
  const unknown = more.length === 0 ? (only ?? "") : `(${[only, ...more].join(", ")})`;
  return [...side(true), unknown];
}

function termText(term: Term, names: Names): string {
  const text = (inner: Term) => termText(inner, names);
  switch (term.kind) {
    case "place":
      return names[term.place] ?? "a value";
    case "constant":
      return String(term.value);
    case "letter":
      return valueText(term.letter);
    case "tuple":
      return `(${term.items.map(text).join(", ")}${term.items.length === 1 ? "," : ""})`;
    case "part":
      return `${text(term.tuple)}[${text(term.index)}]`;
    case "length":
      return `length of ${text(term.of)}`;
    case "size":
      return `size of ${text(term.of)}`;
    case "rest":
      return `the rest of ${text(term.of)} after its first item`;
    case "arithmetic":
      if (term.operator === "+" && term.left.kind === "constant" && term.left.value === 0n)
        return text(term.right);
      return `(${text(term.left)} ${term.operator} ${text(term.right)})`;
    case "join":
      return `(${text(term.left)} + ${text(term.right)})`;
    case "result": {
      const args = term.call.args.flatMap((arg) => (arg === null ? [] : [text(arg)]));
      return `${term.call.callee}(${args.join(", ")})`;
    }
  }
}
/** The innermost claim, about the items of items. */
const leafOf = (claim: Claim): Claim => (claim.kind === "each" ? leafOf(claim.item) : claim);
const withLeaf = (claim: Claim, leaf: Claim): Claim =>
  claim.kind === "each" ? { ...claim, item: withLeaf(claim.item, leaf) } : leaf;
/**
 * A claim as a text, or none if the others say it. Where there are characters, a tuple is what is no
 * integer and no character. That is two claims, and one text.
 */
function claimTextAmong(claims: Conditions, claim: Claim, names: Names): readonly string[] {
  const text = claimText(claim, names);
  const leaf = leafOf(claim);
  const isNoKind = (leaf.kind === "integer" || leaf.kind === "character") && !leaf.truth;
  if (!hasLetters() || !isNoKind) return [text];
  const isSaid = (each: Claim): boolean =>
    claims.some((other) => same(other, withLeaf(claim, each)));
  const { of } = leaf;
  if (isSaid(integer(of)) || isSaid(character(of))) return [];
  if (leaf.kind === "character") return isSaid(integer(of, false)) ? [] : [text];
  return [isSaid(character(of, false)) ? text : text.replace(/a tuple$/, "no integer")];
}
const claimTexts = (claims: Conditions, names: Names): readonly string[] =>
  claims.flatMap((claim) => claimTextAmong(claims, claim, names));
function claimText(claim: Claim, names: Names): string {
  const text = (term: Term) => termText(term, names);
  const { truth } = claim;
  switch (claim.kind) {
    case "integer":
      return `${text(claim.of)} is ${truth ? "an integer" : "a tuple"}`;
    case "character":
      return `${text(claim.of)} is ${truth ? "a" : "no"} character`;
    case "at most":
      return `${text(claim.left)} ${truth ? "<=" : ">"} ${text(claim.right)}`;
    case "equal":
      return `${text(claim.left)} ${truth ? "=" : "is not"} ${text(claim.right)}`;
    case "each": {
      const item = claimText(claim.item, ["the item", ...names]);
      const of = text(claim.of);
      return truth ? `for each item of ${of}, ${item}` : `not for each item of ${of}, ${item}`;
    }
    case "accepted": {
      // The names in `same<k, xs>` are those of the type itself, so its values need saying.
      const [of, ...outer] = claim.args.map(text);
      const values = outer.length === 0 ? "" : `, where its own values are ${outer.join(", ")}`;
      return `${claim.by} ${truth ? "accepts" : "does not accept"} ${of}${values}`;
    }
    case "answers":
      return `${claim.call.callee} ${truth ? "gives an answer" : "gives no answer"}`;
  }
}

const counts: Readonly<Record<Count, string>> = {
  succeeds: "one answer",
  decides: "at most one answer",
  iterates: "any number of answers",
  never: "no answer",
};
/** What is wrong at a step, or in a function if no step can be told. */
const reasons: Readonly<Record<Reason, string>> = {
  Waiting: "a step may wait for a value that never comes",
  NotAnInteger: "something used as a number may be none",
  NotATuple: "something used as a tuple may be a number",
  OuterUnknown: "a condition or a loop may have to find the value of an outer name",
  WrongCount: "a part that has to give one answer may give none, or several",
  NoDirection:
    "the function that is called may not accept what it is given here, as far as is known",
  NotSmaller: "nothing was found that gets smaller at every recursive call",
  ManyAnswers: "a part may give several answers where one is expected",
  BrokenEffect: "the number of answers may differ from what is declared",
  BrokenRange: "the result may be outside its declared range",
  BadName: "a call of an unknown function",
  TooDeep: "there are too many cases to check",
};

/** What goes wrong in a run, or null. */
function wrongIn(run: Run, count: Count): string | null {
  if ("stopped" in run) return "gets stuck";
  const found = run.answers.length;
  if (count === "iterates" || (count === "decides" && found <= 1)) return null;
  if (count === "succeeds" && found === 1) return null;
  return found === 0 ? "gives no answer" : `gives ${found} answers`;
}
/** How a call of a function that is not proved comes out. */
export interface Finding {
  readonly args: readonly Value[];
  /** Whether it is wrong. Otherwise it did not end in the steps it was given. */
  readonly wrong: boolean;
  /** Whether it ended, with the wrong number of answers. */
  readonly isMiscounted: boolean;
  readonly text: string;
}
interface Search {
  /** Relations whose types the arguments may have to be accepted by. */
  readonly code?: readonly Relation[];
  /** Where the function is in the first of them, which also runs it faster. */
  readonly layout?: Layout | undefined;
  readonly most?: number;
  readonly steps?: number;
  readonly total?: number;
  /** How many times to change arguments that did not go wrong. */
  readonly changes?: number;
  /** The case that the checker could not deal with. A call that goes wrong is likely to be in it. */
  readonly near?: Conditions;
}
/**
 * Look for a call that goes wrong although its arguments are accepted. If
 * there is none, one that does not end may be the reason. `steps` is for each
 * call, and `total` for all of them.
 */
export function findCall(
  source: string,
  definition: Definition,
  {
    code = [],
    layout,
    most = 200,
    steps = 10_000,
    total = 200_000,
    changes = 4_000,
    near = [],
  }: Search = {},
): { readonly finding: Finding | null; readonly tried: number } {
  const { name, count, arity, assumed, backwards, special } = definition;
  // Nobody wrote the function for a loop that sets a var, so no call of it is anybody's mistake.
  if (assumed.length > 0 || special !== undefined || loopOf(name) !== null)
    return { finding: null, tried: 0 };
  const callText = (args: readonly Value[], what: string): string => {
    if (name === mainName) return `it ${what}`;
    const given = args.map(valueText).join(", ");
    return backwards === undefined
      ? `${name}[${given}] ${what}`
      : `${backwards.of}, run backwards from ${given}, ${what}`;
  };
  let endless: Finding | null = null;
  let endlessRuns = 0;
  let left = total;
  let patience = mostPatience;
  const isOver = () => left <= 0 || endlessRuns >= 3;
  /** A type may take longer than its function: `where days_before(y, m) + n <= 365` counts months. */
  const isRejected = (args: readonly Value[]): boolean => {
    if (!mayBeRejected(source, definition, args)) return false;
    if (patience <= 0) return true;
    patience--;
    return mayBeRejected(source, definition, args, stepsOfProgram, timeOfProgram);
  };
  /** Run a call. The result is null if nothing is wrong with it. */
  const wrongCall = (args: readonly Value[]): Finding | null => {
    let run = machineRun(source, definition, args, steps);
    left -= run.steps;
    // A call that goes wrong in the core language, which is faster, may take its time here.
    if (isGivenUp(run) && patience > 0 && layout !== undefined && mayBeWrong(args)) {
      patience--;
      run = machineRun(source, definition, args, stepsOfProgram, timeOfProgram);
    }
    if ("stopped" in run && isGivenUp(run)) {
      endlessRuns++;
      const what =
        run.stopped === nestedTooDeep
          ? "nests deeper than the Machine can go"
          : run.stopped === needsTheRest
            ? "can't be run without the rest of the program"
            : "did not end in the time that it was given";
      endless ??= { args, wrong: false, isMiscounted: false, text: callText(args, what) };
      return null;
    }
    const what = wrongIn(run, count);
    // The call is only wrong if the types accept it, whatever was read of them.
    return what === null || isRejected(args)
      ? null
      : { args, wrong: true, isMiscounted: !("stopped" in run), text: callText(args, what) };
  };
  const accepted = acceptedIn(source, definition, code);
  // The core language runs much faster, and the Machine has the last word.
  const quickly = acceptedIn(source, definition, code, true);
  const isRead = definition.accepts.length > 0 || arity === 0;
  const accepts = (isRead ? definition.accepts : [[]]).map((needs) =>
    needs.filter((claim) => canTell(definition, code, claim)),
  );
  const areAllTold = isRead && accepts.flat().length === definition.accepts.flat().length;
  const isAccepted = (args: readonly Value[], by = accepted) =>
    accepts.some((needs) => needs.every((claim) => holds(claim, args, by))) &&
    (areAllTold || !mayBeRejected(source, definition, args));
  const mayBeWrong = (args: readonly Value[]): boolean => {
    if (layout === undefined) return true;
    const run = coreRun({ code, layout }, args);
    return wrongIn(run, count) !== null && !isTooDeep(run);
  };
  /** Leave out of a call that goes wrong what makes no difference. */
  const simplest = (args: readonly Value[], found: Finding): Finding => {
    if (isOver()) return found;
    for (const each of smaller(args)) {
      if (!isAccepted(each, quickly) || !mayBeWrong(each)) continue;
      const next = wrongCall(each);
      if (next !== null) return simplest(each, next);
    }
    return found;
  };
  const tried: (readonly Value[])[] = [];
  const result = (finding: Finding | null) => ({ finding, tried: tried.length });
  const samples = samplesForEach({ ...definition, accepts }, code, quickly, near);
  const collectedBy = performance.now() + timeToCollect;
  for (const args of rowsFrom(samples)) {
    // Without time no type accepts anything, and there may be millions of rows.
    if (tried.length >= most || isTimeOver() || performance.now() > collectedBy) break;
    if (isAccepted(args)) tried.push(args);
  }
  // The shortest call that goes wrong says most.
  const lengthOf = (args: readonly Value[]) => args.map(valueText).join().length;
  const shortest = [...tried].sort((one, other) => lengthOf(one) - lengthOf(other));
  const firstWrong = (calls: readonly (readonly Value[])[]): Finding | null => {
    for (const args of calls) {
      const found = isOver() ? null : wrongCall(args);
      if (found !== null) return simplest(args, found);
    }
    return null;
  };
  // Those that go wrong in the core language are the likely ones.
  const suspects = new Set(shortest.filter(mayBeWrong));
  const suspected = firstWrong([...suspects]);
  if (suspected !== null) return result(suspected);
  // Then change some of them. A change of a change may be what it takes.
  const random = randomFrom(1);
  const numbers = numbersNear(source);
  const seen = new Set(tried.map((args) => args.map(valueText).join()));
  // How much of the case holds for a call says how close it is, so half of the changes are
  // made to the closest ones.
  const closeness = (args: readonly Value[]): number =>
    near.filter((claim) => holds(claim, args, quickly)).length;
  let mostHolds = 0;
  let closest: (readonly Value[])[] = [];
  const keep = (args: readonly Value[]): void => {
    const now = closeness(args);
    if (now > mostHolds) [mostHolds, closest] = [now, []];
    if (now === mostHolds) closest.push(args);
  };
  tried.forEach(keep);
  for (let change = 0; change < changes && tried.length > 0 && arity > 0; change++) {
    if (isOver() || isTimeOver()) break;
    const from = near.length > 0 && random(2) === 0 ? closest : tried;
    const args = changed(from[random(from.length)] ?? [], numbers, random);
    const text = args.map(valueText).join();
    if (text.length > longest || seen.has(text)) continue;
    seen.add(text);
    if (!isAccepted(args, quickly)) continue;
    tried.push(args);
    keep(args);
    const found = mayBeWrong(args) ? wrongCall(args) : null;
    if (found !== null) return result(simplest(args, found));
  }
  return result(firstWrong(shortest.filter((args) => !suspects.has(args))) ?? endless);
}
/** For finding arguments that the types accept. Running the calls needs time too. */
const timeToCollect = 10_000;
/** So many calls are given as much time as a program. */
const mostPatience = 2;
const isTooDeep = (run: Run): boolean => "stopped" in run && run.stopped === "TooDeep";
/** Longer arguments than this explain little. */
const longest = 80;

/** What is special about the case that the checker could not deal with. */
function caseText(refusal: Refusal, definition: Definition): string {
  const names = namesOf(definition);
  const facts = caseOf(refusal, definition);
  // That a tuple is at most 1 means nothing to a reader.
  const isNumber = (of: Term): boolean => !facts.some((claim) => same(claim, integer(of, false)));
  const own = facts.filter(
    (claim) => claim.kind !== "at most" || (isNumber(claim.left) && isNumber(claim.right)),
  );
  const words = wordsOf(own, names);
  return words.length === 0 ? "" : `when ${[...words].reverse().slice(0, 6).join(" and ")}`;
}
/**
 * What is said of calls in that case and is not shown, newest first: mostly the equation or the bound
 * that the proof lacks, which an author can then state and prove as a function of its own.
 */
function missingText(
  { complaint, member, layout }: Refusal,
  definition: Definition,
  proofs: readonly Proof[],
): string {
  if (!isAboutCount(complaint.reason) || member !== definition.name || member === mainName)
    return "";
  const own = namesOf(definition);
  const names = upTo(layout.width + 1).map((at) => own[fromLayout(layout, at) ?? -1] ?? "a value");
  const arities = new Map(proofs.map((proof) => [proof.name, proof.definition?.arity]));
  const isReadable = (term: Term): boolean =>
    partsOf(term).every(
      (each) =>
        each.kind !== "result" ||
        (each.call.take === undefined &&
          arities.get(each.call.callee) === each.call.args.filter((arg) => arg !== null).length),
    );
  const missing = complaint.world.flatMap((claim) => {
    // That two values differ is mostly assumed, to see that it can't be. A number that is larger than
    // another is as often something that is known, so about those nothing is said.
    if (claim.truth || claim.kind !== "equal") return [];
    const sides = [claim.left, claim.right];
    // Whether a list is empty is a case that it went through, and nothing that had to be shown.
    if (claim.left.kind === "length" && claim.right.kind === "constant") return [];
    const isAboutCalls = sides.flatMap(partsOf).some(({ kind }) => kind === "result");
    return isAboutCalls && sides.every(isReadable) && !isDull(claim)
      ? [claimText({ ...claim, truth: true }, names)]
      : [];
  });
  const [newest] = missing.filter((text) => text.length <= longestMissing);
  return newest === undefined ? "" : `it could not show that ${newest}`;
}
const longestMissing = 200;
/** A term and all that it is made of, calls and their arguments included. */
function partsOf(term: Term): readonly Term[] {
  switch (term.kind) {
    case "place":
    case "constant":
    case "letter":
      return [term];
    case "tuple":
      return [term, ...term.items.flatMap(partsOf)];
    case "part":
      return [term, ...partsOf(term.tuple), ...partsOf(term.index)];
    case "length":
    case "size":
    case "rest":
      return [term, ...partsOf(term.of)];
    case "join":
    case "arithmetic":
      return [term, ...partsOf(term.left), ...partsOf(term.right)];
    case "result":
      return [term, ...term.call.args.flatMap((arg) => (arg === null ? [] : partsOf(arg)))];
  }
}
/** Claims as words, and those that say together that a tuple is empty, or isn't, as one. */
function wordsOf(claims: Conditions, names: Names): readonly string[] {
  const isTuple = (of: Term): boolean =>
    aTuple(of).every((each) => claims.some((claim) => same(claim, each)));
  const emptiness = (claim: Claim): { of: Term; isEmpty: boolean } | null => {
    if (claim.kind !== "equal" && claim.kind !== "at most") return null;
    const { left, right } = claim;
    const isZero = right.kind === "constant" && right.value === 0n;
    if (left.kind !== "length" || !isZero || !isTuple(left.of)) return null;
    return { of: left.of, isEmpty: claim.truth };
  };
  const told = claims.flatMap((claim) => emptiness(claim)?.of ?? []);
  const isSaid = (claim: Claim): boolean =>
    (claim.kind === "integer" || claim.kind === "character") &&
    !claim.truth &&
    told.some((of) => same(of, claim.of));
  const others = claims.filter((claim) => emptiness(claim) === null && !isSaid(claim));
  const words = claims.flatMap((claim): readonly string[] => {
    const found = emptiness(claim);
    if (found !== null) return [`${termText(found.of, names)} ${found.isEmpty ? "=" : "isn't"} ()`];
    return isSaid(claim) ? [] : claimTextAmong(others, claim, names);
  });
  return [...new Set(words)];
}
/** What it claims of the arguments, without what is always so. */
function caseOf({ complaint, member, layout }: Refusal, definition: Definition): Conditions {
  // The places of a loop are not names of the program, which has none itself.
  if (member !== definition.name || member === mainName) return [];
  const always = definition.accepts.length === 1 ? definition.accepts.flat() : [];
  return complaint.world.flatMap((claim) => {
    const moved = moveClaim(claim, (at) => {
      const found = fromLayout(layout, at);
      return found === null || found >= definition.arity ? null : place(found);
    });
    if (moved === null || moved.kind === "answers") return [];
    // What is always so says nothing about the case, nor does the name of a loop.
    const isNews =
      !always.some((other) => same(other, moved)) && !mentionsLoop(moved) && !isDull(moved);
    return isNews ? [moved] : [];
  });
}
/** What only the checker needs: sizes, and claims about a value that is written out. */
const isDull = (claim: Claim): boolean => {
  const isWritten = (term: Term): boolean =>
    term.kind === "constant" || (term.kind === "tuple" && term.items.every(isWritten));
  const hasSize = (term: Term): boolean =>
    term.kind === "size" ||
    (term.kind === "arithmetic" && (hasSize(term.left) || hasSize(term.right)));
  if (claim.kind === "accepted") return claim.args.every(isWritten);
  // The length of (a, b) is 2, whatever a and b are.
  if (claim.kind === "equal" && claim.left.kind === "length" && claim.left.of.kind === "tuple")
    return true;
  if (claim.kind === "at most" && (hasSize(claim.left) || hasSize(claim.right))) return true;
  return settled(claim) === true;
};
const mentionsLoop = (claim: Claim): boolean =>
  claim.kind === "each"
    ? mentionsLoop(claim.item)
    : claim.kind === "accepted" && claim.by.includes(".");

const mostShown = 60;
/** An expression on one line, and where it is. */
function shown(source: string, { start, end }: SourceRange): { text: string; line: number } {
  const text = source
    .slice(start, end)
    .replace(/\s+/g, " ")
    .replace(/^\{ (.*) \}$/, "$1");
  const opening = /^(\{\s*)*/.exec(source.slice(start, end))?.[0] ?? "";
  const line = source.slice(0, start + opening.length).split("\n").length;
  return { text: text.length > mostShown ? `${text.slice(0, mostShown)}…` : text, line };
}
/** Where a step is, from the function itself down to what it calls. */
function originText(source: string, origin: Origin): string {
  const parts = distinctBy(origin, ({ start, end }) => `${start}-${end}`).map((each) =>
    shown(source, each),
  );
  const [first, ...rest] = parts;
  if (first === undefined) return "";
  const last = rest.at(-1);
  const outer = `line ${first.line}: \`${first.text}\``;
  return last === undefined ? outer : `${outer}, at \`${last.text}\` in line ${last.line}`;
}
const distinctBy = <Item>(all: readonly Item[], key: (each: Item) => string): readonly Item[] => [
  ...new Map(all.map((each) => [key(each), each])).values(),
];
/** That a term is this value, said of each part of it. */
const isValue = (of: Term, value: Value): readonly Claim[] =>
  typeof value === "bigint"
    ? [equal(of, constant(value)), integer(of)]
    : isLetter(value)
      ? [equal(of, { kind: "letter", letter: value })]
      : [
          ...aTuple(of),
          equal(length(of), constant(BigInt(value.length))),
          ...value.flatMap((item, at) => isValue(part(of, at), item)),
        ];
/**
 * Why the checker refuses one call, which goes wrong. It may be another step
 * than the first one that it could not deal with for all calls.
 */
function refusalOf(
  { definition, code, layout }: Proof,
  refusal: Refusal,
  args: readonly Value[],
): Refusal | null {
  const [relation, ...library] = code;
  if (definition === undefined || relation === undefined || layout === undefined) return null;
  const { arity, count, gives, name } = definition;
  const to = toLayout(layout);
  const isGiven = args.flatMap((value, at) => isValue(place(at), value));
  const says = gives.length === 1 ? gives.flat() : [];
  const promise: CorePromise = {
    inputs: Array.from({ length: inputCount(layout) + 1 }, (_, at) => at < inputCount(layout)),
    needs: [...isMeant(layout), ...isGiven.flatMap((claim) => moveClaim(claim, to) ?? [])],
    count,
    gives: says.flatMap((claim) => moveClaim(claim, to) ?? []),
    measure: refusal.member === name ? refusal.promise.measure : [],
  };
  // What a refused relation promised is still taken as given in its calls.
  const itself = refusal.code[0]?.name === relation.name ? (refusal.code[0] ?? relation) : relation;
  const check = () => complaint(library, itself, promise);
  const found = arity === args.length ? within(mostQuestions, check) : null;
  return found === null
    ? null
    : { complaint: found, code: [itself, ...library], promise, member: name, layout };
}
/** To explain is worth a few questions, and works without an answer to them. */
const mostQuestions = 10;
const blamedStep = (...asked: Parameters<typeof blamedGoal>): ReturnType<typeof blamedGoal> =>
  within(mostQuestions, () => blamedGoal(...asked));
/** The refusal that says most: a measure that gets further shows which call is left. */
function clearest(refusal: Refusal): Refusal {
  if (refusal.complaint.reason !== "NotSmaller") return refusal;
  const placeOf = ({ code, promise, complaint: found }: Refusal): number =>
    blamedStep(code, promise, found)?.origin[0]?.start ?? 0;
  let best = { refusal, at: placeOf(refusal) };
  for (const other of refusal.others ?? []) {
    if (other.complaint.reason !== "NotSmaller") continue;
    const at = placeOf(other);
    if (at > best.at) best = { refusal: other, at };
  }
  return best.refusal;
}
const isAboutCount = (reason?: Reason): boolean =>
  reason === "WrongCount" || reason === "BrokenEffect";
/** What the checker could not show, and at which step. */
function whyText(source: string, { complaint, code, promise }: Refusal): string {
  const blamed = blamedStep(code, promise, complaint);
  if (blamed === null || blamed.origin.length === 0) return reasons[complaint.reason];
  const { kind } = blamed.goal;
  const isFailing = isAboutCount(complaint.reason) && kind !== "or" && kind !== "once";
  const what = isFailing ? "this may fail, where it has to succeed" : reasons[complaint.reason];
  return `${originText(source, blamed.origin)}\n  ${what}`;
}

const sentence = (claims: readonly Claim[], names: Names): string =>
  [...new Set(claimTexts(claims, names))].join("; ");
/** Whether a claim holds whatever the arguments are, or null if that depends on them. */
function settled(claim: Claim): boolean | null {
  if (claim.kind === "integer") return claim.of.kind === "constant" ? claim.truth : null;
  if (claim.kind !== "equal" && claim.kind !== "at most") return null;
  const { left, right } = claim;
  if (left.kind === "constant" && right.kind === "constant") {
    const holds = claim.kind === "equal" ? left.value === right.value : left.value <= right.value;
    return holds === claim.truth;
  }
  // `f = f` is all that a claim can say of a function.
  return claim.kind === "equal" && same(left, right) ? claim.truth : null;
}
const isAboutSize = (claim: Claim): boolean =>
  claim.kind === "at most" && [claim.left, claim.right].some(({ kind }) => kind === "size");
/**
 * A tuple counts as 0 in a comparison, and a number has length 0, so a claim
 * about those says nothing.
 */
function isEmpty(claim: Claim, among: readonly Claim[]): boolean {
  const known = (term: Term, truth: boolean) =>
    among.some((each) => same(each, integer(term, truth)));
  if (claim.kind === "each") {
    const about = among.flatMap((each) =>
      each.kind === "each" && same(each.of, claim.of) ? [each.item] : [],
    );
    return isEmpty(claim.item, about);
  }
  if (claim.kind !== "at most" && claim.kind !== "equal") return false;
  const isNumber = (term: Term): boolean => {
    if (term.kind === "arithmetic") return isNumber(term.left) && isNumber(term.right);
    const isAlways = term.kind === "constant" || term.kind === "length" || term.kind === "size";
    const isValue = among.some(
      (each) =>
        each.kind === "equal" &&
        each.truth &&
        same(each.left, term) &&
        each.right.kind === "constant",
    );
    return isAlways || isValue || known(term, true);
  };
  const sides = [claim.left, claim.right];
  return (
    sides.some((term) => term.kind === "length" && isNumber(term.of)) ||
    (claim.kind === "at most" && !sides.every(isNumber))
  );
}
/** Whether a claim is about an item that may not be there, as `result[0]` of a list. */
function isOfMissing(claim: Claim, among: readonly Claim[]): boolean {
  const isThere = (tuple: Term, index: bigint): boolean =>
    among.some(
      (each) =>
        each.kind === "equal" &&
        each.truth &&
        each.right.kind === "constant" &&
        same(each.left, length(tuple)) &&
        each.right.value > index,
    );
  const isMissing = (term: Term): boolean => {
    switch (term.kind) {
      case "part":
        return (
          isMissing(term.tuple) ||
          (term.index.kind === "constant" && !isThere(term.tuple, term.index.value))
        );
      case "length":
      case "size":
      case "rest":
        return isMissing(term.of);
      case "arithmetic":
        return isMissing(term.left) || isMissing(term.right);
      default:
        return false;
    }
  };
  switch (claim.kind) {
    case "integer":
    case "character":
      return isMissing(claim.of);
    case "at most":
    case "equal":
      return isMissing(claim.left) || isMissing(claim.right);
    case "accepted":
      return claim.args.some(isMissing);
    // What is known of the item is what is said of every item of the same tuple.
    case "each":
      return (
        isMissing(claim.of) ||
        isOfMissing(
          claim.item,
          among.flatMap((other) => [
            ...(other.kind === "each" && other.truth && same(other.of, claim.of)
              ? [other.item]
              : []),
            ...[moveClaim(other, (at) => place(at + 1))].flatMap((moved) => moved ?? []),
          ]),
        )
      );
    default:
      return false;
  }
}
/** If what can't be is proved of a result, it never comes. */
const isNever = ({ count, found }: Pick<Case, "count" | "found">): boolean =>
  count !== "succeeds" && found.some((claim) => same(claim, impossible));
/** Whether a function is proved never to have an answer, which is seldom meant. */
export const neverAnswers = ({ outcome }: Proof): boolean =>
  outcome.kind === "proved" && outcome.cases.length > 0 && outcome.cases.every(isNever);
function provedText(
  cases: readonly Case[],
  names: Names,
  { assumed, arity, count: declared }: Definition,
): readonly string[] {
  const functions = assumed.map(
    ({ parameter }) =>
      `${names[parameter]} is a function of its type that says the same each time that it is called`,
  );
  // What holds for any value, where it is used as a type, isn't what is declared.
  const isPossible = ({ needs, count }: Case) =>
    count === declared && !needs.some((claim) => settled(claim) === false);
  if (!cases.some(isPossible)) return ["  accepts: nothing"];
  return cases.filter(isPossible).flatMap(({ needs, count, gives, found }) => {
    const all = [...gives, ...found];
    // The size of an integer is 1, which is no news.
    const isInteger = all.some((claim) => same(claim, integer(place(arity))));
    // Items that are integers and tuples at once are items that there are none of.
    const isWithoutItems = (claim: Claim): boolean =>
      claim.kind === "each" &&
      [true, false].every((truth) =>
        all.some((other) => same(other, each(claim.of, integer(place(0), truth)))),
      );
    const without = all.find(isWithoutItems);
    const about = sentence(
      all.filter(
        (claim) =>
          !isWithoutItems(claim) &&
          settled(claim) !== true &&
          !(isInteger && isAboutSize(claim)) &&
          !isOfMissing(claim, [...needs, ...all]) &&
          !isEmpty(claim, [...needs, ...all]),
      ),
      names,
    );
    const asked = [
      ...functions,
      ...claimTexts(
        needs.filter((claim) => settled(claim) !== true),
        names,
      ),
    ];
    return [
      `  accepts: ${asked.length === 0 ? (hasLetters() ? "any integers, characters and tuples" : "any integers and tuples") : [...new Set(asked)].join("; ")}`,
      isNever({ count, found })
        ? `  gives: ${counts.never}`
        : `  gives: ${counts[count]}${about === "" ? "" : `; ${about}`}${
            without?.kind === "each" ? `; ${termText(without.of, names)} has no items` : ""
          }`,
    ];
  });
}

/** When a function that may fail is proved not to: what is asked beyond what its types accept. */
function enoughText(enough: readonly Case[], names: Names, { accepts }: Definition) {
  const said = accepts.flat();
  const ways = enough.map(({ needs }) => {
    const news = needs.filter((claim) => !said.some((other) => same(claim, other)));
    // That it has an item to compare goes without saying.
    const compared = news.filter((claim) => claim.kind === "at most" && !isAboutLength(claim));
    return claimTexts(compared.length > 0 ? compared : news, names);
  });
  const known = [...new Set(ways.map((way) => way.join(" and ")))].filter((way) => way !== "");
  return known.length === 0 ? [] : [`  always has an answer if: ${known.join("; or ")}`];
}
const isAboutLength = (claim: Claim): boolean =>
  claim.kind === "at most" && [claim.left, claim.right].some(({ kind }) => kind === "length");
/**
 * If a result is proved to be a number and no number, then there is no call that has one. For
 * a function that has to have an answer this means that it accepts no call. Not every such function
 * is found: one that gives a tuple isn't.
 */
const acceptsNothing = ({ outcome }: Proof, { arity, count }: Definition): boolean =>
  outcome.kind === "proved" &&
  count === "succeeds" &&
  outcome.cases.length > 0 &&
  outcome.cases.every(({ gives, found }) =>
    [true, false].every((truth) =>
      [...gives, ...found].some((claim) => same(claim, integer(place(arity), truth))),
    ),
  );
/** Whether some sample is accepted. That none is may be chance, or the types contradict each other. */
function isAnyAccepted(source: string, proof: Proof, definition: Definition): boolean {
  const accepted = acceptedIn(source, definition, proof.code, true);
  let tried = 0;
  // A call in the program is likely one that it accepts, and its numbers are not always small.
  const written = numbersNear(source);
  const samples = samplesForEach(definition, proof.code, accepted).map((values) => [
    ...values.slice(0, 20),
    ...(values.length === 0 || values.some((value) => typeof value === "bigint") ? written : []),
    ...values.slice(20),
  ]);
  for (const args of rowsFrom(samples)) {
    if (isTimeOver()) return true;
    if (tried++ >= mostRows) return false;
    if (definition.accepts.some((needs) => needs.every((claim) => holds(claim, args, accepted))))
      return true;
  }
  return false;
}
/**
 * A function that is declared to fail at times is also right if it always fails,
 * which is seldom meant. So this is said where it is said to be proved.
 */
function emptyText(
  source: string,
  proof: Proof,
  definition: Definition,
  callee: Proof | undefined,
  proofs: readonly Proof[],
): string {
  const { name, arity, count, accepts, assumed } = definition;
  if (name === mainName) {
    const run = machineRun(source, definition, [], stepsOfProgram);
    return "answers" in run && run.answers.length === 0 ? ", BUT IT HAS NO ANSWER" : "";
  }
  if (acceptsNothing(proof, definition)) return ", BUT IT ACCEPTS NO CALL";
  if (count === "succeeds" && assumed.length === 0 && !isAnyAccepted(source, proof, definition))
    return ", BUT NO CALL was found that it accepts";
  if ((count !== "decides" && count !== "iterates") || assumed.length > 0) return "";
  // For a type with outer values, such as `same<k, xs>`, only the values that it rejects may be
  // proved, and samples seldom fit together.
  const hasOuter = definition.special?.kind === "made" && definition.special.captured > 0;
  // A call of what isn't proved counts as one that goes wrong, so it has to come after a rejection.
  if (neverAnswers(proof) && callee !== undefined)
    return `, BUT ONLY FOR VALUES THAT IT REJECTS, as ${titleOf(callee)} isn't proved yet`;
  if (neverAnswers(proof))
    return hasOuter
      ? ", BUT ONLY FOR VALUES THAT IT REJECTS, and nothing is said of others"
      : ", BUT IT NEVER HAS AN ANSWER";
  if (hasOuter) return "";
  const accepted = acceptedIn(source, definition, proof.code, true);
  let tried = 0;
  // The conditions of `f` take what f is called with, which may be a tuple of its arguments.
  const asking = proofs.find(
    ({ name }) => name === askedFor.get(definition.lambda)?.name,
  )?.definition;
  const samples = samplesForEach(asking ?? definition, proof.code, accepted);
  const isTupled = asking !== undefined && asking.arity !== arity;
  for (const row of rowsFrom(samples)) {
    const args = isTupled ? [row] : row;
    if (tried >= mostTried || isTimeOver()) break;
    if (!accepts.some((needs) => needs.every((claim) => holds(claim, args, accepted)))) continue;
    const run = coreRun(proof, args);
    if ("stopped" in run) continue;
    if (run.answers.length > 0) return "";
    tried++;
  }
  return tried < fewTried
    ? ""
    : `, BUT NO ANSWER was found: ${tried} calls were tried, and none has one`;
}
/** The program is run once, so it may take its time. */
const stepsOfProgram = 200_000;
/** So few calls without an answer say nothing. */
const fewTried = 10;
const mostTried = 200;
const mostRows = 5_000;

export function titleOf({ name, definition }: Proof): string {
  if (name === mainName) return "the program";
  if (definition?.special?.kind === "given")
    return `${definition.special.of}, for a function that it is given (${name})`;
  if (loopOf(name) !== null) return `a loop in ${loopOf(name)} (${name})`;
  // See `apart.ts`.
  if (definition?.backwards === undefined) return name.replace(/''\d+$/, " (declared again)");
  const given = namesOf(definition).slice(0, -1).join(" and ");
  return `${definition.backwards.of}, run backwards from ${given}`;
}
/** What could not be shown, and where. */
const stepText = (
  source: string,
  refusal: Refusal,
  definition: Definition,
  proofs: readonly Proof[],
): string =>
  [whyText(source, refusal), missingText(refusal, definition, proofs)]
    .filter((line) => line !== "")
    .join("\n  ");
/**
 * Which ways through a function are proved on their own and which aren't, and what is missing in the
 * first of those. There are no lines if it has only one way, or none of them has an answer.
 */
function partsText(
  source: string,
  whole: Refusal,
  definition: Definition,
  proofs: readonly Proof[],
): { readonly lines: readonly string[]; readonly refusal: Refusal } {
  // Half of the time that is left is for finding a call that goes wrong.
  const { proved, refused, unknown } = withinShare(1 / 2, () => partsOfRefused(whole));
  const [first, ...others] = refused;
  if (proved.length === 0 && first === undefined) return { lines: [], refusal: whole };
  // With one way there is nothing to tell apart, but the deeper look often stops at what is missing.
  const isOneWay = [...proved, ...unknown, ...refused.map(({ way }) => way)].length === 1;
  if (isOneWay) return { lines: [], refusal: first?.refusal ?? whole };
  if (first === undefined && unknown.length === 0)
    return {
      lines: [
        "each way through it is proved on its own, but not all together: more seconds may be enough",
      ],
      refusal: whole,
    };
  const names = namesOf(definition);
  const text = (ways: readonly Conditions[]): string =>
    ways.map((way) => wordsOf(way, names).join(" and ")).join("; or ");
  const line = (said: string, ways: readonly Conditions[]): readonly string[] =>
    ways.length === 0 ? [] : [`${said} ${text(ways)}`];
  const refusal = first?.refusal ?? whole;
  return {
    lines: [
      ...line("proved when", proved),
      ...(first === undefined
        ? []
        : [`missing when ${text([first.way])}:`, stepText(source, refusal, definition, proofs)]),
      ...line(
        "missing too when",
        others.map(({ way }) => way),
      ),
      ...line("it takes too long to tell when", unknown),
    ],
    refusal,
  };
}
/** A line or more about one function, or about the program itself. */
export function explain(source: string, proof: Proof, proofs: readonly Proof[]): string {
  const { name, definition, outcome } = proof;
  const names = definition === undefined ? [] : namesOf(definition);
  const title = titleOf(proof);
  if (outcome.kind === "unsupported") {
    if (outcome.what === givesFunction) return `${title}: ${givesFunction}`;
    const { what, at } = outcome;
    const where = at === undefined ? "" : `\n  ${originText(source, [at])}`;
    const reached = what === tooLong ? "not proved\n  " : "not covered on its own: ";
    const said = `${title}: ${reached}${what}${where}`;
    if (definition !== undefined) {
      const { finding, tried } = findCall(source, definition, proof);
      const callee = unprovedCallee(proof, proofs);
      const parts =
        callee === undefined && outcome.refusal !== undefined
          ? partsText(source, outcome.refusal, definition, proofs).lines
          : [];
      const reason =
        callee === undefined
          ? "the checker can't tell at which step"
          : `the reason may be in ${titleOf(callee)}, which is not proved`;
      return finding?.wrong === true
        ? `${title}: WRONG: ${finding.text}\n  ${reason}`
        : [said, ...parts, callsText(finding, tried)].join("\n  ");
    }
    return said;
  }
  if (definition === undefined) return `${title}: not covered`;
  if (outcome.kind === "proved") {
    const { cases, measure } = outcome;
    const said = `${title}: proved to end without getting stuck${emptyText(source, proof, definition, unprovedCallee(proof, proofs), proofs)}`;
    if (name === mainName) return said;
    // From a case with a higher rank a call may go to one with a lower, and never back.
    const side = cases.find(({ rank }) => rank === 0)?.needs.slice(-1) ?? [];
    const ranked =
      side.length === 0 ? [] : [`first by getting to ${wordsOf(side, names).join(" and ")}`];
    const smaller = [...ranked, ...measure.map((term) => termText(term, names))].join(", then ");
    return [
      said,
      ...provedText(cases, names, definition),
      ...enoughText(outcome.enough, names, definition),
      ...(definition.recursive ? [`  gets smaller: ${smaller}`] : []),
    ].join("\n");
  }
  const callee = unprovedCallee(proof, proofs);
  const parts =
    callee === undefined && outcome.isOutside !== true
      ? partsText(source, clearest(outcome), definition, proofs)
      : { lines: [], refusal: outcome };
  const shownRefusal = parts.refusal;
  const when = caseText(shownRefusal, definition);
  const step = stepText(source, shownRefusal, definition, proofs);
  const why =
    callee === undefined
      ? (parts.lines.length > 0 ? parts.lines : [step, when].filter((line) => line !== "")).join(
          "\n  ",
        )
      : `it calls ${titleOf(callee)}, which is not proved`;
  // Then the function is right for what was read of its types. Any other call is
  // of interest, as the types may get stuck on it.
  const isOutside = outcome.isOutside === true;
  const { finding, tried } = findCall(
    source,
    isOutside ? { ...definition, accepts: [[]] } : definition,
    {
      ...proof,
      // The deeper look says better what is missing, and the first one is nearer to a call.
      near: caseOf(outcome, definition),
      ...(name === mainName ? { steps: stepsOfProgram } : {}),
      // What goes wrong is more likely to be in the function that is called.
      ...(callee === undefined ? {} : { most: 60, changes: 0 }),
    },
  );
  if (finding?.wrong === true) {
    const refused = refusalOf(proof, outcome, finding.args);
    const reached = refused?.complaint.reason;
    // This call ended, so that nothing gets smaller isn't what is wrong with it. And a step
    // that would get stuck can't be why a call has the wrong number of answers.
    // Where the call gets stuck in the core language, that is for the same reason.
    const ran = finding.isMiscounted ? undefined : coreRun(proof, finding.args);
    const isOther =
      ran !== undefined && "stopped" in ran && reached !== undefined && !isTooDeep(ran)
        ? ran.stopped !== reached
        : false;
    const isReason =
      reached !== "NotSmaller" && !isOther && (!finding.isMiscounted || isAboutCount(reached));
    const own = isReason ? refused : null;
    // The case that the checker was at may be another one than this call.
    const reason =
      callee === undefined
        ? own === null
          ? // The promises of its loops are taken as given, and one of those may be wrong.
            step.includes("\n")
            ? `${step.split("\n", 1)[0]}\n  that this call goes wrong is certain, but it may be at another line`
            : "the checker can't tell at which step"
          : whyText(source, own)
        : `the reason may be in ${titleOf(callee)}, which is not proved`;
    return `${title}: WRONG: ${finding.text}\n  ${reason}`;
  }
  if (isOutside)
    return [
      `${title}: not proved`,
      "  the checker can't take the types of its parameters apart: what it read of them",
      "  is proved, but not that they accept nothing else",
      ...(why.startsWith("line ") || when === "" ? [`  ${why}`] : [`  ${when}`]),
    ].join("\n");
  return `${title}: not proved\n  ${why}\n  ${callsText(finding, tried)}`;
}
/** What came of looking for a call that goes wrong, if there is none. */
function callsText(finding: Finding | null, tried: number): string {
  const none =
    tried === 0 ? "no call that its types accept was found" : "no call that was tried goes wrong";
  const cut = isTimeOver() ? ", but the time to look for one ran out" : "";
  return `${finding === null ? none : `${finding.text}, but ${none}`}${cut}`;
}
