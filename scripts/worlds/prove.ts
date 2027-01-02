// Find promises for the functions of a program and have them checked.
//
// Nothing here is trusted: the proved checker decides whether a promise is
// kept. This file only proposes. It reads the parameters' types and the
// declared count and range, tries termination measures, and tries facts that
// nobody wrote down, about results and about what a loop can rely on.
import {
  length,
  minus,
  atMost,
  constant,
  distinct,
  each,
  equal,
  integer,
  moveAll,
  moveClaim,
  nesting,
  outside,
  moveTerm,
  part,
  place,
  same,
  size,
  textOf,
  upTo,
  propertiesIn,
  propertiesOf,
  has,
  aTuple,
  character,
} from "./claims.ts";
import { freeVariables, validateScope } from "../../src/ast.ts";
import { parse } from "../../src/index.ts";
import type { Expression } from "../../src/index.ts";
import type { SourceRange } from "../../src/source.ts";
import {
  approveAll,
  complaint,
  isSearchStopped,
  isTimeOver,
  isLookedInto,
  lookAtMost,
  plausible,
  useLetters,
  wasAnyCut,
  within,
  withFewCases,
  withinShare,
} from "./core.ts";
import type { Claim, Complaint, CorePromise, Count, Goal, Reason, Relation, Term } from "./core.ts";
import {
  alone,
  connected,
  fromLayout,
  inputCount,
  isMeant,
  layoutsOf,
  link,
  merge,
  toLayout,
} from "./groups.ts";
import type { Body, Layout, Links } from "./groups.ts";
import {
  aboutItem,
  aboutParts,
  aboutTable,
  aboutWritten,
  betweenNumbers,
  byEmptiness,
  guesses,
  helperGuesses,
  indexNeeds,
  measures,
  towards,
  partsOf,
  ofTypes,
  possibleNeeds,
  remaining,
  shapeOf,
  splits,
  allOf,
} from "./guesses.ts";
import { withGuards } from "./guarded.ts";
import { isTable, withTables } from "./tables.ts";
import { loopOf, withNarrowVars, withoutVars } from "./vars.ts";
import { mentionsLetters } from "./letters.ts";
import type { KnownType } from "./guesses.ts";
import type { Helper } from "./loops.ts";
import {
  callsIn,
  equalPlaces,
  goalsIn,
  lookups,
  numbersIn,
  returningIn,
  steps,
  writtenLength,
} from "./loops.ts";
import { typesIn } from "./meaning.ts";
import type { Assumed, Conditions } from "./meaning.ts";
import {
  callsRun,
  givesFunction,
  isDefinition,
  onlyToRun,
  runsNoDeeper,
  translate,
} from "./translate.ts";
import type { Definition, Misread, Translated } from "./translate.ts";
import { failures, provedToReturn, returnsArgument } from "./types.ts";
import { comparedIn, termsOf, waysThrough } from "./ways.ts";
import type { Way } from "./ways.ts";

/** What is said of a function, about its own places: arguments, then result. */
export interface Case {
  readonly needs: Conditions;
  readonly count: Count;
  readonly gives: Conditions;
  /** The part of `gives` that nobody declared. */
  readonly found: Conditions;
  /** A call may go from a case to one with a lower rank, whatever else gets smaller. */
  readonly rank?: number;
}
export interface Refusal {
  readonly complaint: Complaint;
  /** What the checker was asked: the relation, those it can call, a promise. */
  readonly code: readonly Relation[];
  readonly promise: CorePromise;
  /** The function, or one of its helpers, and where its places are. */
  readonly member: string;
  readonly layout: Layout;
  /** Whether this is about arguments that the types are said not to accept. */
  readonly isOutside?: true;
  /** What was refused with other measures, for a message to choose from. */
  readonly others?: readonly Refusal[];
  /** When each way through the function's own `if`s is taken, to ask about each for a message. */
  readonly ways?: readonly Conditions[];
  /** What may get smaller, if that is not for several functions together. */
  readonly measures?: readonly (readonly Term[])[];
}
export type Outcome =
  | {
      readonly kind: "unsupported";
      readonly what: string;
      readonly at?: SourceRange | undefined;
      /** What was missing before the time was over. */
      readonly refusal?: Refusal;
    }
  | ({ readonly kind: "refused" } & Refusal)
  | {
      readonly kind: "proved";
      /** One for each way to accept the arguments. */
      readonly cases: readonly Case[];
      /** When a function that may fail is proved not to, as far as that was found. */
      readonly enough: readonly Case[];
      readonly measure: readonly Term[];
      /**
       * The code of the proofs that the types accept no other arguments. A
       * local function has none: it is only called where its needs are proved.
       */
      readonly outside: readonly (readonly Relation[])[];
    };
export interface Proof {
  readonly name: string;
  readonly definition?: Definition;
  /** The function's relation, then those it can call, newest first. */
  readonly code: readonly Relation[];
  readonly layout?: Layout;
  readonly outcome: Outcome;
}
/** What is proved so far, and which relation each name became a part of. */
interface Library {
  readonly code: readonly Relation[];
  readonly links: Links;
}

/** A function or a helper, with what is proposed for it. */
interface Member extends Body {
  readonly definition: Definition;
  readonly helper?: Helper;
}
const membersOf = (definitions: readonly Definition[]): readonly Member[] =>
  definitions.flatMap((definition) => [
    ...definition.helpers.map((helper) => ({
      name: helper.name,
      inputs: helper.inputs,
      body: helper.body,
      definition,
      helper,
    })),
    { name: definition.name, inputs: definition.arity, body: definition.body, definition },
  ]);
const patternOf = (inputs: number): readonly boolean[] => upTo(inputs + 1).map((at) => at < inputs);
/** Alternatives cannot be said in a promise, so they say nothing. */
const onlyOne = (gives: readonly Conditions[]): Conditions => {
  const [only] = gives;
  return gives.length === 1 && only !== undefined ? only : [];
};
/** Claims that every alternative makes. */
const common = (accepts: readonly Conditions[]): Conditions =>
  (accepts[0] ?? []).filter((claim) =>
    accepts.every((claims) => claims.some((other) => same(claim, other))),
  );

interface Checked {
  readonly relation: Relation;
  readonly results: readonly {
    readonly member: Member;
    readonly layout: Layout;
    readonly cases: readonly Case[];
    readonly enough: readonly Case[];
    readonly measure: readonly Term[];
  }[];
  readonly refusals: readonly Refusal[];
}
/** What is tried for one member: cases to prove, and arguments to reject. */
interface Proposal {
  readonly member: Member;
  readonly cases: readonly Case[];
  readonly rejected: readonly Conditions[];
  readonly measure: readonly Term[];
}

/** Members that call each other as one relation, and where each of them is in it. */
function joined(members: readonly Member[], known: Links) {
  const [first] = members;
  if (first === undefined) throw new Error("A group without members.");
  const layouts = members.length === 1 ? [alone(first)] : layoutsOf(members);
  const links = new Map([
    ...known,
    ...members.map(({ name }, at) => [name, layouts[at] ?? alone(first)] as const),
  ]);
  const name = layouts[0]?.relation ?? first.name;
  return { layouts, links, name, body: merge(members, layouts, links) };
}
/**
 * Check a group of members that call each other. Assume every guess, drop
 * those that then fail, and repeat until the rest support each other:
 * induction, with the hypothesis found by trying.
 */
function check(library: Library, proposals: readonly Proposal[], depths: Depths): Checked {
  const members = proposals.map(({ member }) => member);
  // More facts make more cases. Where calls are looked into, what is declared may be proved only
  // without some of the guesses.
  const isBrokenGuess = (reason: Reason): boolean =>
    reason === "BrokenRange" || (reason === "TooDeep" && depths.callsDepth > 0);
  const { layouts, name, body } = joined(members, library.links);
  const promiseOf = (
    layout: Layout,
    measure: readonly Term[],
    { needs, count, gives, found, rank }: Case,
  ): CorePromise => {
    const to = toLayout(layout);
    const ranked = rank === undefined ? [] : [constant(BigInt(rank))];
    return {
      inputs: patternOf(inputCount(layout)),
      needs: [...isMeant(layout), ...moveAll(needs, to)],
      count,
      gives: moveAll([...gives, ...found], to),
      measure: [...ranked, ...measure.flatMap((term) => moveTerm(term, to) ?? [])],
    };
  };
  const none: readonly Case[] = [];
  const isEnough = new Set<Case>();
  let current = proposals.map(({ rejected, ...proposal }, at) => {
    const layout = layouts[at] ?? alone(proposal.member);
    const rank = Math.max(...proposal.cases.map((each) => each.rank ?? 0));
    const isRanked = proposal.cases.some((each) => each.rank !== undefined);
    const never = rejected.map((needs): Case => ({
      needs,
      count: "never",
      gives: [],
      found: [],
      ...(isRanked ? { rank } : {}),
    }));
    return { ...proposal, layout, never, passing: none };
  });
  const promisesNow = () =>
    current.flatMap(({ layout, measure, cases, never, passing }) => {
      const last = cases.length > 1 && cases.at(-1)?.needs.length === 0 ? cases.length - 1 : null;
      // A caller uses the first that fits. One without needs always does, so it comes after
      // those that say when there is no answer.
      const ordered =
        last === null
          ? [...cases, ...never]
          : [...cases.slice(0, last), ...never, ...cases.slice(last)];
      return [...passing, ...ordered].map((each) => promiseOf(layout, measure, each));
    });
  const attempt = (promise: CorePromise, promises: readonly CorePromise[]) =>
    complaint(library.code, { name, promises, body, ...depths }, promise);

  /** The members that go wrong, whatever becomes of the guesses. */
  const refusalsNow = (withGuesses: boolean): readonly Refusal[] => {
    const promises = promisesNow();
    return current.flatMap(({ member, layout, measure, cases }) => {
      for (const each of cases) {
        const tried = withGuesses ? each : { ...each, found: [] };
        const promise = promiseOf(layout, measure, tried);
        const found = attempt(promise, promises);
        const code = [{ name, promises, body, ...depths }, ...library.code];
        if (found !== null)
          return [{ complaint: found, code, promise, member: member.name, layout }];
      }
      return [];
    });
  };

  // What fails with all guesses granted fails with fewer of them too.
  let refusals = refusalsNow(false);
  let stable = false;
  while (!stable && refusals.length === 0) {
    stable = true;
    const promises = promisesNow();
    current = current.map((proposal) => {
      const { layout, measure } = proposal;
      const cases = proposal.cases.map((each) => {
        // Guesses are claims about the member's own places.
        const moved = moveAll(each.found, toLayout(layout));
        const bare = promiseOf(layout, measure, { ...each, gives: [], found: [] });
        // What is guessed is seldom about what a call does inside, and to look there takes long.
        const seen = { name, promises, body, depth: depths.depth };
        const kept = new Set(plausible(library.code, seen, bare, moved));
        const found = each.found.filter((_, index) => kept.has(moved[index] ?? impossible));
        if (found.length < each.found.length) stable = false;
        return { ...each, found };
      });
      const never = proposal.never.filter(
        (each) => attempt(promiseOf(layout, measure, each), promises) === null,
      );
      if (never.length < proposal.never.length) stable = false;
      return { ...proposal, cases, never };
    });
    refusals = refusalsNow(stable);
    if (!stable || !refusals.some(({ complaint: { reason } }) => isBrokenGuess(reason))) continue;
    // What is plausible may still not be proved. Then drop just those guesses.
    const now = promisesNow();
    let dropped = false;
    current = current.map((proposal) => {
      const { layout, measure } = proposal;
      const cases = proposal.cases.map((each) => {
        // Those that are proved together with the ones that are kept already.
        const provedWith = (kept: readonly Claim[], some: readonly Claim[]): readonly Claim[] => {
          if (some.length === 0) return kept;
          const all = [...kept, ...some];
          const promise = promiseOf(layout, measure, { ...each, found: all });
          if (attempt(promise, now) === null) return all;
          if (some.length === 1) return kept;
          const half = Math.ceil(some.length / 2);
          return provedWith(provedWith(kept, some.slice(0, half)), some.slice(half));
        };
        const found = provedWith([], each.found);
        if (found.length < each.found.length) dropped = true;
        return { ...each, found };
      });
      return { ...proposal, cases };
    });
    if (dropped) {
      stable = false;
      refusals = [];
    }
  }
  // The same for all guesses at once.
  if (depths.callsDepth > 0 && refusals.length > 0) {
    const guessed = current;
    current = current.map((proposal) => ({
      ...proposal,
      cases: proposal.cases.map((each) => ({ ...each, found: [] })),
      never: [],
    }));
    if (refusalsNow(false).length === 0) refusals = [];
    else current = guessed;
  }
  // What a type finds out about a value is often all that it asks for. Then such a value passes,
  // which "at most one answer" does not say.
  if (refusals.length === 0) {
    const without = current;
    current = current.map((proposal) => {
      const enough = enoughFor(proposal, library);
      for (const each of enough) isEnough.add(each);
      return { ...proposal, passing: [...passingCases(proposal), ...enough] };
    });
    const holdsFor = ({ layout, measure }: (typeof current)[number], each: Case): boolean =>
      attempt(promiseOf(layout, measure, each), promisesNow()) === null;
    for (let isNew = true; isNew;) {
      const before = promisesNow().length;
      current = current.map((proposal) => ({
        ...proposal,
        passing: proposal.passing.filter((each) => holdsFor(proposal, each)),
      }));
      isNew = promisesNow().length < before;
    }
    const withAll = current;
    // A caller has to show all that this asks for, so ask for nothing that follows from the rest.
    current = current.map((proposal) => ({
      ...proposal,
      passing: proposal.passing.map((each) => {
        let { needs } = each;
        for (const claim of [...needs].reverse()) {
          const fewer = needs.filter((other) => other !== claim);
          if (holdsFor(proposal, { ...each, needs: fewer })) needs = fewer;
        }
        const least = { ...each, needs };
        if (isEnough.has(each)) isEnough.add(least);
        return least;
      }),
    }));
    // A call uses the first promise that fits, so a new one can take the place of one that says
    // more. Hence all is proved once more with those that are kept.
    const isStillProved = (): boolean =>
      refusalsNow(true).length === 0 &&
      current.every((each) =>
        [...each.passing, ...each.never].every((other) => holdsFor(each, other)),
      );
    if (current.some(({ passing }) => passing.length > 0) && !isStillProved()) {
      current = withAll;
      if (!isStillProved()) current = without;
    }
  }
  return {
    relation: { name, promises: promisesNow(), body, ...depths },
    results: current.map(({ member, layout, cases, measure, passing }) => ({
      member,
      layout,
      cases,
      enough: passing.filter((each) => isEnough.has(each)),
      measure,
    })),
    refusals,
  };
}

/**
 * For a type, or what a loop such as `for (x: xs) { nat[x] }` tests its items with: that a value
 * passes if it has everything that is known of those that do.
 */
function passingCases({ member, cases }: Pick<Proposal, "member" | "cases">): readonly Case[] {
  const { definition, helper, inputs } = member;
  const isTest =
    helper === undefined ? definition.takesAnything === true : helper.result === "test";
  const [only] = cases;
  if (!isTest || only === undefined || cases.length > 1 || only.count !== "decides") return [];
  const known = [...only.needs, ...only.gives, ...only.found];
  const isBack = known.some((claim) => same(claim, equal(place(inputs), place(0))));
  const about = known.flatMap((claim) => {
    const moved = moveClaim(claim, (at) => (at < inputs ? place(at) : isBack ? place(0) : null));
    return moved === null ? [] : [moved];
  });
  return [{ ...only, needs: distinct(about), count: "succeeds" }];
}

/**
 * That one comparison is enough for a function that may fail, such as a type about several values. In
 * `free(m, ms) := if (ms = ()) then { ms } else { (m[1] <= ms[0][0] | ms[0][1] <= m[0]); free[m, ms[1]]; ms }`
 * with ms in order, `m[1] <= ms[0][0]` is enough, which only induction shows. Each comparison in the
 * body is tried, and what is not proved is dropped.
 */
function enoughFor(
  { member, cases }: Pick<Proposal, "member" | "cases">,
  library: Library,
): readonly Case[] {
  const { definition, helper, inputs, body } = member;
  const { accepts, recursive, count } = definition;
  const [declared] = accepts;
  const isTest = helper === undefined && recursive && count === "decides";
  if (!isTest || inputs < 2 || declared === undefined || accepts.length > 1) return [];
  // The last case is about all arguments, so what it says is so here.
  const { gives, found } = cases.at(-1) ?? { gives: [], found: [] };
  const caseFor = (needs: Conditions): Case => ({
    needs: distinct([...declared, ...needs]),
    count: "succeeds",
    gives,
    found,
  });
  const compared = comparedIn(everyStep(body, library), inputs);
  if (compared.length === 0 || compared.length > mostCompared) return [];
  const isSized = (at: number): boolean =>
    isIn(declared)(integer(place(at))) ||
    declared.some((claim) => claim.kind === "equal" && same(claim.left, length(place(at))));
  const empty = upTo(inputs)
    .filter((at) => !isSized(at))
    .map((at) => [...aTuple(place(at)), equal(length(place(at)), constant(0n))]);
  return [...empty, ...compared.map((claim) => [...filledFor(claim), claim])].map(caseFor);
}
const mostCompared = 4;
/** That the tuples are long enough for what a comparison is about. */
function filledFor(claim: Claim): Conditions {
  const filled = (term: Term): Conditions =>
    term.kind === "part"
      ? [
          ...filled(term.tuple),
          ...aTuple(term.tuple),
          atMost(length(term.tuple), term.index, false),
        ]
      : [];
  return claim.kind === "at most" ? [...filled(claim.left), ...filled(claim.right)] : [];
}

const certain = integer(constant(0n));
export const impossible = integer(constant(0n), false);
/** Every way that arguments can be outside each of the alternatives. */
function rejections(accepts: readonly Conditions[]): readonly Conditions[] | null {
  // A parameter that is a function has a place, of which nothing is claimed.
  const isSure = (claim: Claim): boolean =>
    claim.kind === "equal" && claim.truth && same(claim.left, claim.right);
  let ways: readonly Conditions[] = [[]];
  for (const claims of accepts) {
    const unsure = distinct(claims).filter((claim) => !isSure(claim));
    ways = ways.flatMap((way) => failures(unsure).map((each) => [...way, ...each]));
    if (ways.length > mostWays) return null;
  }
  return ways;
}
const mostWays = 1_000;
/** More than these are not tried together with the function itself. */
const mostRejections = 32;

/** The functions of one argument that claims can use as types. */
const typesOf = (code: readonly Relation[]): readonly KnownType[] =>
  code.flatMap(({ tests }) =>
    [...(tests ?? [])].flatMap(([name, { inputs }]) =>
      name.includes(".") ? [] : [{ name, arity: inputs }],
    ),
  );
/**
 * The recursive ones of these. That every list of naturals is a list of integers takes induction, so
 * it has to be found when `nats` is proved. Any other type is just run on the value.
 */
const recursiveTypes = (code: readonly Relation[]): readonly KnownType[] =>
  typesOf(
    code.filter(({ name, body, tests }) => {
      const names = new Set([name, ...(tests?.keys() ?? [])]);
      return [...callsIn(body)].some((each) => names.has(each));
    }),
  );
type Needs = ReadonlyMap<string, Conditions>;
/** What was proved of helpers in an earlier round. */
type Earlier = ReadonlyMap<string, Case>;
/** What each helper can rely on: what holds where it is called. */
function helperNeeds(
  definitions: readonly Definition[],
  { code, links }: Library,
  earlier: Earlier,
): Needs {
  const needs = new Map<string, Conditions>();
  // Until it is proved, a relation may be called with anything.
  const anything = (inputs: number, count: Count, gives: Conditions): CorePromise => ({
    inputs: patternOf(inputs),
    needs: [],
    count,
    gives,
    measure: [],
  });
  const assumed = definitions.flatMap((definition): readonly Relation[] => [
    ...definition.helpers.map((helper) => {
      const known = earlier.get(helper.name);
      const { result, inputs, name } = helper;
      const guessed = result === "items" || result === "answers" ? "iterates" : "decides";
      const gives = known === undefined ? shapeOf(helper) : [...known.gives, ...known.found];
      const promises = [anything(inputs, known?.count ?? guessed, gives)];
      return { name, promises, body: { kind: "yes" } } as const;
    }),
    {
      name: definition.name,
      promises: [anything(definition.arity, definition.count, onlyOne(definition.gives))],
      body: { kind: "yes" },
    },
  ]);
  for (const definition of definitions) {
    const { arity, accepts: declared, takesAnything, count, gives, body, helpers } = definition;
    const accepts = takesAnything === true ? [[]] : declared;
    // A helper comes after those inside it, so its own needs are found first.
    for (const helper of [...helpers].reverse()) {
      const calling = helpers.find((other) => other.name === helper.caller);
      const known = calling === undefined ? common(accepts) : (needs.get(calling.name) ?? []);
      const inputs = calling?.inputs ?? arity;
      // It has to hold in every alternative of the function.
      const cases = calling === undefined ? accepts : [known];
      const caller: Relation = {
        name: `${helper.caller}?`,
        promises: [],
        body: link(calling?.body ?? body, links),
      };
      const holding = (claims: readonly Claim[]): readonly Claim[] =>
        cases.reduce((left, conditions) => {
          const asked = { ...anything(inputs, "iterates", []), needs: conditions };
          return plausible([...assumed, ...code], caller, asked, left, helper.name);
        }, claims);
      // Where nothing may be accepted, a loop may never be reached.
      if (count === "never" && holding([certain]).length === 0) {
        needs.set(helper.name, [impossible]);
        continue;
      }
      const to = inHelper(calling?.body ?? body, helper, { code, links });
      const inherited = known.flatMap((claim) => {
        const moved = moveClaim(claim, (at) => {
          const found = to(at);
          return found === null ? null : place(found);
        });
        return moved === null ? [] : [moved];
      });
      const always = indexNeeds(helper);
      const candidates = distinct([
        ...inherited,
        ...takenApart(calling?.body ?? body, helper, { code, links }),
        ...constantsFor(calling?.body ?? body, helper, { code, links }),
        // Where types give limits, those are tried anyway, and more only take time.
        ...(known.some(hasLimit)
          ? []
          : [...limitsFor(helper, definitions, code), ...shapesFor(helper, { code, links })]),
        ...givenBefore(calling?.body ?? body, helper, { code, links }, earlier),
        ...possibleNeeds(
          helper,
          propertiesIn([...known, ...onlyOne(gives)]),
          known,
          typesOf(code),
          holding,
        ),
      ]).filter((claim) => !always.some((other) => same(claim, other)));
      const held = [...always, ...holding(candidates)];
      const { item } = helper;
      // The caller has a tuple where a test has an item.
      const ofOthers = (claim: Claim) =>
        moveClaim(claim, (at) => (at === item ? null : place(at))) !== null;
      needs.set(
        helper.name,
        item === undefined
          ? held
          : [
              ...held.filter(ofOthers),
              ...aboutItem(
                held.filter(({ truth }) => truth),
                item,
              ),
            ],
      );
    }
  }
  return needs;
}

/** What a goal calls, as it is in the library. */
function calleeOf(
  goal: Goal,
  { code, links }: Library,
): { readonly layout: Layout; readonly relation: Relation } | null {
  if (goal.kind !== "call") return null;
  const layout = links.get(goal.callee);
  const relation = code.find(({ name }) => name === layout?.relation);
  return layout === undefined || relation === undefined ? null : { layout, relation };
}
/** The steps of a body, which also say what is the same after a call that gives back an argument. */
const stepsWith = (body: Goal, library: Library): readonly Goal[] =>
  steps(body).flatMap((goal) => {
    const callee = calleeOf(goal, library);
    const result = goal.kind === "call" && goal.take === undefined ? goal.args.at(-1) : undefined;
    if (goal.kind !== "call" || callee === null || result === undefined) return [goal];
    const { layout, relation } = callee;
    const own = relation.promises.filter(({ needs }) => isMeant(layout).every(isIn(needs)));
    const isBack = (value: Term): boolean => {
      const claim = moveClaim(equal(place(layout.inputs), value), toLayout(layout));
      if (claim === null || own.length === 0) return false;
      return own.every(({ count, gives }) => count === "never" || isIn(gives)(claim));
    };
    const given = goal.args.slice(0, -1);
    const left = given.find((_, at) => isBack(place(at)));
    if (left !== undefined) return [goal, { kind: "same", left, right: result }];
    const isWhole = given.length > 1 && isBack(allOf(given.length));
    return isWhole ? [goal, { kind: "pack", place: result, items: given }] : [goal];
  });
/**
 * The steps of all alternatives together, and as if a test of each item always gave back the
 * tuple. What is found in them is only a guess.
 */
const everyStep = (body: Goal, library: Library): readonly Goal[] =>
  stepsWith({ kind: "and", goals: goalsIn(body) }, library).flatMap((goal) => {
    if (goal.kind !== "call" || typeof goal.take !== "object") return [goal];
    const [tuple, result] = [goal.args[goal.take.each], goal.args.at(-1)];
    if (tuple === undefined || result === undefined) return [goal];
    return [goal, { kind: "same", left: tuple, right: result }];
  });
/** When each way through the `if`s of a body is taken. */
const waysOf = ({ body, inputs }: Body, library: Library): readonly Way[] =>
  waysThrough(body, inputs, (goal) => holding(goal).flatMap((step) => stepsWith(step, library)));
const isIn =
  (claims: Conditions) =>
  (claim: Claim): boolean =>
    claims.some((other) => same(claim, other));

/** The steps that hold where a loop is called, also if that is inside of an `if`. */
function around(body: Goal, loop: string, library: Library): readonly Goal[] {
  const holding = (goal: Goal): readonly Goal[] => {
    if (!callsIn(goal).has(loop)) return stepsWith(goal, library);
    switch (goal.kind) {
      case "and":
        return goal.goals.flatMap(holding);
      case "once":
        return holding(goal.goal);
      case "if":
        if (callsIn(goal.thenGoal).has(loop))
          return [...stepsWith(goal.condition, library), ...holding(goal.thenGoal)];
        return holding(callsIn(goal.elseGoal).has(loop) ? goal.elseGoal : goal.condition);
      default:
        return stepsWith(goal, library);
    }
  };
  return holding(body);
}

/** Where a place of the caller, or one that is said to be the same, is in a helper. */
function inHelper(body: Goal, helper: Helper, library: Library): (at: number) => number | null {
  const goals = around(body, helper.name, library);
  const before = helper.inputs - helper.captured.length;
  return (at) => {
    const alike = equalPlaces(at, goals);
    const found = helper.captured.findIndex((given) => alike.has(given));
    return found < 0 ? null : found + before;
  };
}
/** What a loop has that is a part of something else it has: `p[1]` in `for (r: p[1]) { count[r] }`. */
function takenApart(body: Goal, helper: Helper, library: Library): Conditions {
  const goals = around(body, helper.name, library);
  const to = inHelper(body, helper, library);
  const numbers = new Map(
    goals.flatMap((goal) => (goal.kind === "literal" ? [[goal.place, goal.value] as const] : [])),
  );
  return goals.flatMap((goal) => {
    if (goal.kind !== "item") return [];
    const [tuple, result, index] = [to(goal.tuple), to(goal.result), numbers.get(goal.index)];
    if (tuple === null || result === null || index === undefined) return [];
    return [equal(place(result), { kind: "part", tuple: place(tuple), index: constant(index) })];
  });
}
/** The constants that a loop has from outside, such as the table in `x: ((1, 2), (3, 4)); x[0]`. */
function constantsFor(body: Goal, helper: Helper, library: Library): Conditions {
  const goals = around(body, helper.name, library);
  const valueOf = (at: number): Term | null => {
    const alike = equalPlaces(at, goals);
    for (const goal of goals) {
      if (goal.kind === "literal" && alike.has(goal.place)) return constant(goal.value);
      if (goal.kind === "letter" && alike.has(goal.place))
        return { kind: "letter", letter: goal.letter };
      if (goal.kind !== "pack" || !alike.has(goal.place)) continue;
      const items = goal.items.flatMap((item) => valueOf(item) ?? []);
      return items.length === goal.items.length ? { kind: "tuple", items } : null;
    }
    return null;
  };
  const before = helper.inputs - helper.captured.length;
  return helper.captured.flatMap((given, at) => {
    const value = valueOf(given);
    return value === null ? [] : [equal(place(before + at), value)];
  });
}
/** What a loop needs to take an input apart: a pair in `for (x: xs) { entry[x] }`, if entry has two parameters. */
function shapesFor({ inputs, body, item }: Helper, library: Library): Conditions {
  const goals = everyStep(body, library);
  return upTo(inputs).flatMap((input) => {
    const alike = equalPlaces(input, goals);
    // The caller has a tuple where a test has an item, so there it is about each item.
    const isItem = input === item;
    const tuple = place(isItem ? 0 : input);
    return goals.flatMap((goal) => {
      if (goal.kind !== "pack" || !alike.has(goal.place)) return [];
      const numbers = goal.items.flatMap((value, at) => {
        const places = equalPlaces(value, goals);
        const index = constant(BigInt(at));
        const isNumber = goals.some((step) => step.kind === "number" && places.has(step.place));
        return isNumber ? [integer({ kind: "part", tuple, index })] : [];
      });
      const shape = [
        ...aTuple(tuple),
        equal(length(tuple), constant(BigInt(goal.items.length))),
        ...numbers,
      ];
      return isItem ? shape.map((claim) => each(place(input), claim)) : shape;
    });
  });
}
/**
 * That a number, or each item of a tuple or of its items, is within a limit that the loop tests, itself or by what
 * it calls: `x <= 255` in `for (x: xs) { grey[x] }`, where xs is `(10, 20)`.
 */
function limitsFor(
  helper: Helper,
  definitions: readonly Definition[],
  code: readonly Relation[],
): Conditions {
  const { inputs, captured } = helper;
  const helpers = definitions.flatMap((definition) => definition.helpers);
  const isInside = ({ name }: Helper) => name === helper.name || name.startsWith(`${helper.name}.`);
  const bodies = helpers.filter(isInside).map(({ body }) => body);
  const called = new Set(bodies.flatMap((body) => [...callsIn(body)]));
  const limits = new Set(bodies.flatMap(numbersIn));
  const addLimits = (claim: Claim): void => {
    if (claim.kind === "each") addLimits(claim.item);
    if (claim.kind !== "at most") return;
    for (const side of [claim.left, claim.right])
      if (side.kind === "constant") limits.add(side.value);
  };
  for (const { name, promises } of code)
    if (called.has(name)) for (const { gives } of promises) gives.forEach(addLimits);
  // One that is proved together with the loop has no promises yet.
  for (const { name, accepts } of definitions)
    if (called.has(name)) accepts.flat().forEach(addLimits);
  if (limits.size > mostLimits) return [];
  const within = (of: Term): Conditions => [
    integer(of),
    ...[...limits].flatMap((limit) => [atMost(of, constant(limit)), atMost(constant(limit), of)]),
  ];
  const first = inputs - captured.length;
  return captured.flatMap((_, at) => {
    const of = place(first + at);
    const ofItems = within(place(0));
    const ofTheirItems = ofItems.map((claim) => each(place(0), claim));
    return [...within(of), ...[...ofItems, ...ofTheirItems].map((claim) => each(of, claim))];
  });
}
const mostLimits = 6;
const hasLimit = (claim: Claim): boolean =>
  claim.kind === "each"
    ? hasLimit(claim.item)
    : claim.kind === "at most" && [claim.left, claim.right].some(({ kind }) => kind === "constant");
/**
 * What is known of a value that a loop has from a call. In `ws := all { gen[n] }; for (w: ws) { … }`
 * each item of ws is what `gen` gives.
 */
function givenBefore(body: Goal, helper: Helper, library: Library, earlier: Earlier): Conditions {
  const to = inHelper(body, helper, library);
  return around(body, helper.name, library).flatMap((goal) => {
    if (goal.kind !== "call") return [];
    // Where each item of a tuple is tested, what the test gives is so of every item.
    const item = typeof goal.take === "object" ? goal.take.each : undefined;
    const last = item === undefined ? goal.args.at(-1) : goal.args[item];
    const result = last === undefined ? null : to(last);
    if (result === null) return [];
    const isList = goal.take === "all" || item !== undefined;
    const inputs = goal.args.length - 1;
    const callee = calleeOf(goal, library);
    const known = earlier.get(goal.callee);
    const given =
      callee !== null
        ? callee.relation.promises.map(({ gives }) => gives)
        : known === undefined
          ? []
          : [[...known.gives, ...known.found]];
    return given.flat().flatMap((claim) => {
      const moved = moveClaim(claim, (at) => {
        const own = callee === null ? at : fromLayout(callee.layout, at);
        if (own === inputs || (item !== undefined && own === item))
          return place(isList ? 0 : result);
        const input = to(goal.args[own ?? -1] ?? -1);
        return input === null ? null : place(isList ? input + 1 : input);
      });
      if (moved === null) return [];
      const about = isList ? each(place(result), moved) : moved;
      // What a loop says of its items comes back to it here, and would get deeper in every round:
      // of a list that is empty, all of it is true.
      return nesting(about) > mostNested ? [] : [about];
    });
  });
}
/** A table in a list, three lists deep, is as far as guesses go. */
const mostNested = 3;
/** Claims about the items of `r[1]` as claims about the items of the place where the body has it. */
function ofPlaces(claims: Conditions, goals: readonly Goal[]): Conditions {
  const literals = new Map(
    goals.flatMap((goal) => (goal.kind === "literal" ? [[goal.place, goal.value] as const] : [])),
  );
  const placeOf = (term: Term): number | null => {
    if (term.kind === "place") return term.place;
    if (term.kind !== "part" || term.index.kind !== "constant") return null;
    const index = term.index.value;
    const tuple = placeOf(term.tuple);
    if (tuple === null) return null;
    const alike = equalPlaces(tuple, goals);
    for (const goal of goals) {
      if (goal.kind === "pack" && alike.has(goal.place)) return goal.items[Number(index)] ?? null;
      if (goal.kind === "item" && alike.has(goal.tuple) && literals.get(goal.index) === index)
        return goal.result;
    }
    return null;
  };
  return claims.flatMap((claim) => {
    if (claim.kind !== "each") return [];
    const found = placeOf(claim.of);
    return found === null ? [] : [{ ...claim, of: place(found) }];
  });
}
/**
 * What `items(xs) := if (xs = ()) then { xs } else { int[xs[0]]; items[rest(xs)]; xs }` tests of the
 * first item. As it calls itself for the rest, that may be so of every item.
 */
function testedOfItems(goals: readonly Goal[], inputs: number, library: Library): Conditions {
  if (inputs !== 1 || !goals.some(({ kind }) => kind === "tail")) return [];
  const first = [...termsOf(goals, inputs)].filter(([, term]) => same(term, part(place(0), 0)));
  const asItem = new Map(first.map(([at]) => [at, place(0)]));
  return testedBy(goals, 0, library, termsOf(goals, 0, false, asItem));
}
/** Every goal that holds after this one, if it has an answer. */
const holding = (goal: Goal): readonly Goal[] =>
  steps(goal).flatMap((each) => (each.kind === "once" ? holding(each.goal) : [each]));
/**
 * What a body such as that of `for (r: rules) { rule[r] }` finds out about what it is given: how it
 * takes that apart, and what the functions that it calls accept and give. Nothing has to be declared
 * for it, so this is all that is known of `rules: any` in a type.
 */
function testedBy(
  goals: readonly Goal[],
  inputs: number,
  library: Library,
  terms = termsOf(goals, inputs),
): Conditions {
  return distinct(
    goals.flatMap((goal): readonly Claim[] => {
      switch (goal.kind) {
        case "pack": {
          const of = terms.get(goal.place);
          const { length: count } = goal.items;
          return of === undefined
            ? []
            : [...aTuple(of), equal(length(of), constant(BigInt(count)))];
        }
        case "number": {
          const of = terms.get(goal.place);
          return of === undefined ? [] : [integer(of)];
        }
        case "character": {
          const of = terms.get(goal.place);
          return of === undefined ? [] : [character(of)];
        }
        case "at most":
        case "below": {
          const [left, right] = [terms.get(goal.left), terms.get(goal.right)];
          if (left === undefined || right === undefined) return [];
          return [goal.kind === "at most" ? atMost(left, right) : atMost(right, left, false)];
        }
        case "call": {
          const callee = calleeOf(goal, library);
          if (callee === null || (goal.take !== undefined && typeof goal.take !== "object"))
            return [];
          const { layout, relation } = callee;
          const item = goal.take?.each;
          const claims = relation.promises.flatMap(({ count, needs, gives }) =>
            count === "never" ? [] : [...needs, ...gives],
          );
          const moved = distinct(claims).flatMap((claim) => {
            const found = moveClaim(claim, (at) => {
              const own = fromLayout(layout, at);
              const input = own === null ? undefined : goal.args[own];
              if (item !== undefined && (own === item || own === layout.inputs)) return place(0);
              const term = input === undefined ? undefined : terms.get(input);
              if (term === undefined) return null;
              return item === undefined ? term : outside(term);
            });
            return found === null ? [] : [found];
          });
          const tuple = item === undefined ? undefined : terms.get(goal.args[item] ?? -1);
          if (item === undefined) return moved;
          if (tuple === undefined) return [];
          return [...aTuple(tuple), ...moved.map((claim) => each(tuple, claim))];
        }
        default:
          return [];
      }
    }),
  ).filter((claim) => !(claim.kind === "at most" && same(claim.left, claim.right)));
}
/**
 * What a loop such as the one in `one { moves[s] }` may give: what is declared for the function
 * that it is in, and what the call gives that its result comes from. In
 * `one { best[s] | moves[s] }` there are two such calls, and what only one gives is refused.
 */
function inherited(
  { helper, definition, body, inputs }: Member,
  relied: Conditions,
  library: Library,
): Conditions {
  if (helper === undefined) return [];
  if (helper.item !== undefined) return [];
  // A search such as `one { t: plan; t[0] = name; t }` gives an index as well as t.
  const values = partsOf(helper);
  const declared =
    helper.caller === definition.name
      ? values.flatMap((value) =>
          onlyOne(definition.gives).flatMap((claim) => {
            const moved = moveClaim(claim, (at) => {
              if (at === definition.arity) return value;
              const input = helper.parameters[at];
              return input === undefined ? null : place(input);
            });
            return moved === null ? [] : [moved];
          }),
        )
      : [];
  if (helper.parts !== null) return distinct(declared);
  const goals = everyStep(body, library);
  const isResult = equalPlaces(inputs, goals);
  /** What calls give that have their result at one of these places, which is `value` here. */
  const givenAt = (places: ReadonlySet<number>, value: Term, inputAt: (at: number) => Term) =>
    goals.flatMap((goal) => {
      const callee = calleeOf(goal, library);
      if (goal.kind !== "call" || goal.take !== undefined || callee === null) return [];
      const { layout, relation } = callee;
      const result = goal.args.at(-1);
      if (result === undefined || !places.has(result)) return [];
      return relation.promises.flatMap(({ gives }) =>
        gives.flatMap((claim) => {
          const moved = moveClaim(claim, (at) => {
            const own = fromLayout(layout, at);
            if (own === layout.inputs) return value;
            const input = goal.args[own ?? -1];
            return input === undefined || input >= inputs ? null : inputAt(input);
          });
          return moved === null ? [] : [moved];
        }),
      );
    });
  // In `for (y: ys) { same(x, y) }` the call gives an item of the result, for which the places
  // of the loop are one further away.
  const ofItems = goals.flatMap((goal) => {
    if (goal.kind !== "for") return [];
    const isItem = equalPlaces(goal.item, goals);
    return [
      ...givenAt(isItem, place(0), (at) => place(at + 1)),
      ...betweenNumbers(place(0), numbersIn(body)),
    ].map((claim) => each(place(inputs), claim));
  });
  const rows = rowLengths(body, library).map((claim) => each(place(inputs), claim));
  return distinct([
    ...declared,
    ...givenAt(isResult, place(inputs), place),
    ...ofItems,
    ...rows,
    ...carriedOver(helper, goals, relied),
    ...keysOf(goals, inputs),
  ]);
}
/** What a search by a key says of what it finds: `t[0] = id` in `one { t: plan; t[0] = id; t }`. */
function keysOf(goals: readonly Goal[], inputs: number): Conditions {
  const isFound = equalPlaces(inputs, goals);
  const literals = new Map(
    goals.flatMap((goal) => (goal.kind === "literal" ? [[goal.place, goal.value] as const] : [])),
  );
  return goals.flatMap((goal) => {
    if (goal.kind !== "item" || !isFound.has(goal.tuple)) return [];
    const index = literals.get(goal.index);
    if (index === undefined) return [];
    const isKey = equalPlaces(goal.result, goals);
    const key: Term = { kind: "part", tuple: place(inputs), index: constant(index) };
    return upTo(inputs).flatMap((input) => (isKey.has(input) ? [equal(key, place(input))] : []));
  });
}
/** Every value that this one is made of, two tuples deep, and the places that hold it. */
function fieldsOf(root: number, goals: readonly Goal[]) {
  const literals = new Map(
    goals.flatMap((goal) => (goal.kind === "literal" ? [[goal.place, goal.value] as const] : [])),
  );
  const fields = (
    places: ReadonlySet<number>,
    value: Term,
    deep: number,
  ): readonly { readonly places: ReadonlySet<number>; readonly value: Term }[] => {
    if (deep === 0) return [{ places, value }];
    const inside = goals.flatMap((goal) => {
      if (goal.kind === "pack" && places.has(goal.place))
        return goal.items.map((item, at) => [item, at] as const);
      const index = goal.kind === "item" ? literals.get(goal.index) : undefined;
      if (goal.kind !== "item" || index === undefined || !places.has(goal.tuple)) return [];
      return [[goal.result, Number(index)] as const];
    });
    return [
      { places, value },
      ...inside.flatMap(([item, at]) =>
        fields(equalPlaces(item, goals), part(value, at), deep - 1),
      ),
    ];
  };
  return fields(equalPlaces(root, goals), place(0), 2);
}
/**
 * What is so of a part of an item, where the loop puts that part into an item of its result: q and p are
 * numbers in `for ((_, q, p) = cart[i: int]) { (q, p) }`.
 */
function carriedOver(helper: Helper, goals: readonly Goal[], relied: Conditions): Conditions {
  const { tuple, inputs } = helper;
  if (tuple === null) return [];
  const known = relied.flatMap((claim) =>
    claim.kind === "each" && same(claim.of, place(tuple)) ? [claim.item] : [],
  );
  const from = goals.flatMap((goal) =>
    goal.kind === "item" && equalPlaces(tuple, goals).has(goal.tuple)
      ? fieldsOf(goal.result, goals)
      : [],
  );
  const to = goals.flatMap((goal) => (goal.kind === "for" ? fieldsOf(goal.item, goals) : []));
  return to.flatMap(({ places, value }) => {
    const isNumber = goals.some((goal) => goal.kind === "number" && places.has(goal.place));
    const sources = from.filter((each) => [...each.places].some((at) => places.has(at)));
    const claims = [
      ...(isNumber ? [integer(value)] : []),
      ...sources.flatMap((each) =>
        propertiesOf(each.value, known).map((property) => has(value, property)),
      ),
    ];
    return claims.map((claim) => each(place(inputs), claim));
  });
}
/** What a loop such as `for (x: xs) { (x[0], x[1]) }` makes: here the length of an item is 2. */
function rowLengths(body: Goal, library: Library): Conditions {
  const goals = everyStep(body, library);
  return goals.flatMap((goal) => {
    if (goal.kind !== "for") return [];
    const isItem = equalPlaces(goal.item, goals);
    return goals.flatMap((step) =>
      step.kind === "pack" && isItem.has(step.place)
        ? [equal(length(place(0)), constant(BigInt(step.items.length)))]
        : [],
    );
  });
}
const helperCounts: readonly Count[] = ["succeeds", "decides", "iterates"];
/** Every choice of one item from each list, but no more than `most`. */
function choices<T>(lists: readonly (readonly T[])[], most: number): readonly (readonly T[])[] {
  let chosen: readonly (readonly T[])[] = [[]];
  for (const list of lists)
    chosen = chosen.flatMap((some) => list.map((each) => [...some, each])).slice(0, most);
  return chosen;
}
/** With more numbers in a program there would be too much to try. */
const mostNumbers = 5;
const isCallOf = (goal: Goal, name: string): boolean =>
  goal.kind === "call" && goal.callee === name;
const measuresOf = (
  { name, arity, accepts, body }: Definition,
  library: Library,
): ReturnType<typeof measures> => {
  const numbers = [...new Set(numbersIn(body))];
  const looked = lookups(everyStep(body, library), arity).map(([{ place: of, path }, index]) => {
    const tuple = path.reduce<Term>((term, at) => part(term, Number(at)), place(of));
    return [tuple, place(index)] as const;
  });
  const needs = common(accepts);
  const some = numbers.length > mostNumbers ? [] : numbers;
  const isTwice = everyStep(body, library).filter((goal) => isCallOf(goal, name)).length > 1;
  return [...measures(arity, needs, some, looked), ...(isTwice ? towards(arity, needs, some) : [])];
};
/**
 * Measures for a group. A function and the loops in it get smaller together
 * by what the function gets smaller by; within that, a function comes before
 * its loops, and a loop before those inside it; and a loop goes to its end.
 */
function groupMeasures(
  members: readonly Member[],
  library: Library,
): readonly (readonly (readonly Term[])[])[] {
  const [only] = members;
  if (members.length === 1 && only !== undefined) {
    const { helper, definition } = only;
    if (!callsIn(only.body).has(only.name)) return [[[]]];
    if (helper !== undefined) return [[[remaining(helper)]]];
    return measuresOf(definition, library).map((measure) => [measure]);
  }
  const functions = members.filter(({ helper }) => helper === undefined);
  const depthOf = (helper: Helper): number => helper.name.split(".").length;
  const deepest = Math.max(
    0,
    ...members.map(({ helper }) => (helper === undefined ? 0 : depthOf(helper))),
  );
  const lists = functions.map(({ definition }) =>
    measuresOf(definition, library).filter(({ length }) => length === 1),
  );
  // Functions that call each other mostly take the same kind of thing, and make it smaller.
  const [measuresOfFirst = []] = lists;
  const alike = measuresOfFirst.flatMap((_, at) => {
    const chosen = lists.flatMap((list) => list.slice(at, at + 1));
    return chosen.length === lists.length ? [chosen] : [];
  });
  const shared = distinct([...alike, ...choices(lists, 40)]);
  const orders = functions.length > 1 ? [functions, [...functions].reverse()] : [functions];
  return orders.flatMap((order) =>
    shared.map((chosen) =>
      members.map(({ helper, name, definition }) => {
        const owner = functions.findIndex((each) => each.definition === definition);
        const [main = constant(0n)] = chosen[owner] ?? [];
        if (helper === undefined) {
          const rank = deepest + 1 + order.findIndex((each) => each.name === name);
          return [main, constant(BigInt(rank)), constant(0n)];
        }
        // A test of an item has that item where the function has the tuple, and it is smaller.
        const isTest = helper.item !== undefined && helper.caller === definition.name;
        const inTest = isTest ? inHelper(definition.body, helper, library) : null;
        const moved = moveTerm(main, (at) => {
          const found = inTest === null ? helper.parameters[at] : inTest(at);
          return found === undefined || found === null ? null : place(found);
        });
        const own = helper.tuple === null ? constant(0n) : size(place(helper.tuple));
        const rank = constant(BigInt(deepest - depthOf(helper)));
        return [moved ?? own, rank, remaining(helper)];
      }),
    ),
  );
}

/** How to divide what is proved into cases. */
interface Split {
  /** Prove loops in two parts, around one of the possible places. */
  readonly loops: 0 | 1 | null;
  /** Prove functions apart for empty and other tuples. */
  readonly functions: boolean;
  /** Say apart what is so of a tuple with items, if a type that calls itself accepts it. */
  readonly types: boolean;
  /** Say apart what is so for each way through the `if`s of a function that calls itself. */
  readonly ways: boolean;
  /** How deep inside a value to look into claims about the program's types. */
  readonly depths: Depths;
  /** Prove only what is declared, without any guesses. */
  readonly isBare?: true;
  /**
   * A number of which the side from 0 up is proved first. The other side may then hand over to it, as in
   * `if (n < 0) then { "-" + show[0 - n] } else { … show[n / 10] … }`, where nothing gets smaller.
   */
  readonly side?: Term;
}
/** How deep types and calls are looked into, as a relation says it. */
interface Depths {
  readonly depth: number;
  readonly callsDepth: number;
}
const shallow: Depths = { depth: 1, callsDepth: 0 };
const whole: Split = { loops: null, functions: false, types: false, ways: false, depths: shallow };
/** The length of a tuple less an index, if that is what gets smaller. */
const leftOver = ([term]: readonly Term[]): Left | null =>
  term?.kind === "arithmetic" &&
  term.operator === "-" &&
  term.left.kind === "length" &&
  term.right.kind === "place"
    ? { ...term, index: term.right, end: term.left }
    : null;
type Left = Term & { readonly index: Term; readonly end: Term };
/** What a function gives for an index that is in the tuple or just after it. */
function upToTheEnd(whole: Case, { index, end }: Left, arity: number): Case {
  const left = minus(end, index);
  const amounts = [place(arity), length(place(arity))];
  const found = amounts.flatMap((amount) => [atMost(amount, left), atMost(left, amount)]);
  return {
    ...whole,
    needs: [...whole.needs, atMost(index, end)],
    found: [...whole.found, ...found],
  };
}
/** How many measures a message is worth. */
const mostMeasures = 4;
/** Find counts, facts and a measure for members that call each other. */
function proveGroup(
  library: Library,
  members: readonly Member[],
  needs: Needs,
  split: Split,
): Checked {
  const types = typesOf(library.code);
  const recursive = recursiveTypes(library.code);
  // A goal with one answer at most does not need a helper for its answers.
  const counts = new Map(
    members.map(({ name, helper }) => [name, helper?.result === "answers" ? 2 : 0]),
  );
  const proposalsFor = (measure: readonly (readonly Term[])[], withGuesses: boolean) =>
    members.map((member, at): Proposal => {
      const { definition, helper, name } = member;
      if (helper === undefined) {
        const { arity, count, takesAnything = false } = definition;
        // One that has an answer for what it accepts, such as `bit(b := (0 | 1)) := b`, may
        // have none for what else it is given as a type.
        const isDeclared = !takesAnything || count === "succeeds";
        const accepts = isDeclared ? definition.accepts : [[]];
        const gives = onlyOne(definition.gives);
        const caseOf = (accepted: Conditions, given: Count): Case => {
          // A type that it calls may be its declared range, which callers may ask for.
          const calls = callsIn(member.body);
          const wider = takesAnything && definition.recursive ? recursive : [];
          const called = [
            ...types.filter(
              ({ name: each }) => calls.has(each) && !wider.some((type) => type.name === each),
            ),
            ...wider,
          ];
          const result = place(arity);
          const guessed = withGuesses
            ? [
                ...guesses(arity, accepted, result, isIn(gives)(integer(result, false))),
                // It is allowed to have no answer, but that is seldom meant.
                ...(given === "succeeds" ? [] : [impossible]),
                ...ofTypes(result, called),
                ...aboutParts(arity, accepted, gives),
                // Of what a type gives back this is known, and of what has such a type as well. To say it
                // once more would only take time.
                ...(takesAnything || gives.some(({ kind }) => kind === "accepted")
                  ? []
                  : [
                      ...aboutWritten(result, writtenLength(member.body, arity), accepted),
                      ...aboutTable(result, member.body),
                    ]),
                ...betweenNumbers(result, numbersIn(member.body)),
                // `rest(xs) := all { i: int; i > 0; xs[i] }`, and what gives back such a rest.
                ...(goalsIn(member.body).some(({ kind }) => kind === "tail")
                  ? upTo(arity).map((at) => equal(result, { kind: "rest", of: place(at) }))
                  : []),
                ...(takesAnything && definition.recursive
                  ? testedOfItems(goalsIn(member.body), arity, library)
                  : []
                ).map((claim) => each(result, claim)),
                ...definition.helpers
                  .flatMap((loop) => rowLengths(loop.body, library))
                  .map((claim) => each(result, claim)),
              ]
            : [];
          const found = guessed.filter((guess) => !gives.some((claim) => same(claim, guess)));
          return { needs: accepted, count: given, gives, found };
        };
        const declared = (
          split.functions ? accepts.flatMap((each) => byEmptiness(arity, each)) : accepts
        ).map((each) => caseOf(each, count));
        // That `book(m, ms)` starts with m or with ms[0], whichever is earlier, is two facts.
        const ofWays =
          split.ways && withGuesses && !takesAnything && definition.recursive
            ? accepts.flatMap((each) =>
                waysOf(member, library).map((way) => {
                  const { found, ...rest } = caseOf([...each, ...way.needs], count);
                  return { ...rest, found: distinct([...found, ...way.found]) };
                }),
              )
            : [];
        const asType = takesAnything && isDeclared ? [caseOf([], "decides")] : [];
        // `sorted[rest]; if (rest = ()) then { xs } else { first <= rest[0]; xs }` needs that rest[0] is a
        // number, which is so only where there is one. All that the body tests anywhere is a guess.
        const ofItems =
          split.types && withGuesses && takesAnything && definition.recursive
            ? upTo(Math.min(arity, 1)).map((at) => {
                const filled = [
                  ...aTuple(place(at)),
                  atMost(length(place(at)), constant(0n), false),
                ];
                const { found, ...rest } = caseOf(filled, "decides");
                const tested = testedBy(goalsIn(member.body), arity, library);
                return { ...rest, found: distinct([...found, ...tested]) };
              })
            : [];
        // Callers use the first that fits. With a case for each side of a die, a hand of five
        // would be looked at in 6 * 6 * 6 * 6 * 6 ways.
        // `size(xs, i) := if (xs[i]) then { 1 + size(xs, i + 1) } else { 0 }` counts what is left
        // of xs, `length of xs - i`, but not for an i that is further than the end.
        const left = withGuesses && accepts.length === 1 ? leftOver(measure[at] ?? []) : null;
        const inside = left === null ? [] : declared.map((each) => upToTheEnd(each, left, arity));
        const cases =
          accepts.length > 1
            ? [...ofWays, ...ofItems, ...asType, ...declared]
            : [...ofWays, ...ofItems, ...inside, ...declared, ...asType];
        const { side } = split;
        const ranked =
          side === undefined
            ? cases
            : [
                ...accepts.map((each) => ({
                  ...caseOf([...each, atMost(constant(0n), side)], count),
                  rank: 0,
                })),
                ...cases.map((each) => ({ ...each, rank: 1 })),
              ];
        const ways = rejections(accepts);
        const isTried =
          withGuesses && count !== "never" && ways !== null && ways.length <= mostRejections;
        const rejected = isTried ? ways : [];
        return { member, cases: ranked, rejected, measure: measure[at] ?? [] };
      }
      const relied = needs.get(name) ?? [];
      const apart =
        split.loops === null
          ? undefined
          : splits(helper, relied)
              .slice(0, split.loops + 1)
              .at(-1);
      const count = helperCounts[counts.get(name) ?? 0] ?? "iterates";
      const { item } = helper;
      const declared = definition.accepts.flat();
      const hoped =
        item === undefined || helper.caller !== definition.name
          ? []
          : aboutItem(
              ofPlaces(declared, stepsWith(definition.body, library)),
              item,
              inHelper(definition.body, helper, library),
            );
      const properties = propertiesIn([...declared, ...onlyOne(definition.gives)]);
      const found = withGuesses
        ? distinct([
            ...helperGuesses(helper, relied, types, hoped, properties),
            ...inherited(member, relied, library),
            ...(helper.result === "answers" && helper.parts === null
              ? aboutWritten(
                  place(member.inputs),
                  writtenLength(member.body, member.inputs),
                  relied,
                )
              : []),
            // What is declared of the item says as much, with fewer facts.
            ...(item !== undefined && hoped.length === 0
              ? testedBy(holding(member.body), member.inputs, library)
              : []),
          ]).filter((claim) => !shapeOf(helper).some((other) => same(claim, other)))
        : [];
      const sides =
        apart === undefined
          ? [relied]
          : [
              [...relied, atMost(place(0), apart), atMost(remaining(helper), constant(0n), false)],
              [...relied, atMost(place(0), apart), atMost(remaining(helper), constant(0n))],
              [...relied, atMost(place(0), apart, false)],
            ];
      const cases = sides.map((side) => ({ needs: side, count, gives: shapeOf(helper), found }));
      return { member, cases, rejected: [], measure: measure[at] ?? [] };
    });
  /** Expect fewer answers from a helper only if that is what fails. */
  const weaken = ({ refusals }: Checked): boolean => {
    const broken = refusals.filter(
      ({ complaint: { reason }, member }) =>
        reason === "BrokenEffect" && (counts.get(member) ?? 2) < 2 && isHelper(member),
    );
    for (const { member } of broken) counts.set(member, (counts.get(member) ?? 0) + 1);
    return broken.length > 0;
  };
  const isHelper = (name: string) =>
    members.some((member) => member.name === name && member.helper !== undefined);
  const settle = (
    measure: readonly (readonly Term[])[],
    withGuesses: boolean,
    depths = split.depths,
  ): Checked => {
    for (;;) {
      const checked = check(library, proposalsFor(measure, withGuesses), depths);
      if (!weaken(checked)) return checked;
    }
  };

  // Try first the measures that work without any facts about results.
  // To look into calls takes long for a measure that is of no use, so do without it here.
  const quick = groupMeasures(members, library).map((measure) => {
    const { refusals } = settle(measure, false, { ...split.depths, callsDepth: 0 });
    const smaller = refusals.every(({ complaint: { reason } }) => reason !== "NotSmaller");
    return { measure, smaller };
  });
  const useful = quick.filter(({ smaller }) => smaller);
  const isEnough = split.depths.callsDepth > 0 && useful.length > 0;
  const tried = isEnough ? useful : [...useful, ...quick.filter(({ smaller }) => !smaller)];
  let refused: Checked | undefined;
  const others: Refusal[] = [];
  for (const { measure } of tried.slice(0, 12)) {
    const checked = settle(measure, split.isBare !== true);
    if (checked.refusals.length === 0) return checked;
    // Then the reason is another one, which no other measure takes away.
    const isSmaller = checked.refusals.every(
      ({ complaint: { reason } }) => reason !== "NotSmaller",
    );
    // Among failures, a measure that works says more than one that does not.
    if (refused === undefined || isSmaller) {
      others.push(...(refused?.refusals ?? []));
      refused = checked;
    } else others.push(...checked.refusals);
    if (isSmaller) break;
  }
  if (refused === undefined) throw new Error("No measure was tried.");
  const waysIn = (name: string): readonly Conditions[] => {
    const member = members.find((each) => each.name === name);
    return member === undefined || member.helper !== undefined
      ? []
      : waysOf(member, library).map((way) => way.needs);
  };
  const isAlone = members.length === 1;
  const refusals = refused.refusals.map((each) => {
    const measures = isAlone ? tried.map(({ measure }) => measure[0] ?? []) : [];
    return {
      ...each,
      others,
      ways: waysIn(each.member),
      measures: measures.slice(0, mostMeasures),
    };
  });
  return { ...refused, refusals };
}

/**
 * A function parameter, as a relation that is known by its type alone. Where calls are looked into,
 * its body is too, and one without answers would prove anything. So it calls itself with what it
 * is given, which says nothing new.
 */
function assumedRelation({ name, arity, accepts, count, gives }: Assumed): Relation {
  const promises = accepts.map((needs): CorePromise => ({
    inputs: patternOf(arity),
    needs,
    count,
    gives: onlyOne(gives),
    measure: [],
  }));
  return { name, promises, body: { kind: "call", callee: name, args: upTo(arity + 1) } };
}

interface Proved {
  readonly proofs: readonly Proof[];
  readonly library: Library;
}
const failed = ({ proofs }: Proved): boolean =>
  proofs.some(({ outcome }) => outcome.kind === "refused");
const isWithoutEnd = ({ proofs }: Proved): boolean =>
  proofs.some(
    ({ outcome }) => outcome.kind === "refused" && outcome.complaint.reason === "TooDeep",
  );
/**
 * What a specialised function is given besides its arguments has no type. Try
 * integers, then tuples, then anything, for each such value.
 */
function kinds(definitions: readonly Definition[]): readonly (readonly Definition[])[] {
  const total = definitions.reduce((sum, { special }) => sum + (special?.captured ?? 0), 0);
  const each = [(at: number) => [integer(place(at))], (at: number) => aTuple(place(at))];
  const values = Array.from({ length: total }, () => [...each, () => []]);
  return choices<(at: number) => Conditions>(values, 27).map((chosen) => {
    let next = 0;
    return definitions.map((definition) => {
      const { special, arity, accepts } = definition;
      if (special === undefined || special.captured === 0) return definition;
      const claims = upTo(special.captured).flatMap(
        (at) => chosen[next++]?.(arity - special.captured + at) ?? [],
      );
      return { ...definition, accepts: accepts.map((known) => [...known, ...claims]) };
    });
  });
}
function proveAny(
  definitions: readonly Definition[],
  before: Library,
  proved: ReadonlyMap<string, Definition>,
): Proved {
  let first: Proved | undefined;
  for (const each of kinds(definitions)) {
    const next = proveTogether(each, before, proved);
    if (!failed(next)) return next;
    first ??= next;
  }
  if (first === undefined) throw new Error("No kinds were tried.");
  return first;
}
/** Prove functions that are defined together, with their helpers. */
function proveTogether(
  definitions: readonly Definition[],
  before: Library,
  proved: ReadonlyMap<string, Definition>,
): Proved {
  const called = new Set(membersOf(definitions).flatMap(({ body }) => [...callsIn(body)]));
  const mentioned = typesIn(definitions);
  const hasTypes = before.code.some(
    ({ name, tests }) =>
      tests !== undefined &&
      (called.has(name) ||
        [...tests.keys()].some((test) => called.has(test) || mentioned.has(test))),
  );
  // A colour in an item in a list in a shop, `s[1][0][0]`, is three deep in the shop.
  const deeper = (hasTypes ? [2, 3] : []).map((depth): Split => ({
    ...whole,
    depths: { ...shallow, depth },
  }));
  // `for (e: pairs) { set sum = sum + e[1] }` may fail as far as the text says, but for the type of
  // its items it never does. Nobody can declare that of a loop, so it is tried.
  const sure = definitions.map((each): Definition =>
    each.count === "decides" && loopOf(each.name) !== null ? { ...each, count: "succeeds" } : each,
  );
  if (sure.some((each, at) => each !== definitions[at]))
    for (const split of [whole, ...deeper]) {
      const next = proveWith(sure, before, split);
      if (!failed(next)) return next;
    }
  let first = proveWith(definitions, before, whole);
  if (!failed(first)) return first;
  // Nothing else helps where a function that is called has no proof.
  const isBlocked = ({ outcome }: Proof): boolean =>
    outcome.kind === "refused" && isWithoutCallee(outcome, [...called], before);
  if (first.proofs.some(isBlocked)) return first;
  if (definitions.some(({ takesAnything, recursive }) => takesAnything === true && recursive)) {
    const next = proveWith(definitions, before, { ...whole, types: true });
    if (!failed(next)) return next;
  }
  for (const split of deeper) {
    const next = proveWith(definitions, before, split);
    if (!failed(next)) return next;
  }
  const isRecursive = definitions.some(
    ({ recursive, takesAnything }) => recursive && takesAnything !== true,
  );
  if (isRecursive) {
    const next = proveWith(definitions, before, { ...whole, ways: true });
    if (!failed(next)) return next;
  }
  for (const side of sidesOf(definitions, first)) {
    const next = proveWith(definitions, before, { ...whole, side });
    if (!failed(next)) return next;
  }
  if (definitions.some(({ helpers }) => helpers.length > 0))
    for (const loops of [0, 1] as const) {
      const next = proveWith(definitions, before, { ...whole, loops });
      if (!failed(next)) return next;
    }
  // Say more of the functions that it calls: a second relation with the same
  // name and body takes the place of the first in what comes after it.
  // What a type calls has to stay the same relation for what the type says to be about it.
  const asTypes = [...proved.values()].filter(({ takesAnything }) => takesAnything === true);
  const inTypes = new Set(
    asTypes.flatMap((each) => membersOf([each]).flatMap(({ body }) => [...callsIn(body)])),
  );
  let library = before;
  for (const name of called) {
    const callee = proved.get(name);
    if (callee === undefined || callee.takesAnything === true || inTypes.has(name)) continue;
    const better = proveWith([callee], library, { ...whole, loops: 0, functions: true });
    if (!failed(better)) ({ library } = better);
  }
  if (library !== before) {
    const next = proveWith(definitions, library, whole);
    if (!failed(next)) return next;
  }
  // What a function promises may not be all that matters: that `left(xs)` counts the zeros of
  // xs is only in its body. This looks at far more cases, so it comes last, and only where the
  // author has said something with such a function.
  if ((saysMore(definitions, called, proved) || speakOfJoins(definitions)) && isLookedInto()) {
    // That the reverse of a join is the join of the reverses takes seconds to prove, and to find out
    // what else may be so of the result takes minutes. So that comes after, with a part of the time.
    for (const { cases, depths } of fewCases)
      for (const callsDepth of depths) {
        const split = { ...whole, depths: { ...shallow, callsDepth } };
        const bare = withFewCases(cases, () =>
          proveWith(definitions, before, { ...split, isBare: true }),
        );
        if (failed(bare)) continue;
        const more = withinShare(shareOfMore, () =>
          within(mostQuestions, () => proveWith(definitions, before, split)),
        );
        return more === null || failed(more) ? bare : more;
      }
    // `repeat(runs[0][0] + 1, x)` has an argument that is three steps from a known value.
    for (const callsDepth of [1, 2, 3, 4]) {
      const split = { ...whole, depths: { ...shallow, callsDepth } };
      const next = proveWith(definitions, before, split);
      if (!failed(next)) return next;
      // Of what is left to prove, this one says more, unless it found no end.
      if (!isWithoutEnd(next)) first = next;
      if (!isRecursive) continue;
      const apart = proveWith(definitions, before, { ...split, ways: true });
      if (!failed(apart)) return apart;
    }
  }
  return first;
}
/** The numbers of which each side may have to be proved for itself: see `Split`. */
function sidesOf(definitions: readonly Definition[], { proofs }: Proved): readonly Term[] {
  const [only, ...others] = definitions;
  if (only === undefined || others.length > 0) return [];
  if (only.takesAnything === true || only.accepts.length !== 1) return [];
  const isEndless = proofs.some(
    ({ outcome }) => outcome.kind === "refused" && outcome.complaint.reason === "NotSmaller",
  );
  const needs = common(only.accepts);
  const has = (wanted: Claim): boolean => needs.some((claim) => same(claim, wanted));
  const isOpen = (of: Term): boolean => has(integer(of)) && !has(atMost(constant(0n), of));
  return isEndless ? upTo(only.arity).map(place).filter(isOpen) : [];
}
/**
 * To fail at one depth takes longer than to succeed at the next, so look at few cases of each first.
 * What one level proves two do too, mostly with fewer cases.
 */
const fewCases = [
  { cases: 200, depths: [2, 1] },
  { cases: 1_000, depths: [2, 1] },
  { cases: 3_000, depths: [2, 1, 3, 4] },
];
/** Whether a type here speaks of `a + b` for tuples. Only these checks use equations between such. */
function speakOfJoins(definitions: readonly Definition[]): boolean {
  const hasJoin = (part: unknown): boolean =>
    typeof part === "object" &&
    part !== null &&
    (("kind" in part && part.kind === "join") || Object.values(part).some(hasJoin));
  return definitions.some(({ accepts, gives }) => hasJoin([accepts, gives]));
}
/** The part of the time that it is worth to say more of what is proved already. */
const shareOfMore = 1 / 4;
/**
 * Whether a type of these, or of what they call, runs an ordinary function: `fewer(xs)` runs `left`.
 * The body of that function may be part of the type already, so its source is asked as well.
 */
function saysMore(
  definitions: readonly Definition[],
  called: ReadonlySet<string>,
  proved: ReadonlyMap<string, Definition>,
): boolean {
  const callees = [...called].flatMap((name) => proved.get(name) ?? []);
  const reached = new Set([...called, ...typesIn([...definitions, ...callees])]);
  // A type calls only itself and earlier ones.
  for (const type of [...proved.values()].reverse()) {
    if (type.takesAnything !== true || !reached.has(type.name)) continue;
    for (const name of [...calledBy(type), ...freeVariables(type.lambda)]) {
      const callee = proved.get(name);
      if (callee !== undefined && callee.takesAnything !== true) return true;
      reached.add(name);
    }
  }
  return false;
}
/**
 * With what the functions take for granted of their function parameters. One that is proved once more,
 * to say more of it, is not yet in the relation that it was in before, and neither are its loops.
 */
const withAssumed = (definitions: readonly Definition[], { links, code }: Library): Library => ({
  links: withoutAny(
    links,
    membersOf(definitions).map(({ name }) => name),
  ),
  code: [...definitions.flatMap(({ assumed }) => assumed.map(assumedRelation)), ...code],
});
const withoutAny = (links: Links, names: readonly string[]): Links =>
  new Map([...links].filter(([name]) => !names.includes(name)));
/** Members that call each other, those that are called first. */
const groupsOf = (definitions: readonly Definition[]): readonly (readonly Member[])[] =>
  connected(membersOf(definitions), ({ body }) => callsIn(body));
/**
 * Functions for which there is no proof, and why. They promise nothing, so what calls them
 * is refused, unless it is proved by running them. And they can be run to look for a call that goes wrong.
 */
function unproved(
  definitions: readonly Definition[],
  before: Library,
  why: (definition: Definition) => string = () => tooLong,
): Proved {
  let library = withAssumed(definitions, before);
  const proofs: Proof[] = [];
  for (const members of groupsOf(definitions)) {
    const { layouts, links, name, body } = joined(members, library.links);
    library = { code: [{ name, promises: [], body }, ...library.code], links };
    for (const [at, { helper, definition }] of members.entries()) {
      const layout = layouts[at];
      if (helper !== undefined || layout === undefined) continue;
      const outcome = withLastRefusal(definition, why(definition));
      proofs.push({ name: definition.name, definition, code: library.code, layout, outcome });
    }
  }
  return { proofs, library };
}
/** Why each function was refused last, to say so if the time is over before there is an answer. */
const lastRefusal = new Map<Expression, Refusal>();
function withLastRefusal({ lambda }: Definition, what: string): Outcome {
  const refusal = what === tooLong ? lastRefusal.get(lambda) : undefined;
  return { kind: "unsupported", what, ...(refusal === undefined ? {} : { refusal }) };
}
function proveWith(definitions: readonly Definition[], before: Library, split: Split): Proved {
  const known = withAssumed(definitions, before);
  const groups = groupsOf(definitions);
  // What one helper finds can be what the next relies on, so go round until
  // no helper learns anything new.
  let earlier: Earlier = new Map();
  let last: string | undefined;
  for (;;) {
    const needs = helperNeeds(definitions, known, earlier);
    const now = textOf([...needs]);
    let library = known;
    const refusals: Refusal[] = [];
    const proofs: Proof[] = [];
    const learnt = new Map<string, Case>();
    for (const group of groups) {
      const { relation, results, refusals: more } = proveGroup(library, group, needs, split);
      refusals.push(...more);
      const links = new Map(library.links);
      for (const { member, layout } of results) links.set(member.name, layout);
      library = { code: [relation, ...library.code], links };
      for (const { member, layout, cases, enough, measure } of results) {
        const { name, helper, definition } = member;
        // What holds in both parts of a loop is what callers may expect.
        const [only] = cases;
        if (more.length === 0 && helper !== undefined && only !== undefined)
          learnt.set(name, { ...only, found: common(cases.map(({ found }) => found)) });
        if (helper !== undefined) continue;
        const [refusal] = refusals;
        if (refusal !== undefined && !isWithoutCallee(refusal, [...callsIn(member.body)], before))
          lastRefusal.set(definition.lambda, refusal);
        const outcome: Outcome =
          refusal === undefined
            ? { kind: "proved", cases, enough, measure, outside: [] }
            : { kind: "refused", ...refusal };
        proofs.push({ name, definition, code: library.code, layout, outcome });
      }
    }
    if (refusals.length === 0 || now === last) {
      if (refusals.length === 0) return { proofs, library };
      // What is refused has no promise, so nothing that calls it is proved.
      const added = library.code.length - known.code.length;
      const code = library.code.map((each, at) => (at < added ? { ...each, promises: [] } : each));
      return { proofs, library: { ...library, code } };
    }
    last = now;
    earlier = learnt;
  }
}

/**
 * A type has to end for every value, so that what it accepts is well defined.
 * Its body checks its own parameters, so it can be given anything. Functions
 * that call each other are proved to be types together, with their loops.
 */
function proveTypes(
  definitions: readonly Definition[],
  wanted: ReadonlySet<string>,
  before: Library,
  proved: ReadonlyMap<string, Definition>,
): Proved | null {
  const asTypes = definitions.map((each) =>
    wanted.has(each.name) ? { ...each, takesAnything: true } : each,
  );
  const { proofs, library } = proveTogether(asTypes, before, proved);
  for (const { definition, outcome } of proofs) {
    if (outcome.kind !== "proved" || definition === undefined) return null;
    if (definition.takesAnything !== true) continue;
    const { arity, lambda, special } = definition;
    if (
      arity - (special?.captured ?? 0) === 1 &&
      returnsArgument(lambda) &&
      !proofs.some((proof) => proof.definition === definition && givesBack(proof, place(0)))
    )
      return null;
  }
  const added = library.code.length - before.code.length;
  const code = library.code.map((relation, at) => {
    if (at >= added) return relation;
    const parts = [...library.links].filter(([, layout]) => layout.relation === relation.name);
    return { ...relation, tests: new Map(parts) };
  });
  const older = library.code.length;
  return {
    proofs: proofs.map((proof) => ({ ...proof, code: code.slice(older - proof.code.length) })),
    library: { ...library, code },
  };
}

/** Whether a function is proved to give back this, of what it is given. */
const givesBack = ({ definition, outcome }: Proof, given: Term): boolean => {
  if (outcome.kind !== "proved" || definition === undefined) return false;
  const returned = equal(place(definition.arity), given);
  return (
    outcome.cases.length > 0 &&
    outcome.cases.every(({ found }) => found.some((claim) => same(claim, returned)))
  );
};
/**
 * A loop such as `for (k: kids) { tree[k] }` was taken to give `kids` itself,
 * as `tree` looks like a function that gives back its argument. Find a loop
 * for which that is not proved. In a function that calls itself, the loop's
 * calls are smaller, so the proof may use what it shows: this is induction.
 */
function unprovedLoop(
  proofs: readonly Proof[],
  earlier: ReadonlyMap<string, Proof>,
): string | null {
  const known = new Map([...earlier, ...proofs.map((proof) => [proof.name, proof] as const)]);
  for (const { definition, outcome } of proofs) {
    if (definition === undefined || outcome.kind !== "proved") continue;
    const own = new Set(definition.helpers.map(({ name }) => name));
    for (const { body } of membersOf([definition]))
      for (const [callee, at] of returningIn(body)) {
        // A test that was made for a loop gives back its item by the way it is made.
        if (own.has(callee)) continue;
        const proof = known.get(callee);
        if (proof === undefined || !givesBack(proof, place(at))) return callee;
      }
  }
  return null;
}

/**
 * Prove as well that the types of a function accept nothing else than what was
 * read. So nothing depends on how they were read: the code runs them. If
 * too little were said to be accepted, some other call would get past them.
 */
function withRest(proof: Proof, library: Library, known: ReadonlyMap<string, Definition>): Proof {
  const { name, outcome, definition } = proof;
  const types = definition?.types;
  if (outcome.kind !== "proved" || definition === undefined || types === undefined) return proof;
  const unsupported = (what: string): Proof => ({
    name,
    code: [],
    outcome: { kind: "unsupported", what },
  });
  const ways = rejections(definition.accepts);
  if (ways === null) return unsupported("a type with this many alternatives");
  const proveFor = (accepts: readonly Conditions[]): Proved => {
    const rest: Definition = { ...types, accepts, count: "never", gives: [[]] };
    return proveTogether([rest], library, known);
  };
  const tried = within(mostQuestions, () => {
    const together = proveFor(ways);
    return failed(together) ? ways.map((way) => proveFor([way])) : [together];
  });
  if (tried === null) return { ...proof, outcome: { kind: "unsupported", what: tooLong } };
  const proofs = tried.flatMap((each) => each.proofs);
  for (const each of proofs)
    if (each.outcome.kind === "refused")
      return { ...each, name, definition, outcome: { ...each.outcome, isOutside: true } };
  return { ...proof, outcome: { ...outcome, outside: proofs.map(({ code }) => code) } };
}

export const tooLong = "it takes too long to find a proof";
/** What the program with its tables as functions may take of the time. */
const ofTables = 1 / 2;
/** The largest program that was proved so far asked about 600. */
const mostQuestions = 3_000;
/**
 * Every top-level function of a program, those it uses first, then the program.
 * What is said to be proved here is approved by the check that the theorem is about.
 * `searched` is told what the search found for each function, before that is approved.
 */
export function proveProgram(
  source: string | Expression,
  misread?: Misread,
  searched: (proof: Proof) => void = () => {},
): readonly Proof[] {
  const program = withGuards(typeof source === "string" ? withoutVars(parse(source)) : source);
  // The Machine runs no program with a name that nothing binds, so there is nothing to prove.
  validateScope(program);
  useLetters(mentionsLetters(program));
  // To look a table up as what is known of its rows is much faster, so that comes first. Where it takes
  // the values themselves, the program is tried as it is written.
  const shorter = withTables(program);
  let proofs: readonly Proof[] =
    shorter === null
      ? []
      : withinShare(ofTables, () => searchRounds(shorter, misread, searched)).filter(
          ({ name }) => !isTable(name),
        );
  const others = function* (): Generator<Expression> {
    yield program;
    if (typeof source === "string") yield* withNarrowVars(parse(source)).map(withGuards);
  };
  for (const other of others()) {
    if (proofs.length > 0 && (unprovedOf(proofs) === 0 || isTimeOver())) break;
    proofs = bestOf(proofs, searchRounds(other, misread, searched));
  }
  // The longest code has most of the others in it, so that goes first.
  const approval = new Map(
    [...proofs]
      .sort((one, other) => other.code.length - one.code.length)
      .map((proof) => [proof, isApproved(proof)] as const),
  );
  return proofs.map((proof): Proof => {
    const said = approval.get(proof);
    if (said === true) return proof;
    const what = said === false ? notConfirmed : tooLong;
    return { ...proof, outcome: { kind: "unsupported", what } };
  });
}
/** The search found a proof that isn't one. This is a fault of the search, never of the program. */
export const notConfirmed = "the search found a proof, but the check at the end doesn't confirm it";
/** What the checker says, or null if it gives up. */
function isApproved({ code, definition, outcome }: Proof): boolean | null {
  if (outcome.kind !== "proved") return true;
  // A function parameter is taken at its word. The functions given for it are checked where they are used.
  // The proofs about its types have that parameter too, by a name of their own.
  const parameters = [definition, definition?.types].flatMap((each) => each?.assumed ?? []);
  const assumed = new Set(parameters.map(({ name }) => name));
  return within(Infinity, () =>
    [code, ...outcome.outside].every((each) => approveAll(each, assumed)),
  );
}
/** The relations that a function or one of its loops calls. */
const calledBy = ({ body, helpers }: Definition): ReadonlySet<string> =>
  new Set([body, ...helpers.map((helper) => helper.body)].flatMap((each) => [...callsIn(each)]));
/** Whether nothing is wrong or unknown, as far as the checker goes. */
export const isFine = ({ outcome }: Proof): boolean =>
  outcome.kind === "proved" || (outcome.kind === "unsupported" && outcome.what === givesFunction);
/**
 * A function that is called and was not proved. Of functions that call each other none
 * is the reason, as they are only proved together.
 */
export function unprovedCallee({ definition }: Proof, proofs: readonly Proof[]): Proof | undefined {
  if (definition === undefined) return undefined;
  const reached = (from: Definition): ReadonlySet<string> => {
    const names = new Set(calledBy(from));
    for (const name of names) {
      const next = proofs.find((proof) => proof.name === name)?.definition;
      if (next !== undefined) for (const each of calledBy(next)) names.add(each);
    }
    return names;
  };
  const called = calledBy(definition);
  return proofs.find(
    (proof) =>
      !isFine(proof) &&
      called.has(proof.name) &&
      proof.definition !== undefined &&
      !reached(proof.definition).has(definition.name),
  );
}

/**
 * That a function gives back its argument may be proved, though it isn't written like that.
 * Returns whether that is new. What uses the function is then translated in another way.
 */
function learnsReturn(proof: Proof): boolean {
  const { definition } = proof;
  if (definition === undefined || definition.count === "iterates") return false;
  const { arity, lambda, special } = definition;
  const given = allOf(arity - (special?.captured ?? 0));
  if (returnsArgument(lambda) || !givesBack(proof, given)) return false;
  provedToReturn.add(lambda);
  return true;
}
/**
 * What a round of the search says to try in the next one. A function that
 * isn't proved may need more of those that it calls than what they promise: then their
 * bodies are run, one level deeper in each round.
 * Returns whether there is something new.
 */
function learnFrom(all: readonly Proof[]): boolean {
  // Where the time was over nothing is known of what is missing.
  const proofs = all.filter(({ outcome }) => outcome.kind !== "unsupported");
  const promised = new Set(
    proofs.flatMap(({ name, definition }) =>
      definition?.opaque === true && !definition.recursive ? [name] : [],
    ),
  );
  let isNew = false;
  for (const proof of proofs) {
    const { definition, outcome } = proof;
    if (definition === undefined) continue;
    const { lambda } = definition;
    const isOwnFault = outcome.kind === "refused" && unprovedCallee(proof, proofs) === undefined;
    const usesPromise = [...calledBy(definition)].some((name) => promised.has(name));
    const levels = callsRun.get(lambda) ?? 0;
    if (isOwnFault && usesPromise && levels < mostLevels && !runsNoDeeper.has(lambda)) {
      callsRun.set(lambda, levels + 1);
      isNew = true;
    }
  }
  return isNew;
}
/** Each level can make a body many times larger. */
const mostLevels = 3;
/** What is learnt is of a finite number of functions, but may not be told apart from before. */
const mostRounds = 12;
/** So many cases are enough for nearly all checks, and then for nearly all of the others. */
const patience = [
  { cases: 300, listed: 4 },
  { cases: 3_000, listed: 8 },
  { cases: Infinity, listed: 4 },
];
/** Search with little patience first, and again with more if that wasn't enough. */
function searchRounds(
  program: Expression,
  misread: Misread | undefined,
  searched: (proof: Proof) => void,
): readonly Proof[] {
  let best: readonly Proof[] = [];
  for (const { cases, listed } of patience) {
    lookAtMost(cases, listed);
    for (const { definition, outcome } of best)
      if (definition !== undefined && outcome.kind !== "unsupported")
        callsRun.delete(definition.lambda);
    best = bestOf(best, searchDeeper(program, misread, searched, mostOfTime));
    if (unprovedOf(best) === 0 || !wasAnyCut() || isTimeOver()) break;
  }
  lookAtMost(Infinity);
  // What needs more than its share gets what the others have left.
  for (const share of largerShares) {
    if (unprovedOf(best) === 0 || !isSearchStopped() || isTimeOver()) break;
    best = bestOf(best, searchDeeper(program, misread, searched, share));
  }
  return best;
}
/**
 * What either round has proved. A proof has all the code that it needs with it, so it doesn't
 * matter what else its round has proved.
 */
function bestOf(before: readonly Proof[], now: readonly Proof[]): readonly Proof[] {
  const [more, less] =
    unprovedOf(now) < unprovedOf(before) || before.length === 0 ? [now, before] : [before, now];
  const best = more.map((proof) => {
    const other = less.find(({ name }) => name === proof.name);
    return other !== undefined && worth(other) > worth(proof) ? other : proof;
  });
  const proved = new Set(
    best.flatMap(({ name, outcome }) => (outcome.kind === "proved" ? [name] : [])),
  );
  // A call was refused as the function that is called had no proof yet. It has one now, so that is
  // no reason any more.
  return best.map((proof) =>
    proof.definition !== undefined && isBlockedBy(proof, proved)
      ? { ...proof, outcome: withLastRefusal(proof.definition, tooLong) }
      : proof,
  );
}
/** Whether this was refused as one of these, which it calls, had no promise. */
function isBlockedBy({ definition, outcome, code }: Proof, names: ReadonlySet<string>): boolean {
  if (outcome.kind !== "refused" || definition === undefined) return false;
  const called = [...calledBy(definition)].filter((name) => names.has(name));
  return isWithoutCallee(outcome, called, { code });
}
const isWithoutCallee = (
  { complaint: { reason } }: Refusal,
  called: readonly string[],
  { code }: Pick<Library, "code">,
): boolean =>
  reason === "NoDirection" &&
  called.some((name) => code.find((each) => each.name === name)?.promises.length === 0);
/**
 * A reason why something isn't proved says more than that there was no time. It says most if
 * calls were looked into, as easier cases were proved then.
 */
function worth(proof: Proof): number {
  if (isFine(proof)) return 3;
  if (proof.outcome.kind !== "refused") return 0;
  return (proof.code[0]?.callsDepth ?? 0) > 0 ? 2 : 1;
}
const unprovedOf = (all: readonly Proof[]): number => all.filter((each) => !isFine(each)).length;
/** Search until nothing more is learnt. */
function searchDeeper(
  program: Expression,
  misread: Misread | undefined,
  searched: (proof: Proof) => void,
  most: number,
): readonly Proof[] {
  let last = searchProofs(program, misread, searched, most);
  let best = last;
  for (let round = 1; round < mostRounds && unprovedOf(best) > 0 && learnFrom(last); round++) {
    if (isTimeOver()) break;
    last = searchProofs(program, misread, searched, most);
    best = bestOf(best, last);
  }
  return best;
}
/** What a function, or a few that call each other, may take of the time that is left if more follow. */
const mostOfTime = 1 / 3;
const largerShares = [2 / 3, 1];
/** One round. What `learnFrom` has set decides what is tried. */
function searchProofs(
  program: Expression,
  misread: Misread | undefined,
  searched: (proof: Proof) => void,
  most: number,
): readonly Proof[] {
  let library: Library = { code: [], links: new Map() };
  const known = new Map<string, Definition>();
  const earlier = new Map<string, Proof>();
  const written = translate(program, misread);
  const all = written.flat().filter(isDefinition);
  // A function that returns what it is given is a test. What a call of it says
  // is kept too: `even[n]` in a body.
  const tests = all.filter(
    ({ recursive, count, lambda }) =>
      recursive && count === "decides" && returnsArgument(lambda, "any"),
  );
  const wanted = new Set([...typesIn(all), ...tests.map(({ name }) => name)]);
  const groups = widerTypesFirst(written, new Set(tests.map(({ name }) => name)));
  const types = new Set<string>();
  const proofsOf = (group: (typeof groups)[number]): readonly Proof[] => {
    const definitions = group.filter(isDefinition);
    const notCovered = (each: Definition): string | null => {
      if (each.gives.length !== 1) return "a declared range with alternatives";
      const missing = [...typesIn([each])].find((name) => !types.has(name));
      return missing === undefined
        ? null
        : `the type ${missing} isn't proved to end for every value. If it relies on a condition, test that first inside the type`;
    };
    const unable = group.flatMap((each): readonly Proof[] => {
      const { name } = each;
      const what = isDefinition(each) ? notCovered(each) : each.unsupported;
      if (what === null) return [];
      if (isDefinition(each)) return [{ name, code: [], outcome: { kind: "unsupported", what } }];
      const outcome = { kind: "unsupported", what, at: each.at } as const;
      const definition = what === givesFunction ? undefined : onlyToRun(each);
      const { code } = library;
      return [{ name, code, outcome, ...(definition === undefined ? {} : { definition }) }];
    });
    // Their types may be read only in part, so that is for running them, and not for proofs.
    const runnable = (): readonly Proof[] =>
      unproved(
        definitions,
        library,
        (each) => notCovered(each) ?? "it is proved together with a function that is not covered",
      ).proofs;
    const giveUp = (): void => {
      // Whatever calls these is refused, as they have no promise.
      const blank = definitions.map(({ name }): Relation => ({
        name,
        promises: [],
        body: { kind: "no" },
      }));
      library = { ...library, code: [...blank, ...library.code] };
    };
    if (unable.length > 0) {
      const proofs = definitions.length === group.length ? runnable() : unable;
      giveUp();
      return proofs;
    }
    // What has to end without its comparisons goes first: if it is refused,
    // so is everything that is proved together with it.
    const rests = definitions.flatMap(({ unguarded }) => unguarded ?? []);
    const proved = within(mostQuestions, () => {
      const asTypes = definitions.filter(({ name }) => wanted.has(name));
      if (asTypes.length > 0 && rests.length === 0) {
        const type = proveTypes(definitions, wanted, library, known);
        if (type !== null) {
          for (const { name } of asTypes) types.add(name);
          return type;
        }
      }
      return proveAny([...rests, ...definitions], library, known);
    });
    if (proved === null) {
      for (const { name } of definitions) types.delete(name);
      const given = unproved(definitions, library);
      if (definitions.every(({ assumed }) => assumed.length === 0)) ({ library } = given);
      else giveUp();
      return given.proofs;
    }
    const loop = unprovedLoop(proved.proofs, earlier);
    if (loop !== null) {
      giveUp();
      for (const { name } of definitions) types.delete(name);
      const what = `a loop over ${loop}, which is not proved to give back its argument`;
      return definitions.map(({ name }) => ({
        name,
        code: [],
        outcome: { kind: "unsupported", what },
      }));
    }
    const proofs = proved.proofs.map((proof) => withRest(proof, proved.library, known));
    for (const proof of proofs) earlier.set(proof.name, proof);
    // One that takes functions is never called as a relation.
    if (definitions.every(({ assumed }) => assumed.length === 0)) ({ library } = proved);
    for (const { name, definition, outcome } of proofs)
      if (outcome.kind === "proved" && definition?.assumed.length === 0)
        known.set(name, definition);
    return proofs.filter(({ name }) => !rests.some((rest) => rest.name === name));
  };
  const done: Proof[] = [];
  for (const [at, group] of groups.entries()) {
    const share = Math.max(most, 1 / (groups.length - at));
    const proofs = withinShare(share, () => proofsOf(group));
    // Start again. What is the same as before is not proved again.
    if (proofs.filter(learnsReturn).length > 0)
      return searchProofs(program, misread, searched, most);
    proofs.forEach(searched);
    done.push(...proofs);
  }
  const placeOf = new Map(written.flat().map(({ name }, at) => [name, at]));
  return done.sort((one, other) => (placeOf.get(one.name) ?? 0) - (placeOf.get(other.name) ?? 0));
}
/**
 * A type can only be found to be part of another one that was proved before, as `nats` of `ints`. So
 * where the program leaves the order open, recursive types come first, and of these the one that
 * tests less, as it may accept more.
 */
function widerTypesFirst(
  groups: readonly (readonly Translated[])[],
  recursiveTests: ReadonlySet<string>,
): readonly (readonly Translated[])[] {
  const named = groups.flatMap((group) => {
    const [first] = group;
    return first === undefined ? [] : [{ name: first.name, group }];
  });
  const groupOf = new Map(
    named.flatMap(({ name, group }) => group.map((each) => [each.name, name] as const)),
  );
  const definitionOf = new Map(
    groups.flatMap((group) => group.filter(isDefinition).map((each) => [each.name, each] as const)),
  );
  const usedBy = (each: Definition): readonly string[] => [...calledBy(each), ...typesIn([each])];
  const countTests = (each: Definition): number => {
    const called = [...calledBy(each)].flatMap((name) => definitionOf.get(name) ?? []);
    const bodies = [each, ...called.filter(({ recursive }) => !recursive)].map(({ body }) => body);
    return bodies.reduce((count, body) => count + goalsIn(body).length, 0);
  };
  const tests = named.flatMap((each) => {
    const [only, ...others] = each.group.filter(isDefinition);
    return only !== undefined && others.length === 0 && recursiveTests.has(only.name)
      ? [{ ...each, count: countTests(only) }]
      : [];
  });
  tests.sort((one, other) => one.count - other.count);
  const first = new Set(tests.map(({ name }) => name));
  const members = [...tests, ...named.filter(({ name }) => !first.has(name))];
  const ordered = connected(
    members,
    ({ group }) =>
      new Set(
        group
          .filter(isDefinition)
          .flatMap(usedBy)
          .flatMap((name) => groupOf.get(name) ?? []),
      ),
  );
  // Groups that use each other in some other way than by calls stay as they are.
  return ordered.some((group) => group.length > 1)
    ? groups
    : ordered.flatMap((group) => group.map((each) => each.group));
}
