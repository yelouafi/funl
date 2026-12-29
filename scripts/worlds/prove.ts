// Find promises for the functions of a program and have them checked.
//
// Nothing here is trusted: the proved checker decides whether a promise is
// kept. This file only proposes. It reads the parameters' types and the
// declared count and range, tries termination measures, and tries facts that
// nobody wrote down, about results and about what a loop can rely on.
import {
  atMost,
  constant,
  distinct,
  equal,
  integer,
  moveAll,
  moveClaim,
  moveTerm,
  place,
  same,
  size,
  textOf,
  upTo,
} from "./claims.ts";
import type { SourceRange } from "../../src/source.ts";
import { approveAll, complaint, plausible, within } from "./core.ts";
import type { Claim, Complaint, CorePromise, Count, Goal, Relation, Term } from "./core.ts";
import {
  alone,
  connected,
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
  byEmptiness,
  guesses,
  helperGuesses,
  indexNeeds,
  measures,
  possibleNeeds,
  remaining,
  shapeOf,
  splits,
} from "./guesses.ts";
import type { Helper } from "./loops.ts";
import { callsIn, equalPlaces, returningIn } from "./loops.ts";
import { typesIn } from "./meaning.ts";
import type { Assumed, Conditions } from "./meaning.ts";
import { isDefinition, translate } from "./translate.ts";
import type { Definition, Misread } from "./translate.ts";
import { failures, returnsArgument } from "./types.ts";

/** What is said of a function, about its own places: arguments, then result. */
export interface Case {
  readonly needs: Conditions;
  readonly count: Count;
  readonly gives: Conditions;
  /** The part of `gives` that nobody declared. */
  readonly found: Conditions;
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
}
export type Outcome =
  | {
      readonly kind: "unsupported";
      readonly what: string;
      readonly at?: SourceRange | undefined;
    }
  | ({ readonly kind: "refused" } & Refusal)
  | {
      readonly kind: "proved";
      /** One for each way to accept the arguments. */
      readonly cases: readonly Case[];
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

/**
 * Check a group of members that call each other. Assume every guess, drop
 * those that then fail, and repeat until the rest support each other:
 * induction, with the hypothesis found by trying.
 */
function check(library: Library, proposals: readonly Proposal[], depth: number): Checked {
  const members = proposals.map(({ member }) => member);
  const [first] = members;
  if (first === undefined) throw new Error("A group without members.");
  const layouts = members.length === 1 ? [alone(first)] : layoutsOf(members);
  const links = new Map([
    ...library.links,
    ...members.map(({ name }, at) => [name, layouts[at] ?? alone(first)] as const),
  ]);
  const name = layouts[0]?.relation ?? first.name;
  const body = merge(members, layouts, links);

  const promiseOf = (
    layout: Layout,
    measure: readonly Term[],
    { needs, count, gives, found }: Case,
  ): CorePromise => {
    const to = toLayout(layout);
    return {
      inputs: patternOf(inputCount(layout)),
      needs: [...isMeant(layout), ...moveAll(needs, to)],
      count,
      gives: moveAll([...gives, ...found], to),
      measure: measure.flatMap((term) => moveTerm(term, to) ?? []),
    };
  };
  let current = proposals.map(({ rejected, ...proposal }, at) => {
    const layout = layouts[at] ?? alone(proposal.member);
    const never = rejected.map((needs): Case => ({ needs, count: "never", gives: [], found: [] }));
    return { ...proposal, layout, never };
  });
  const promisesNow = () =>
    current.flatMap(({ layout, measure, cases, never }) =>
      [...cases, ...never].map((each) => promiseOf(layout, measure, each)),
    );
  const attempt = (promise: CorePromise, promises: readonly CorePromise[]) =>
    complaint(library.code, { name, promises, body, depth }, promise);

  /** The members that go wrong, whatever becomes of the guesses. */
  const refusalsNow = (withGuesses: boolean): readonly Refusal[] => {
    const promises = promisesNow();
    return current.flatMap(({ member, layout, measure, cases }) => {
      for (const each of cases) {
        const tried = withGuesses ? each : { ...each, found: [] };
        const promise = promiseOf(layout, measure, tried);
        const found = attempt(promise, promises);
        const code = [{ name, promises, body, depth }, ...library.code];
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
        const kept = new Set(plausible(library.code, { name, promises, body, depth }, bare, moved));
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
    if (!stable || !refusals.some(isBrokenGuess)) continue;
    // What is plausible may still not be proved. Then drop just those guesses.
    const now = promisesNow();
    let dropped = false;
    current = current.map((proposal) => {
      const { layout, measure } = proposal;
      const cases = proposal.cases.map((each) => {
        const provedOf = (some: readonly Claim[]): readonly Claim[] => {
          if (some.length === 0) return some;
          const promise = promiseOf(layout, measure, { ...each, found: some });
          if (attempt(promise, now) === null) return some;
          const half = Math.ceil(some.length / 2);
          return some.length === 1
            ? []
            : [...provedOf(some.slice(0, half)), ...provedOf(some.slice(half))];
        };
        const found = provedOf(each.found);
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
  return {
    relation: { name, promises: promisesNow(), body, depth },
    results: current.map(({ member, layout, cases, measure }) => ({
      member,
      layout,
      cases,
      measure,
    })),
    refusals,
  };
}

const isBrokenGuess = ({ complaint: { reason } }: Refusal): boolean => reason === "BrokenRange";
const certain = integer(constant(0n));
const impossible = integer(constant(0n), false);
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
const typesOf = (code: readonly Relation[]): readonly string[] =>
  code.flatMap(({ tests }) =>
    [...(tests ?? [])].flatMap(([name, { inputs }]) =>
      inputs === 1 && !name.includes(".") ? [name] : [],
    ),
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
  for (const { arity, accepts, count, body, helpers } of definitions)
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
      const to = inHelper(calling?.body ?? body, helper);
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
        ...possibleNeeds(helper, known, typesOf(code), holding),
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
  return needs;
}

/** Where a place of the caller, or one that is said to be the same, is in a helper. */
function inHelper(body: Goal, helper: Helper): (at: number) => number | null {
  const goals = body.kind === "and" ? body.goals : [];
  const before = helper.inputs - helper.captured.length;
  return (at) => {
    const alike = equalPlaces(at, goals);
    const found = helper.captured.findIndex((given) => alike.has(given));
    return found < 0 ? null : found + before;
  };
}
const helperCounts: readonly Count[] = ["succeeds", "decides", "iterates"];
/** Every choice of one item from each list, but no more than `most`. */
function choices<T>(lists: readonly (readonly T[])[], most: number): readonly (readonly T[])[] {
  let chosen: readonly (readonly T[])[] = [[]];
  for (const list of lists)
    chosen = chosen.flatMap((some) => list.map((each) => [...some, each])).slice(0, most);
  return chosen;
}
/**
 * Measures for a group. A function and the loops in it get smaller together
 * by what the function gets smaller by; within that, a function comes before
 * its loops, and a loop before those inside it; and a loop goes to its end.
 */
function groupMeasures(members: readonly Member[]): readonly (readonly (readonly Term[])[])[] {
  const [only] = members;
  if (members.length === 1 && only !== undefined) {
    const { helper, definition } = only;
    if (!callsIn(only.body).has(only.name)) return [[[]]];
    if (helper !== undefined) return [[[remaining(helper)]]];
    return measures(definition.arity, common(definition.accepts)).map((measure) => [measure]);
  }
  const functions = members.filter(({ helper }) => helper === undefined);
  const depthOf = (helper: Helper): number => helper.name.split(".").length;
  const deepest = Math.max(
    0,
    ...members.map(({ helper }) => (helper === undefined ? 0 : depthOf(helper))),
  );
  const lists = functions.map(({ definition }) =>
    measures(definition.arity, common(definition.accepts)).filter(({ length }) => length === 1),
  );
  const shared = choices(lists, 40);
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
        const moved = moveTerm(main, (at) => {
          const found = helper.parameters[at];
          return found === undefined ? null : place(found);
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
  /** How deep inside a value to look into claims about the program's types. */
  readonly depth: number;
}
const whole: Split = { loops: null, functions: false, depth: 1 };
/** Find counts, facts and a measure for members that call each other. */
function proveGroup(
  library: Library,
  members: readonly Member[],
  needs: Needs,
  split: Split,
): Checked {
  const types = typesOf(library.code);
  // A goal with one answer at most does not need a helper for its answers.
  const counts = new Map(
    members.map(({ name, helper }) => [name, helper?.result === "answers" ? 2 : 0]),
  );
  const proposalsFor = (measure: readonly (readonly Term[])[], withGuesses: boolean) =>
    members.map((member, at): Proposal => {
      const { definition, helper, name } = member;
      if (helper === undefined) {
        const { arity, count, takesAnything = false } = definition;
        const accepts = takesAnything ? [[]] : definition.accepts;
        const gives = onlyOne(definition.gives);
        const cases = (
          split.functions ? accepts.flatMap((each) => byEmptiness(arity, each)) : accepts
        ).map((each) => {
          const guessed = withGuesses ? guesses(arity, each, place(arity)) : [];
          const found = guessed.filter((guess) => !gives.some((claim) => same(claim, guess)));
          return { needs: each, count, gives, found };
        });
        const ways = rejections(accepts);
        const isTried =
          withGuesses && count !== "never" && ways !== null && ways.length <= mostRejections;
        const rejected = isTried ? ways : [];
        return { member, cases, rejected, measure: measure[at] ?? [] };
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
      const hoped =
        item === undefined || helper.caller !== definition.name
          ? []
          : aboutItem(definition.accepts.flat(), item, inHelper(definition.body, helper));
      const found = withGuesses ? helperGuesses(helper, relied, types, hoped) : [];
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
  const settle = (measure: readonly (readonly Term[])[], withGuesses: boolean): Checked => {
    for (;;) {
      const checked = check(library, proposalsFor(measure, withGuesses), split.depth);
      if (!weaken(checked)) return checked;
    }
  };

  // Try first the measures that work without any facts about results.
  const quick = groupMeasures(members).map((measure) => {
    const { refusals } = settle(measure, false);
    const smaller = refusals.every(({ complaint: { reason } }) => reason !== "NotSmaller");
    return { measure, smaller };
  });
  const tried = [
    ...quick.filter(({ smaller }) => smaller),
    ...quick.filter((each) => !each.smaller),
  ];
  let refused: Checked | undefined;
  const others: Refusal[] = [];
  for (const { measure } of tried.slice(0, 12)) {
    const checked = settle(measure, true);
    if (checked.refusals.length === 0) return checked;
    // Among failures, a measure that works says more than one that does not.
    if (refused === undefined) refused = checked;
    else others.push(...checked.refusals);
    // Then the reason is another one, which no other measure takes away.
    if (checked.refusals.every(({ complaint: { reason } }) => reason !== "NotSmaller")) break;
  }
  if (refused === undefined) throw new Error("No measure was tried.");
  return { ...refused, refusals: refused.refusals.map((each) => ({ ...each, others })) };
}

/** A function parameter, as a relation that is known by its type alone. */
function assumedRelation({ name, arity, accepts, count, gives }: Assumed): Relation {
  const promises = accepts.map((needs): CorePromise => ({
    inputs: patternOf(arity),
    needs,
    count,
    gives: onlyOne(gives),
    measure: [],
  }));
  return { name, promises, body: { kind: "no" } };
}

interface Proved {
  readonly proofs: readonly Proof[];
  readonly library: Library;
}
const failed = ({ proofs }: Proved): boolean =>
  proofs.some(({ outcome }) => outcome.kind === "refused");
/**
 * What a specialised function is given besides its arguments has no type. Try
 * integers, then tuples, then anything, for each such value.
 */
function kinds(definitions: readonly Definition[]): readonly (readonly Definition[])[] {
  const total = definitions.reduce((sum, { special }) => sum + (special?.captured ?? 0), 0);
  const each = [(at: number) => [integer(place(at))], (at: number) => [integer(place(at), false)]];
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
  const first = proveWith(definitions, before, whole);
  if (!failed(first)) return first;
  const called = new Set(membersOf(definitions).flatMap(({ body }) => [...callsIn(body)]));
  const mentioned = typesIn(definitions);
  const hasTypes = before.code.some(
    ({ name, tests }) =>
      tests !== undefined &&
      (called.has(name) ||
        [...tests.keys()].some((test) => called.has(test) || mentioned.has(test))),
  );
  if (hasTypes) {
    const next = proveWith(definitions, before, { ...whole, depth: 2 });
    if (!failed(next)) return next;
  }
  if (definitions.some(({ helpers }) => helpers.length > 0))
    for (const loops of [0, 1] as const) {
      const next = proveWith(definitions, before, { ...whole, loops });
      if (!failed(next)) return next;
    }
  // Say more of the functions that it calls: a second relation with the same
  // name and body takes the place of the first in what comes after it.
  const isNotSmaller = first.proofs.some(
    ({ outcome }) => outcome.kind === "refused" && outcome.complaint.reason === "NotSmaller",
  );
  if (!isNotSmaller) return first;
  let library = before;
  for (const name of called) {
    const callee = proved.get(name);
    if (callee === undefined) continue;
    const better = proveWith([callee], library, { ...whole, loops: 0, functions: true });
    if (!failed(better)) ({ library } = better);
  }
  if (library === before) return first;
  const next = proveWith(definitions, library, whole);
  return failed(next) ? first : next;
}
function proveWith(definitions: readonly Definition[], before: Library, split: Split): Proved {
  const known: Library = {
    links: before.links,
    code: [...definitions.flatMap(({ assumed }) => assumed.map(assumedRelation)), ...before.code],
  };
  const groups = connected(membersOf(definitions), ({ body }) => callsIn(body));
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
      for (const { member, layout, cases, measure } of results) {
        const { name, helper, definition } = member;
        // What holds in both parts of a loop is what callers may expect.
        const [only] = cases;
        if (more.length === 0 && helper !== undefined && only !== undefined)
          learnt.set(name, { ...only, found: common(cases.map(({ found }) => found)) });
        if (helper !== undefined) continue;
        const [refusal] = refusals;
        const outcome: Outcome =
          refusal === undefined
            ? { kind: "proved", cases, measure, outside: [] }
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
      !proofs.some((proof) => proof.definition === definition && givesBack(proof, 0))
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

/** Whether a function is proved to give back its argument at a place. */
const givesBack = ({ definition, outcome }: Proof, at: number): boolean => {
  if (outcome.kind !== "proved" || definition === undefined) return false;
  const returned = equal(place(definition.arity), place(at));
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
        if (proof === undefined || !givesBack(proof, at)) return callee;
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
  if (tried === null) return unsupported(tooLong);
  const proofs = tried.flatMap((each) => each.proofs);
  for (const each of proofs)
    if (each.outcome.kind === "refused")
      return { ...each, name, definition, outcome: { ...each.outcome, isOutside: true } };
  return { ...proof, outcome: { ...outcome, outside: proofs.map(({ code }) => code) } };
}

const tooLong = "it takes too long to find a proof";
/** The largest program that was proved so far asked about 600. */
const mostQuestions = 3_000;
/**
 * Every top-level function of a program, those it uses first, then the program.
 * What is said to be proved here is approved by the check that the theorem is about.
 * `searched` is told what the search found for each function, before that is approved.
 */
export function proveProgram(
  source: string,
  misread?: Misread,
  searched: (proof: Proof) => void = () => {},
): readonly Proof[] {
  const proofs = searchProofs(source, misread, searched);
  // The longest code has most of the others in it, so that goes first.
  const approval = new Map(
    [...proofs]
      .sort((one, other) => other.code.length - one.code.length)
      .map((proof) => [proof, isApproved(proof)] as const),
  );
  return proofs.map((proof): Proof =>
    approval.get(proof) === true
      ? proof
      : { name: proof.name, code: [], outcome: { kind: "unsupported", what: tooLong } },
  );
}
/** False if the checker gives up. It never refuses, unless the two versions differ. */
function isApproved({ name, code, definition, outcome }: Proof): boolean {
  // A function parameter is taken at its word, so there is no whole program.
  if (outcome.kind !== "proved" || (definition?.assumed.length ?? 0) > 0) return true;
  const said = within(Infinity, () => [code, ...outcome.outside].every(approveAll));
  if (said === false) throw new Error(`The proof of ${name} is not approved.`);
  return said === true;
}
function searchProofs(
  source: string,
  misread: Misread | undefined,
  searched: (proof: Proof) => void,
): readonly Proof[] {
  let library: Library = { code: [], links: new Map() };
  const known = new Map<string, Definition>();
  const earlier = new Map<string, Proof>();
  const groups = translate(source, misread);
  const all = groups.flat().filter(isDefinition);
  // A function that returns what it is given is a test. What a call of it says
  // is kept too: `even[n]` in a body.
  const tests = all.filter(
    ({ recursive, count, lambda }) =>
      recursive && count === "decides" && returnsArgument(lambda, "any"),
  );
  const wanted = new Set([...typesIn(all), ...tests.map(({ name }) => name)]);
  const types = new Set<string>();
  const proofsOf = (group: (typeof groups)[number]): readonly Proof[] => {
    const definitions = group.filter(isDefinition);
    const notCovered = (each: Definition): string | null => {
      if (each.gives.length !== 1) return "a declared range with alternatives";
      const missing = [...typesIn([each])].find((name) => !types.has(name));
      return missing === undefined
        ? null
        : `the type ${missing}, which is not proved to accept or reject every value`;
    };
    const unable = group.flatMap((each): readonly Proof[] => {
      const { name } = each;
      const what = isDefinition(each) ? notCovered(each) : each.unsupported;
      const at = isDefinition(each) ? undefined : each.at;
      return what === null ? [] : [{ name, code: [], outcome: { kind: "unsupported", what, at } }];
    });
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
      giveUp();
      return unable;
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
    const loop = proved === null ? null : unprovedLoop(proved.proofs, earlier);
    if (proved === null || loop !== null) {
      giveUp();
      for (const { name } of definitions) types.delete(name);
      const what =
        loop === null
          ? tooLong
          : `a loop over ${loop}, which is not proved to give back its argument`;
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
  return groups.flatMap((group) => {
    const proofs = proofsOf(group);
    proofs.forEach(searched);
    return proofs;
  });
}
