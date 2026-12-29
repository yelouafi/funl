// Find promises for the functions of a program and have them checked.
//
// Nothing here is trusted: the proved checker decides whether a promise is
// kept. This file only proposes. It reads the parameters' types and the
// declared count and range, tries termination measures, and tries facts that
// nobody wrote down, about results and about what a loop can rely on.
import { complaint } from "./core.ts";
import type { Claim, Complaint, CorePromise, Count, Relation, Term } from "./core.ts";
import type { Helper } from "./loops.ts";
import { isDefinition, translate } from "./translate.ts";
import type { Definition } from "./translate.ts";
import type { Assumed, Conditions } from "./meaning.ts";
import { failures } from "./types.ts";

export type Outcome =
  | { readonly kind: "unsupported"; readonly what: string }
  | {
      readonly kind: "refused";
      readonly complaint: Complaint;
      readonly promise: CorePromise;
      /** The complaint is about a loop in the function. */
      readonly loop: boolean;
    }
  | {
      readonly kind: "proved";
      /** One for each way to accept the arguments. */
      readonly promises: readonly CorePromise[];
      /** What each of them gives that nobody declared. */
      readonly found: readonly (readonly Claim[])[];
      /** Whether a call with other arguments is proved to give no answer. */
      readonly rejectsOthers: boolean;
    };
export interface Proof {
  readonly name: string;
  readonly definition?: Definition;
  /** The relation itself, then those it can call, newest first. */
  readonly code: readonly Relation[];
  readonly outcome: Outcome;
}

const place = (at: number): Term => ({ kind: "place", place: at });
const constant = (value: bigint): Term => ({ kind: "constant", value });
const size = (of: Term): Term => ({ kind: "size", of });
const length = (of: Term): Term => ({ kind: "length", of });
const plus = (left: Term, right: Term): Term => ({
  kind: "arithmetic",
  operator: "+",
  left,
  right,
});
const minus = (left: Term, right: Term): Term => ({
  kind: "arithmetic",
  operator: "-",
  left,
  right,
});
const atMost = (left: Term, right: Term): Claim => ({ kind: "at most", left, right, truth: true });
const equal = (left: Term, right: Term): Claim => ({ kind: "equal", left, right, truth: true });
const integer = (of: Term, truth = true): Claim => ({ kind: "integer", of, truth });
const each = (of: Term, item: Claim): Claim => ({ kind: "each", of, item, truth: true });
const text = (value: unknown): string =>
  JSON.stringify(value, (_, inner: unknown) => (typeof inner === "bigint" ? `${inner}n` : inner));
const same = (a: unknown, b: unknown): boolean => text(a) === text(b);
const upTo = (count: number): readonly number[] => Array.from({ length: count }, (_, at) => at);

/** The claims about places in a claim, or null if it mentions another place. */
function moveTerm(term: Term, to: (place: number) => number | undefined): Term | null {
  switch (term.kind) {
    case "place": {
      const found = to(term.place);
      return found === undefined ? null : place(found);
    }
    case "constant":
      return term;
    case "tuple": {
      const items = term.items.map((item) => moveTerm(item, to));
      return items.some((item) => item === null)
        ? null
        : { kind: "tuple", items: items.filter((item) => item !== null) };
    }
    case "part": {
      const tuple = moveTerm(term.tuple, to);
      const index = moveTerm(term.index, to);
      return tuple === null || index === null ? null : { kind: "part", tuple, index };
    }
    case "length":
    case "size": {
      const of = moveTerm(term.of, to);
      return of === null ? null : { kind: term.kind, of };
    }
    case "join":
    case "arithmetic": {
      const left = moveTerm(term.left, to);
      const right = moveTerm(term.right, to);
      return left === null || right === null ? null : { ...term, left, right };
    }
    case "result":
      return null;
  }
}
function moveClaim(claim: Claim, to: (place: number) => number | undefined): Claim | null {
  switch (claim.kind) {
    case "integer":
    case "each": {
      const of = moveTerm(claim.of, to);
      return of === null ? null : { ...claim, of };
    }
    case "at most":
    case "equal": {
      const left = moveTerm(claim.left, to);
      const right = moveTerm(claim.right, to);
      return left === null || right === null ? null : { ...claim, left, right };
    }
    case "answers":
      return null;
  }
}

const isInteger = (claims: readonly Claim[], at: number): boolean =>
  claims.some((claim) => same(claim, integer(place(at))));

/** What may be true of a value on its own. */
const aboutItem = (item: Term): readonly Claim[] => [
  integer(item),
  integer(item, false),
  atMost(constant(1n), item),
  atMost(constant(0n), item),
];
/** What may be true of every item, with what is known of the items of others. */
function aboutItems(of: Term, known: readonly Claim[]): readonly Claim[] {
  const others = known.flatMap((claim) => (claim.kind === "each" ? [claim.item] : []));
  const items = [...aboutItem(place(0)), ...others].map((item) => each(of, item));
  return items.filter((claim, at) => items.findIndex((other) => same(claim, other)) === at);
}

/** Claims that every alternative makes. */
const common = (accepts: readonly Conditions[]): Conditions =>
  (accepts[0] ?? []).filter((claim) =>
    accepts.every((claims) => claims.some((other) => same(claim, other))),
  );

/** Something that gets smaller at each call to itself. Simple ones first. */
function measures({ arity, accepts, recursive }: Definition): readonly Term[] {
  const needs = common(accepts);
  if (!recursive) return [constant(0n)];
  const integers = upTo(arity)
    .filter((at) => isInteger(needs, at))
    .map(place);
  const others = upTo(arity)
    .filter((at) => !isInteger(needs, at))
    .map(place);
  const single = [...integers, ...others.map(size)];
  const pairs = <T>(make: (left: Term, right: Term) => T, among: readonly Term[]): T[] =>
    among.flatMap((left) =>
      among.filter((right) => right !== left).map((right) => make(left, right)),
    );
  const remaining = others.flatMap((left) => integers.map((right) => minus(length(left), right)));
  return [
    ...single,
    ...others.map(length),
    ...pairs(minus, integers),
    ...remaining,
    ...pairs(plus, single),
  ];
}

/** Facts about a result that are often true and useful to callers. */
function guesses(inputs: number, needs: readonly Claim[], result: Term): readonly Claim[] {
  const integers = upTo(inputs)
    .filter((at) => isInteger(needs, at))
    .map(place);
  const others = upTo(inputs)
    .filter((at) => !isInteger(needs, at))
    .map(place);
  const total = others.map(size).reduce<Term>(plus, constant(0n));
  return [
    ...aboutItem(result),
    ...integers.flatMap((other) => [atMost(other, result), atMost(result, other)]),
    ...others.flatMap((other) => [
      atMost(size(result), size(other)),
      atMost(length(result), length(other)),
      equal(length(result), length(other)),
    ]),
    ...(others.length > 1 ? [atMost(size(result), total)] : []),
    ...aboutItems(result, needs),
  ];
}

interface Checked {
  readonly relation: Relation;
  readonly promises: readonly CorePromise[];
  readonly found: readonly (readonly Claim[])[];
  readonly problem: { readonly complaint: Complaint; readonly promise: CorePromise } | null;
  readonly rejectsOthers: boolean;
}
/** A promise as declared, and facts that nobody declared. */
interface Proposal {
  readonly declared: CorePromise;
  readonly guessed: readonly Claim[];
}
const withFacts = ({ declared, guessed }: Proposal): CorePromise => ({
  ...declared,
  gives: [...declared.gives, ...guessed],
});
/**
 * Check promises with as many of the guesses as hold. Assume every guess,
 * drop those that then fail, and repeat until the rest support each other:
 * induction, with the hypothesis found by trying.
 */
function strengthen(
  library: readonly Relation[],
  { name, body }: Pick<Relation, "name" | "body">,
  proposed: readonly Proposal[],
  others: readonly CorePromise[],
): Checked {
  const attempt = (promise: CorePromise, promises: readonly CorePromise[]) =>
    complaint(library, { name, promises, body }, promise);
  let proposals = proposed.map(({ declared, guessed }) => ({
    declared,
    guessed: guessed.filter((guess) => !declared.gives.some((claim) => same(claim, guess))),
  }));
  for (;;) {
    const assumed = [...proposals.map(withFacts), ...others];
    const kept = proposals.map(({ declared, guessed }) => ({
      declared,
      guessed: guessed.filter(
        (guess) => attempt({ ...declared, gives: [guess] }, assumed) === null,
      ),
    }));
    const stable = kept.every(
      ({ guessed }, at) => guessed.length === proposals[at]?.guessed.length,
    );
    proposals = kept;
    if (stable) break;
  }
  const main = proposals.map(withFacts);
  // Rejections may rest on each other, so drop until they all hold together.
  let rejecting = others;
  for (;;) {
    const kept = rejecting.filter((other) => attempt(other, [...main, ...rejecting]) === null);
    if (kept.length === rejecting.length) break;
    rejecting = kept;
  }
  const promises = [...main, ...rejecting];
  let problem: Checked["problem"] = null;
  for (const promise of main) {
    const found = attempt(promise, promises);
    if (found !== null) {
      problem = { complaint: found, promise };
      break;
    }
  }
  return {
    relation: { name, promises, body },
    promises: main,
    found: proposals.map(({ guessed }) => guessed),
    problem,
    rejectsOthers: rejecting.length === others.length,
  };
}

/** Every way that arguments can be outside each of the alternatives. */
function rejections(promises: readonly CorePromise[]): readonly CorePromise[] {
  const [first] = promises;
  if (first === undefined) return [];
  let ways: readonly Conditions[] = [[]];
  for (const { needs } of promises)
    ways = ways.flatMap((way) => failures(needs).map((failure) => [...way, ...failure]));
  return ways.map((needs) => ({ ...first, needs, count: "never", gives: [] }));
}
const atMostWays = 32;

const inputsOf = (inputs: number, outputs: number): readonly boolean[] =>
  upTo(inputs + outputs).map((at) => at < inputs);
/** The index is an integer, and not past the end of the tuple. */
const indexNeeds = ({ tuple }: Helper): readonly Claim[] => [
  integer(place(0)),
  atMost(constant(0n), place(0)),
  integer(place(tuple), false),
  atMost(place(0), length(place(tuple))),
];

/**
 * What each loop of a function can rely on. A candidate is tried at the place
 * where the loop is called: with a promise that needs just this claim, either
 * the call is refused or the claim holds there.
 */
function loopNeeds(
  definition: Definition,
  library: readonly Relation[],
  proved: ReadonlyMap<string, Relation>,
): ReadonlyMap<string, readonly Claim[]> {
  const { name, arity, body, helpers } = definition;
  const { accepts } = definition;
  const needs = new Map<string, readonly Claim[]>([[name, common(accepts)]]);
  // Until it is proved, a relation may give any answers.
  const anything = (
    inputs: number,
    outputs: number,
    gives: readonly Claim[],
    count: Count = "iterates",
  ): CorePromise => ({
    inputs: inputsOf(inputs, outputs),
    needs: [],
    count,
    gives,
    measure: constant(0n),
  });
  const assumed = helpers.map((helper): Relation => {
    const known = proved.get(helper.name)?.promises[0];
    const gives =
      known?.gives ?? (helper.result === "tuple" ? [integer(place(helper.inputs), false)] : []);
    const count = known?.count ?? (helper.result === "items" ? "iterates" : "decides");
    const promises = [anything(helper.inputs, helper.outputs, gives, count)];
    return { name: helper.name, promises, body: { kind: "yes" } };
  });
  const itself: Relation = {
    name,
    promises: [anything(arity, 1, onlyOne(definition.gives), definition.count)],
    body: { kind: "yes" },
  };
  // A loop comes after those inside it, so its own needs are found first.
  for (const helper of [...helpers].reverse()) {
    const calling = helpers.find((other) => other.name === helper.caller);
    const known = needs.get(helper.caller) ?? [];
    const inputs = calling?.inputs ?? arity;
    const outputs = calling?.outputs ?? 1;
    const caller: Relation = {
      name: `${helper.caller}?`,
      promises: [],
      body: calling?.body ?? body,
    };
    const holdsThere = (claim: Claim): boolean => {
      const promise: CorePromise = {
        inputs: inputsOf(helper.inputs, helper.outputs),
        needs: [claim],
        count: "never",
        gives: [],
        measure: constant(0n),
      };
      const called = [itself, ...assumed].map((relation) =>
        relation.name === helper.name ? { ...relation, promises: [promise] } : relation,
      );
      // It has to hold in every alternative of the function.
      const cases = helper.caller === name ? accepts : [known];
      return cases.every((conditions) => {
        const asked = { ...anything(inputs, outputs, []), needs: conditions };
        return complaint([...called, ...library], caller, asked)?.reason !== "NoDirection";
      });
    };
    const places = helper.captured.map((_, at) => place(at + 1));
    const inherited = known.flatMap((claim) => {
      const moved = moveClaim(claim, (at) => {
        const found = helper.captured.indexOf(at);
        return found < 0 ? undefined : found + 1;
      });
      return moved === null ? [] : [moved];
    });
    const candidates = [
      ...inherited,
      ...places.flatMap((of) => [...aboutItem(of), ...aboutItems(of, known)]),
      ...places.flatMap((left) =>
        places.filter((right) => right !== left).map((right) => atMost(left, right)),
      ),
    ].filter(
      (claim, at, claims) =>
        claims.findIndex((other) => same(claim, other)) === at &&
        !indexNeeds(helper).some((other) => same(claim, other)),
    );
    // If the call is not reached, everything would seem to hold there.
    const reached = !holdsThere(integer(constant(0n), false));
    const relied = reached ? candidates.filter(holdsThere) : [];
    needs.set(helper.name, [...indexNeeds(helper), ...relied]);
  }
  return needs;
}

function proveLoop(helper: Helper, needs: readonly Claim[], library: readonly Relation[]): Checked {
  const { name, body, inputs, outputs, tuple, result } = helper;
  const left = minus(length(place(tuple)), place(0));
  const results = upTo(outputs).map((at) => place(inputs + at));
  const guessed = results.flatMap((each) => [
    ...(result === "tuple" ? [atMost(length(each), left), equal(length(each), left)] : []),
    ...guesses(inputs, needs, each),
  ]);
  const counts: readonly Count[] =
    result === "tuple" ? ["succeeds", "decides", "iterates"] : ["decides", "iterates"];
  let last: Checked | undefined;
  for (const count of counts) {
    const declared: CorePromise = {
      inputs: inputsOf(inputs, outputs),
      needs,
      count,
      gives: [],
      measure: left,
    };
    // Find out if the count can hold before looking for facts.
    const { problem } = strengthen(library, { name, body }, [{ declared, guessed: [] }], []);
    if (problem?.complaint.reason === "BrokenEffect") continue;
    last = strengthen(library, { name, body }, [{ declared, guessed }], []);
    if (last.problem === null) return last;
  }
  if (last === undefined) throw new Error("No count was tried.");
  return last;
}

/** A function parameter, as a relation that is known by its type alone. */
function assumedRelation({ name, arity, accepts, count, gives }: Assumed): Relation {
  const promises = accepts.map((needs): CorePromise => ({
    inputs: inputsOf(arity, 1),
    needs,
    count,
    gives: onlyOne(gives),
    measure: constant(0n),
  }));
  return { name, promises, body: { kind: "no" } };
}
/** Alternatives cannot be said in a promise, so they say nothing. */
const onlyOne = (gives: readonly Conditions[]): Conditions => {
  const [only] = gives;
  return gives.length === 1 && only !== undefined ? only : [];
};

/**
 * What one loop finds can be what the next relies on, so go round until no
 * loop learns anything new.
 */
function proveLoops(
  definition: Definition,
  before: readonly Relation[],
): { library: readonly Relation[]; problem: Checked["problem"] } {
  let proved: ReadonlyMap<string, Relation> = new Map();
  let last: string | undefined;
  for (;;) {
    const needs = loopNeeds(definition, before, proved);
    const now = text([...needs]);
    let library = before;
    let problem: Checked["problem"] = null;
    const found = new Map<string, Relation>();
    for (const helper of definition.helpers) {
      const loop = proveLoop(helper, needs.get(helper.name) ?? [], library);
      if (loop.problem === null) found.set(helper.name, loop.relation);
      else problem ??= loop.problem;
      library = [loop.relation, ...library];
    }
    if (problem === null || now === last) return { library, problem };
    last = now;
    proved = found;
  }
}

function prove(
  definition: Definition,
  before: readonly Relation[],
): { outcome: Outcome; code: readonly Relation[] } {
  const { name, arity, accepts, count, body, assumed } = definition;
  let library: readonly Relation[] = [...assumed.map(assumedRelation), ...before];
  const unproved = { name, promises: [], body };
  if (definition.gives.length !== 1) {
    const what = "a declared range with alternatives";
    return { outcome: { kind: "unsupported", what }, code: [unproved, ...library] };
  }
  const gives = onlyOne(definition.gives);
  const loops = proveLoops(definition, library);
  library = loops.library;
  if (loops.problem !== null)
    return {
      outcome: { kind: "refused", ...loops.problem, loop: true },
      code: [unproved, ...library],
    };
  const inputs = inputsOf(arity, 1);
  let refused: Outcome | undefined;
  for (const measure of measures(definition)) {
    const proposals = accepts.map((needs) => ({
      declared: { inputs, needs, count, gives, measure },
      guessed: guesses(arity, needs, place(arity)),
    }));
    const ways = rejections(proposals.map(({ declared }) => declared));
    const others = ways.length > atMostWays ? [] : ways;
    const checked = strengthen(library, { name, body }, proposals, others);
    const { problem, promises, found } = checked;
    if (problem === null) {
      const rejectsOthers = checked.rejectsOthers && others.length === ways.length;
      const outcome: Outcome = { kind: "proved", promises, found, rejectsOthers };
      return { outcome, code: [checked.relation, ...library] };
    }
    // Among failures, a measure that works says more than one that does not.
    const smaller = refused?.kind !== "refused" || refused.complaint.reason === "NotSmaller";
    if (smaller) refused = { kind: "refused", ...problem, loop: false };
  }
  if (refused === undefined) throw new Error("No measure was tried.");
  return { outcome: refused, code: [unproved, ...library] };
}

/** Every top-level function of a program, oldest first. */
export function proveProgram(source: string): readonly Proof[] {
  let library: readonly Relation[] = [];
  return translate(source).map((definition): Proof => {
    const { name } = definition;
    if (!isDefinition(definition))
      return { name, code: [], outcome: { kind: "unsupported", what: definition.unsupported } };
    const { outcome, code } = prove(definition, library);
    // A refused function stays with no promise, so nothing that calls it is
    // proved. One that takes functions is never called as a relation.
    if (definition.opaque && definition.assumed.length === 0) library = code;
    return { name, definition, code, outcome };
  });
}
