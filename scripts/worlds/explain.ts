// Say in words what was proved of a program, or why something was not.
//
// A refusal alone does not say that the program is wrong: the checker may just
// fail to see that it is right. So a refused function is run on small
// arguments, and a call that goes wrong is shown if there is one.
import { integer, moveClaim, place, same } from "./claims.ts";
import {
  acceptedIn,
  holds,
  machineRun,
  rejectedByTypes,
  rowsOf,
  samplesFor,
  valueText,
} from "./compare.ts";
import type { Run } from "./compare.ts";
import { approveAll } from "./core.ts";
import type { Claim, Count, Reason, Relation, Term, Value } from "./core.ts";
import { fromLayout } from "./groups.ts";
import { callsIn } from "./loops.ts";
import { argumentNames } from "./meaning.ts";
import type { Definition } from "./meaning.ts";
import type { Case, Proof, Refusal } from "./prove.ts";
import { mainName } from "./translate.ts";

type Names = readonly string[];
/** The source name of each argument, then the result. */
function namesOf({ lambda, backwards, special }: Definition): Names {
  const args = argumentNames(lambda);
  const names = args.map((name, at) => {
    const written = name?.replace(/'+$/, "") ?? "";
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
    case "tuple":
      return `(${term.items.map(text).join(", ")}${term.items.length === 1 ? "," : ""})`;
    case "part":
      return `${text(term.tuple)}[${text(term.index)}]`;
    case "length":
      return `length of ${text(term.of)}`;
    case "size":
      return `size of ${text(term.of)}`;
    case "arithmetic":
      if (term.operator === "+" && term.left.kind === "constant" && term.left.value === 0n)
        return text(term.right);
      return `(${text(term.left)} ${term.operator} ${text(term.right)})`;
    case "join":
      return `(${text(term.left)} + ${text(term.right)})`;
    case "result":
      return `the result of ${term.call.callee}`;
  }
}
export function claimText(claim: Claim, names: Names): string {
  const text = (term: Term) => termText(term, names);
  const { truth } = claim;
  switch (claim.kind) {
    case "integer":
      return `${text(claim.of)} is ${truth ? "an integer" : "a tuple"}`;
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
      const args = claim.args.map(text).join(", ");
      return `${claim.by} ${truth ? "accepts" : "does not accept"} ${args}`;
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
const reasons: Readonly<Record<Reason, string>> = {
  Waiting: "a step may wait for a value that never comes",
  NotAnInteger: "something used as a number may be a tuple",
  NotATuple: "something used as a tuple may be a number",
  OuterUnknown: "a condition or a loop may have to find the value of an outer name",
  WrongCount: "a part that has to give one answer may give none, or several",
  NoDirection: "a call may have arguments that the function is not proved for",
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
  /** Whether it is wrong. Otherwise it did not end in the steps it was given. */
  readonly wrong: boolean;
  readonly text: string;
}
interface Search {
  /** Relations whose types the arguments may have to be accepted by. */
  readonly code?: readonly Relation[];
  readonly most?: number;
  readonly steps?: number;
  readonly total?: number;
}
/**
 * Look for a call that goes wrong although its arguments are accepted. If
 * there is none, one that does not end may be the reason. `steps` is for each
 * call, and `total` for all of them.
 */
export function findCall(
  source: string,
  definition: Definition,
  { code = [], most = 200, steps = 10_000, total = 200_000 }: Search = {},
): Finding | null {
  const { name, count, accepts, arity, assumed, backwards, special } = definition;
  if (assumed.length > 0 || special !== undefined) return null;
  const callText = (args: readonly Value[], what: string): string => {
    if (name === mainName) return what;
    const given = args.map(valueText).join(", ");
    return backwards === undefined
      ? `${name}[${given}] ${what}`
      : `${backwards.of}, run backwards from ${given}, ${what}`;
  };
  let endless: Finding | null = null;
  let endlessRuns = 0;
  let left = total;
  const accepted = acceptedIn(source, definition, code);
  const tried: (readonly Value[])[] = [];
  for (const args of rowsOf(samplesFor(code), name === mainName ? 0 : arity)) {
    if (tried.length >= most) break;
    if (accepts.some((needs) => needs.every((claim) => holds(claim, args, accepted))))
      tried.push(args);
  }
  // The shortest call that goes wrong says most.
  const lengthOf = (args: readonly Value[]) => args.map(valueText).join().length;
  for (const args of [...tried].sort((one, other) => lengthOf(one) - lengthOf(other))) {
    if (left <= 0 || endlessRuns >= 3) break;
    const run = machineRun(source, definition, args, steps);
    left -= run.steps;
    if ("stopped" in run && run.stopped === "limited") {
      endlessRuns++;
      const what = `does not end within ${run.steps.toLocaleString("en")} steps`;
      endless ??= { wrong: false, text: callText(args, what) };
      continue;
    }
    const what = wrongIn(run, count);
    // The call is only wrong if the types accept it, whatever was read of them.
    if (what !== null && !rejectedByTypes(source, definition, args))
      return { wrong: true, text: callText(args, what) };
  }
  return endless;
}

/** The case that the checker could not deal with, in the function's names. */
function caseText({ complaint, member, layout }: Refusal, definition: Definition): string {
  // The places of a loop are not names of the program.
  if (member !== definition.name) return "";
  const names = namesOf(definition);
  const own = complaint.world.flatMap((claim) => {
    const moved = moveClaim(claim, (at) => {
      const found = fromLayout(layout, at);
      return found === null || found >= definition.arity ? null : place(found);
    });
    return moved === null || moved.kind === "answers" ? [] : [claimText(moved, names)];
  });
  return own.length === 0 ? "" : `, when ${[...new Set(own)].reverse().slice(0, 6).join(" and ")}`;
}

const sentence = (claims: readonly Claim[], names: Names): string =>
  [...new Set(claims.map((claim) => claimText(claim, names)))].join("; ");
/** That `f = f` is all that a claim can say of a function. */
const isTrivial = (claim: Claim): boolean =>
  claim.kind === "equal" && same(claim.left, claim.right);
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
  return [claim.left, claim.right].some(
    (term) =>
      (term.kind === "length" && known(term.of, true)) ||
      (claim.kind === "at most" && known(term, false)),
  );
}
function provedText(
  cases: readonly Case[],
  names: Names,
  { assumed, arity }: Definition,
): readonly string[] {
  const functions = assumed.map(({ parameter }) => `${names[parameter]} is a function of its type`);
  return cases.flatMap(({ needs, count, gives, found }) => {
    const all = [...gives, ...found];
    // The size of an integer is 1, which is no news.
    const isInteger = all.some((claim) => same(claim, integer(place(arity))));
    const about = sentence(
      all.filter(
        (claim) => !(isInteger && isAboutSize(claim)) && !isEmpty(claim, [...needs, ...all]),
      ),
      names,
    );
    const asked = [
      ...functions,
      ...needs.filter((claim) => !isTrivial(claim)).map((claim) => claimText(claim, names)),
    ];
    return [
      `  accepts: ${asked.length === 0 ? "any integers and tuples" : [...new Set(asked)].join("; ")}`,
      `  gives: ${counts[count]}${about === "" ? "" : `; ${about}`}`,
    ];
  });
}

function titleOf({ name, definition }: Proof): string {
  if (name === mainName) return "the program";
  if (definition?.special?.kind === "given")
    return `${definition.special.of}, for a function that it is given (${name})`;
  if (definition?.backwards === undefined) return name;
  const given = namesOf(definition).slice(0, -1).join(" and ");
  return `${definition.backwards.of}, run backwards from ${given}`;
}
/** A function that is called and was not proved. */
export function unprovedCallee(
  { definition, outcome }: Proof,
  proofs: readonly Proof[],
): Proof | undefined {
  if (definition === undefined || outcome.kind !== "refused") return undefined;
  const bodies = [definition.body, ...definition.helpers.map(({ body }) => body)];
  const called = new Set(bodies.flatMap((body) => [...callsIn(body)]));
  return proofs.find(
    ({ name, outcome: { kind } }) =>
      kind === "refused" && name !== definition.name && called.has(name),
  );
}

/** A line or more about one function, or about the program itself. */
export function explain(source: string, proof: Proof, proofs: readonly Proof[]): string {
  const { name, definition, outcome } = proof;
  const names = definition === undefined ? [] : namesOf(definition);
  const title = titleOf(proof);
  if (outcome.kind === "unsupported") return `${title}: not covered (${outcome.what})`;
  if (definition === undefined) return `${title}: not covered`;
  if (outcome.kind === "proved") {
    const { cases, measure } = outcome;
    if (name === mainName) return `${title}: proved to end without getting stuck`;
    const smaller = measure.map((term) => termText(term, names)).join(", then ");
    const lines = [
      `${title}: proved to end without getting stuck`,
      ...provedText(cases, names, definition),
    ];
    return [...lines, ...(definition.recursive ? [`  gets smaller: ${smaller}`] : [])].join("\n");
  }
  const { complaint, member, isOutside = false } = outcome;
  const where = member === definition.name ? "" : " (in a loop)";
  const callee = unprovedCallee(proof, proofs);
  const why =
    callee === undefined
      ? `${reasons[complaint.reason]}${where}${caseText(outcome, definition)}`
      : `it calls ${titleOf(callee)}, which is not proved`;
  if (isOutside)
    return `${title}: not proved\n  it may accept more than the checker sees in its types: ${reasons[complaint.reason]}`;
  const finding = findCall(source, definition, { code: proof.code });
  if (finding === null)
    return `${title}: not proved, and no call that was tried goes wrong\n  ${why}`;
  return `${title}: ${finding.wrong ? "WRONG" : "not proved"}: ${finding.text}\n  ${why}`;
}

/** Whether the proved checker approves the code of everything that was proved. */
export function approved(proofs: readonly Proof[]): boolean {
  return proofs.every(({ outcome, code, definition }) => {
    // A function parameter is taken at its word, so there is no whole program.
    if (outcome.kind !== "proved" || (definition?.assumed.length ?? 0) > 0) return true;
    return [code, ...outcome.outside].every(approveAll);
  });
}
