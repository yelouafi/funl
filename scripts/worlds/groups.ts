// Relations that call each other become one relation with a tag.
//
// The core knows one kind of recursion: a relation that calls itself. So
// `even` and `odd` become one relation whose place 0 says which is meant:
// even(n) is both(0, n) and odd(n) is both(1, n). The same is done for a
// function and the loops in it, when a loop calls the function.
import { constant, equal, integer, place } from "./claims.ts";
import type { Move } from "./claims.ts";
import type { Claim, Goal } from "./core.ts";
import { all, move } from "./loops.ts";

/** Where a member's places are in the relation that it became a part of. */
export interface Layout {
  readonly relation: string;
  readonly tag: number | null;
  /** How many inputs the member has, and the relation, without the tag. */
  readonly inputs: number;
  readonly width: number;
}
export type Links = ReadonlyMap<string, Layout>;

export interface Body {
  readonly name: string;
  readonly inputs: number;
  readonly body: Goal;
}

export const alone = ({ name, inputs }: Body): Layout => ({
  relation: name,
  tag: null,
  inputs,
  width: inputs,
});
export function layoutsOf(members: readonly Body[]): readonly Layout[] {
  const width = Math.max(...members.map(({ inputs }) => inputs));
  const relation = members.map(({ name }) => name).join("+");
  return members.map(({ inputs }, tag) => ({ relation, tag, inputs, width }));
}
export const inputCount = ({ tag, width }: Layout): number => (tag === null ? width : width + 1);
const placeAt = ({ tag, inputs, width }: Layout, at: number): number => {
  if (tag === null) return at;
  return at < inputs ? at + 1 : at - inputs + width + 1;
};
export const toLayout =
  (layout: Layout): Move =>
  (at) =>
    place(placeAt(layout, at));
/** The member's place, or null for the tag and for places that it lacks. */
export function fromLayout({ tag, inputs, width }: Layout, at: number): number | null {
  if (tag === null) return at;
  if (at > width) return at - width - 1 + inputs;
  return at === 0 || at > inputs ? null : at - 1;
}
export const isMeant = ({ tag }: Layout): readonly Claim[] =>
  tag === null ? [] : [integer(place(0)), equal(place(0), constant(BigInt(tag)))];

/** Make the calls in a body go to the relations that their callees are in. */
export function link(goal: Goal, links: Links): Goal {
  let next = 0;
  move(goal, (at) => {
    next = Math.max(next, at + 1);
    return at;
  });
  const visit = (inner: Goal): Goal => {
    switch (inner.kind) {
      case "call": {
        const layout = links.get(inner.callee);
        if (layout === undefined) return inner;
        const { relation: callee, tag, inputs, width } = layout;
        if (tag === null) return { ...inner, callee };
        const literals: Goal[] = [];
        const literal = (value: number): number => {
          literals.push({ kind: "literal", place: next, value: BigInt(value) });
          return next++;
        };
        const args = [
          literal(tag),
          ...inner.args.slice(0, inputs),
          ...Array.from({ length: width - inputs }, () => literal(0)),
          ...inner.args.slice(inputs),
        ];
        const { take } = inner;
        const moved = typeof take === "object" ? { take: { each: take.each + 1 } } : {};
        return all([...literals, { ...inner, ...moved, callee, args }]);
      }
      case "and":
        return all(inner.goals.map(visit));
      case "or":
        return { ...inner, left: visit(inner.left), right: visit(inner.right) };
      case "if":
        return {
          ...inner,
          condition: visit(inner.condition),
          thenGoal: visit(inner.thenGoal),
          elseGoal: visit(inner.elseGoal),
        };
      case "once":
      case "all":
        return { ...inner, goal: visit(inner.goal) };
      case "for":
        return { ...inner, condition: visit(inner.condition), goal: visit(inner.goal) };
      default:
        return inner;
    }
  };
  return visit(goal);
}

/** One body for all members: the tag says whose part runs. */
export function merge(members: readonly Body[], layouts: readonly Layout[], links: Links): Goal {
  const parts = members.flatMap(({ body }, at) => {
    const layout = layouts[at];
    if (layout === undefined) return [];
    const moved = link(
      move(body, (inner) => placeAt(layout, inner)),
      links,
    );
    if (layout.tag === null) return [moved];
    return [all([{ kind: "literal", place: 0, value: BigInt(layout.tag) }, moved])];
  });
  return parts.reduceRight((right, left) => ({ kind: "or", left, right }));
}

/** Groups of members that call each other, each after those it calls. */
export function connected<Member extends { readonly name: string }>(
  members: readonly Member[],
  callsOf: (member: Member) => ReadonlySet<string>,
): readonly (readonly Member[])[] {
  const calls = new Map(members.map((member) => [member.name, callsOf(member)]));
  const reached = new Map(members.map(({ name }) => [name, reach(name, calls)]));
  const groups: Member[][] = [];
  const done = new Set<string>();
  const visit = (member: Member): void => {
    if (done.has(member.name)) return;
    const used = reached.get(member.name);
    const group = members.filter(
      (other) =>
        other === member ||
        (used?.has(other.name) === true && reached.get(other.name)?.has(member.name) === true),
    );
    for (const { name } of group) done.add(name);
    for (const other of members) if (used?.has(other.name) === true) visit(other);
    groups.push(group);
  };
  members.forEach(visit);
  return groups;
}
function reach(from: string, calls: ReadonlyMap<string, ReadonlySet<string>>): ReadonlySet<string> {
  const found = new Set<string>();
  const visit = (name: string): void => {
    for (const callee of calls.get(name) ?? [])
      if (calls.has(callee) && !found.has(callee)) {
        found.add(callee);
        visit(callee);
      }
  };
  visit(from);
  return found;
}
