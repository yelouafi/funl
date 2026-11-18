import { unreachable } from "./ast.ts";
import type { Transition, Value, VariableId } from "./runtime.ts";
import { bindVariable, dereference, formatValue, occursIn } from "./store.ts";
import type { Store } from "./store.ts";
import { showDestination } from "./describe.ts";
import { characterTerm, integerTerm, partName } from "./world.state.ts";
import type { Kind, Question } from "./world.state.ts";
import { tupleModel } from "./world.tuples.ts";
import { ask } from "./world.ts";
import type { Term } from "./solver.ts";
import { matchAppend, settleBeforeMatch } from "./tuples.ts";

export function unify(store: Store, left: Value, right: Value): Transition {
  const first = dereference(store, left);
  const second = dereference(store, right);
  // Name source variables in outcomes: "x (is 2) does not match 1", not "2 does not match 1".
  const shown = (value: Value): string => showDestination(store, value);

  if (first.kind === "variable") {
    if (second.kind === "variable" && first.id === second.id) {
      // Essential Verse's EqVal: two equal values unify, and a variable
      // equals itself, whatever it will hold (measured: `x:any; x = x; 5`
      // gives 5). The VC paper waits instead, since x might be a function.
      return { kind: "progress", operations: [], message: `${shown(left)} matches itself.` };
    }
    if (occursIn(store, first.id, second)) {
      // Essential Verse has no occurs check: its rewriter promotes x = v
      // only when x does not occur in v, so `x = (x,)` stays an equation
      // that no rule reduces. It is stuck, not failed, until something else
      // gives x a value; the equation then compares that value, and may fail.
      return {
        kind: "blocked",
        blocker: {
          reason: "unknown",
          message: `${formatValue(store, first)} occurs in ${formatValue(store, second)}: binding it would make a tuple that contains itself, so the equation waits until ${formatValue(store, first)} is known.`,
          variables: [first.id],
        },
      };
    }
    if (store.outerVariables.has(first.id)) {
      // A flexible local can point at a rigid outer unknown in either equation
      // orientation. Following that alias must still lead to the rigid cell.
      if (second.kind === "variable" && !store.outerVariables.has(second.id)) {
        return unify(store, second, first);
      }
      return {
        kind: "blocked",
        blocker: {
          reason: "rigid",
          message: `Outer variable ${formatValue(store, first)} can be checked but not bound inside this search; waiting for the enclosing branch to supply it.`,
          variables: [first.id, ...(second.kind === "variable" ? [second.id] : [])],
        },
      };
    }
    const name = formatValue(store, first, { showInternalNames: false });
    const internalName = store.cells.get(first.id)?.name;
    bindVariable(store, first, second);
    return {
      kind: "progress",
      operations: [],
      message:
        internalName === "$discard" || internalName === "$result"
          ? `Record ${internalName === "$discard" ? "unused" : "program"} result from ${formatValue(store, second, { showInternalNames: false })}.`
          : `Bind ${name} to ${formatValue(store, second, { showInternalNames: false })}.`,
    };
  }

  // Swap the original operands so outcome messages can still name them.
  if (second.kind === "variable") return unify(store, right, left);

  if (first.kind === "skolem") return unifySkolem(store, first, second, shown(left), shown(right));
  if (second.kind === "skolem") return unifySkolem(store, second, first, shown(right), shown(left));

  // VC Appendix F: equal references unify, and a reference matches nothing else.
  if (first.kind === "ref" || second.kind === "ref") {
    if (first.kind === "ref" && second.kind === "ref" && first.id === second.id) {
      return {
        kind: "progress",
        operations: [],
        message: `${shown(left)} matches ${shown(right)}.`,
      };
    }
    return {
      kind: "failure",
      message: `${shown(left)} does not match ${shown(right)}: ${
        first.kind === "ref" && second.kind === "ref"
          ? "they are different references"
          : "a reference matches only itself"
      }.`,
    };
  }

  // A built-in, such as the type int, is a function too.
  const isFunction = (value: Value): boolean =>
    value.kind === "closure" || value.kind === "builtin";
  // Essential Verse's EqVal: equal values unify, a function too, though
  // functions are otherwise not compared. Two names for one function are one
  // value there (MTup's parts make such names: `p = (int,)` binds p to a
  // tuple of a new part equated with int), and so is a copy a search hands
  // back: the same function term over the same captured values (sameValue).
  if (isFunction(first) && isFunction(second) && sameValue(store, first, second)) {
    return { kind: "progress", operations: [], message: `${shown(left)} matches ${shown(right)}.` };
  }
  if (isFunction(first) && isFunction(second)) {
    return {
      kind: "blocked",
      blocker: {
        reason: "unsupported",
        message: "Function equality is outside this subset.",
        variables: [],
      },
    };
  }

  // Departure from VC, whose u-fail is stuck on any lambda: a function never
  // equals data, so this fails. Waiting would make failure depend on the order
  // of unifications (VC §4.1.1), which the check ahead of a fork relies on.
  if (isFunction(first) || isFunction(second)) {
    const data = isFunction(first) ? second : first;
    return {
      kind: "failure",
      message: `${shown(left)} does not match ${shown(right)}: a function is not ${dataText(data)}.`,
    };
  }

  if (first.kind === "integer" && second.kind === "integer") {
    return first.value === second.value
      ? { kind: "progress", operations: [], message: `${shown(left)} matches ${shown(right)}.` }
      : { kind: "failure", message: `${shown(left)} does not match ${shown(right)}.` };
  }

  // Characters are literals, as integers are: the reference rewriter's
  // EqVal and EqValFail.
  if (first.kind === "char" && second.kind === "char") {
    return first.value === second.value
      ? { kind: "progress", operations: [], message: `${shown(left)} matches ${shown(right)}.` }
      : {
          kind: "failure",
          message: `${shown(left)} does not match ${shown(right)}: they are different characters.`,
        };
  }

  if (first.kind === "tuple" && second.kind === "tuple") {
    if (first.items.length !== second.items.length) {
      return {
        kind: "failure",
        message: `${shown(left)} and ${shown(right)} have different lengths.`,
      };
    }
    return {
      kind: "progress",
      operations: first.items.map((item, index) => {
        const other = second.items[index];
        if (other === undefined) throw new Error("Equal-length tuples must have matching items.");
        return { kind: "unify", left: item, right: other };
      }),
      message: `Match ${formatValue(store, first)} with ${formatValue(store, second)} element by element.`,
    };
  }

  return {
    kind: "failure",
    message: `${shown(left)} does not match ${shown(right)}: ${dataText(first)} is not ${dataText(second)}.`,
  };
}

/** What kind of data a value that is not a function is, for a failure's message. */
function dataText(value: Value): string {
  switch (value.kind) {
    case "integer":
      return "an integer";
    case "char":
      return "a character";
    case "tuple":
      return value.items.length > 0 && value.items.every((item) => item.kind === "char")
        ? "a string"
        : "a tuple";
    case "ref":
      return "a reference";
    case "closure":
    case "builtin":
      return "a function";
    case "variable":
    case "skolem":
      return "an unknown value";
    default:
      return unreachable(value);
  }
}

/**
 * An equation on a skolem, inside a verification. The skolem stands for
 * every argument, so nothing binds it (the authors' test T49: `x = 3` is not
 * true of every x); the equation holds or fails as it would for the value
 * the skolem is, and where the world's assumptions do not say, the world
 * splits on the question (the authors' reduceVarEq). Each answer below is
 * the one the cases above give for a known value of that kind, and the same
 * kind of transition: failure where they fail, blocked where they block.
 */
function unifySkolem(
  store: Store,
  skolem: Extract<Value, { kind: "skolem" }>,
  other: Value,
  skolemShown: string,
  otherShown: string,
): Transition {
  if (store.world === null) throw new Error("A skolem exists only inside a verification.");
  const world = store.world.current;
  const matches: Transition = {
    kind: "progress",
    operations: [],
    message: `${skolemShown} matches ${otherShown}.`,
  };
  const differs = (why: string): Transition => ({
    kind: "failure",
    message: `${skolemShown} does not match ${otherShown}: ${why}.`,
  });
  const is = (id: number, kind: Kind): Question => ({ kind: "is", skolem: id, is: kind });
  /**
   * The equation between two integers, or two characters, once both are
   * known to be such: the facts hold a character as its code point
   * (isCharacter in src/world.state.ts).
   */
  const equalFacts = (right: Term, what: "integers" | "characters"): Transition => {
    const question: Question = {
      kind: "compare",
      comparison: { left: integerTerm(skolem), relation: "=", right },
    };
    const answer = ask(world, question);
    if (answer === "unknown") return { kind: "assume", question };
    return answer === "true" ? matches : differs(`they are different ${what}`);
  };
  const equalIntegers = (right: Extract<Value, { kind: "skolem" | "integer" }>): Transition =>
    equalFacts(integerTerm(right), "integers");
  const functionEquality: Transition = {
    kind: "blocked",
    blocker: {
      reason: "unsupported",
      message: "Function equality is outside this subset.",
      variables: [],
    },
  };
  switch (other.kind) {
    case "variable":
      throw new Error("A variable is bound before a skolem is compared.");
    case "integer": {
      const integer = ask(world, is(skolem.id, "int"));
      if (integer === "unknown") return { kind: "assume", question: is(skolem.id, "int") };
      return integer === "true" ? equalIntegers(other) : differs("it is not an integer");
    }
    case "char": {
      // First whether it is a character at all, then whether it is this one.
      const character = ask(world, is(skolem.id, "char"));
      if (character === "unknown") return { kind: "assume", question: is(skolem.id, "char") };
      if (character === "false") return differs("it is not a character");
      return equalFacts(characterTerm(other.value), "characters");
    }
    case "skolem": {
      if (other.id === skolem.id) {
        if (other.offset !== skolem.offset) return differs("they are different integers");
        // The same value: it matches itself, whatever it is (EqVal), as the
        // machine's own x = x does.
        return matches;
      }
      const kinds = [skolem.id, other.id].map((id) => {
        const question = is(id, "int");
        return { question, answer: ask(world, question) };
      });
      const open = kinds.find(({ answer }) => answer === "unknown");
      if (open !== undefined) return { kind: "assume", question: open.question };
      if (kinds.every(({ answer }) => answer === "true")) return equalIntegers(other);
      if (kinds.some(({ answer }) => answer === "true")) return differs("only one is an integer");
      // Neither is an integer: then whether each is a character. Two
      // characters are an equation of the facts, as two integers are (the
      // authors' solver relates its ground values); values of other kinds
      // are not modelled.
      const characters = [skolem.id, other.id].map((id) => {
        const question = is(id, "char");
        return { question, answer: ask(world, question) };
      });
      const unsure = characters.find(({ answer }) => answer === "unknown");
      if (unsure !== undefined) return { kind: "assume", question: unsure.question };
      if (characters.every(({ answer }) => answer === "true")) {
        return equalFacts(integerTerm(other), "characters");
      }
      if (characters.some(({ answer }) => answer === "true")) {
        return differs("only one is a character");
      }
      return {
        kind: "unmodelled",
        message: `Verify does not model the equation of two unknown values that are neither integers nor characters (${skolemShown} and ${otherShown}).`,
      };
    }
    case "tuple": {
      const model = tupleModel(world, skolem.id);
      if (model.kind === "segments") {
        return matchAppend(store, model.segments, other.items, {
          skolem: skolemShown,
          other: otherShown,
        });
      }
      const settled = settleBeforeMatch(store, skolem.id);
      if (settled !== null) return settled;
      const question: Question = {
        kind: "tuple",
        skolem: skolem.id,
        length: other.items.length,
        // The fresh items take the names of the pattern's variables: (x, y).
        names: other.items.map((item) => {
          const resolved = dereference(store, item);
          const name =
            resolved.kind === "variable" ? store.cells.get(resolved.id)?.name : undefined;
          return name === undefined ? null : partName(name);
        }),
      };
      const answer = ask(world, question);
      if (answer === "unknown") return { kind: "assume", question };
      // A tuple of that length is resolved to its items before it gets here,
      // unless it is longer than the world makes items for.
      if (answer === "true") {
        return {
          kind: "unmodelled",
          message: `Verify does not model a tuple of ${other.items.length} items read at unknown indices.`,
        };
      }
      return differs(`it is not a tuple of ${other.items.length}`);
    }
    case "closure":
    case "builtin": {
      const callable = ask(world, is(skolem.id, "function"));
      if (callable === "unknown") return { kind: "assume", question: is(skolem.id, "function") };
      return callable === "true" ? functionEquality : differs("it is not a function");
    }
    case "ref": {
      const reference = ask(world, is(skolem.id, "reference"));
      if (reference === "false") return differs("it is not a reference");
      return {
        kind: "unmodelled",
        message: "Verify does not model references from outside the call.",
      };
    }
  }
}

/** Whether two cells are one: the same, or aliases of one unknown or one bound cell. */
function sameCell(store: Store, left: VariableId, right: VariableId): boolean {
  if (left === right) return true;
  const root = (id: VariableId): VariableId => {
    let current = id;
    for (;;) {
      const binding = store.cells.get(current)?.binding;
      if (binding?.kind !== "variable") return current;
      current = binding.id;
    }
  };
  return root(left) === root(right);
}

/**
 * Whether two values are the same value, as Essential Verse's EqVal sees
 * two values that are syntactically equal: one cell, equal integers or characters, the
 * same built-in, the same reference, tuples of the same values, or the
 * same closure (sameCell). An unknown is the same only as itself.
 */
function sameValue(store: Store, left: Value, right: Value): boolean {
  const first = dereference(store, left);
  const second = dereference(store, right);
  if (first === second) return true;
  switch (first.kind) {
    case "variable":
      return second.kind === "variable" && first.id === second.id;
    case "integer":
      return second.kind === "integer" && first.value === second.value;
    case "char":
      return second.kind === "char" && first.value === second.value;
    case "builtin":
      return second.kind === "builtin" && first.name === second.name;
    case "ref":
      return second.kind === "ref" && first.id === second.id;
    case "tuple":
      return (
        second.kind === "tuple" &&
        first.items.length === second.items.length &&
        first.items.every((item, index) => {
          const other = second.items[index];
          return other !== undefined && sameValue(store, item, other);
        })
      );
    case "closure": {
      // The same closure: one function term over the same cells. A copy a
      // search hands back captures the cells it was given, and so is the
      // same; two calls that each make a closure capture cells of their own,
      // and are not (the rewriter freshens their names: stuck).
      if (second.kind !== "closure" || first.body !== second.body) return false;
      const names = [...first.environment.keys()];
      return (
        names.length === second.environment.size &&
        names.every((name) => {
          const mine = first.environment.get(name);
          const theirs = second.environment.get(name);
          return mine !== undefined && theirs !== undefined && sameCell(store, mine, theirs);
        })
      );
    }
    default:
      return false;
  }
}
