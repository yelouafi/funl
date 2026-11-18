import type {
  ArithmeticOperator,
  Atom,
  CheckEffect,
  ComparisonOperator,
  Expression,
  Pattern,
  BuiltinName,
} from "./ast.ts";
import type { Kind, Question } from "./world.state.ts";

/**
 * verify, assume and each exist only in verify mode (docs/verify.md): each
 * branch of a verify is a world, an assume runs a callee's declared range
 * on the unknown result of a call, and an each runs a for's body once per
 * kind of item of a tuple of unknown length (src/each.ts).
 */
export type SearchKind = "all" | "one" | "if" | "for" | "check" | "verify" | "assume" | "each";

/**
 * What a for is matched against (MFor), resolved where the for starts, like
 * its destination: each round's item is a new unknown, named item in the
 * round's body, and argument must be the tuple of the items at the end.
 */
export interface SearchInput {
  readonly argument: Value;
  readonly item: string;
}

/** A function term, as verify names the function it checks. */
export type Lambda = Extract<Atom, { readonly kind: "lambda" }>;

/** if and for search a condition: its branches hold or fail rather than produce results. */
export function searchesCondition(kind: SearchKind): boolean {
  return kind === "if" || kind === "for";
}

/**
 * What a nested search runs. An if searches its condition like one does, in
 * order and committing to the first success, but then continues with a body
 * instead of returning the condition's value.
 */
export type SearchRequest =
  | { readonly kind: "all" | "one"; readonly body: Expression }
  /** Collects its body's results like all, then requires the effect's count. */
  | { readonly kind: "check"; readonly effect: CheckEffect; readonly body: Expression }
  | {
      readonly kind: "if";
      /** The condition without its declarations, which the search creates up front. */
      readonly body: Expression;
      readonly declared: readonly string[];
      readonly thenBody: Expression;
      readonly elseBody: Expression;
    }
  | {
      /**
       * Searches its condition one success at a time, like VC's split: each
       * success's body runs before the condition looks for the next.
       */
      readonly kind: "for";
      readonly body: Expression;
      readonly declared: readonly string[];
      readonly each: Expression;
      /** A for matched against a value (MFor): see SearchInput. */
      readonly input?: SearchInput;
    }
  | {
      /**
       * The authors' `verify(u){ u ⇝ at; check<fx>{ body } }` for one closure:
       * body is the function's body with its checked part inside check<fx>,
       * and declared are the parameter's names, matched against a skolem.
       */
      readonly kind: "verify";
      readonly lambda: Lambda;
      readonly body: Expression;
      readonly declared: readonly string[];
    }
  | {
      /**
       * A declared range run on the result of a call taken by declaration
       * (the authors' `z = range[sk]` of Skolemise). The call returned, so
       * the range accepted its result: an alternative that fails is not a
       * failure of the program but a world that cannot be, and is discharged.
       */
      readonly kind: "assume";
      readonly body: Expression;
      /** How the source names the callee whose range this is: `g`. */
      readonly callee: string;
      /** What rules a world out when the range rejects: by default `g's declared range`. */
      readonly ruledOutBy?: string;
    }
  | {
      /**
       * `for (c: x) { body }` over a skolem tuple x of unknown length,
       * inside a verification: the body runs once on an item of each kind
       * x's items may be, in a branch of its own, and the for then asks the
       * world whether every item is of a kind whose round succeeded
       * (eachInto in src/each.ts).
       */
      readonly kind: "each";
      /** The for's body, run once per round. */
      readonly body: Expression;
      /** The for's variable, bound to the round's item: `c`. */
      readonly item: string;
      /**
       * A for matched against a value (MFor, a function's tail): each
       * round's own input, a local unknown its body matches, named as
       * SearchInput.item; the for's tuple must equal the argument.
       */
      readonly input?: SearchInput;
      /** The tuple the for runs over, and how the source names it: `x`. */
      readonly tuple: SkolemId;
      readonly shown: string;
      /** One round per kind: the item, a skolem of exactly that kind. */
      readonly rounds: readonly { readonly kind: Kind; readonly item: SkolemId }[];
      /**
       * The world's first skolem made for this search: its items and
       * whatever its bodies make. A question about one asks about a value
       * made inside the for (its item beyond its kind, say), and abandons
       * the world.
       */
      readonly base: SkolemId;
      /**
       * How many skolems the world kept, when the search started, of each
       * sort that a call taken by declaration or an ascription adds. More at
       * the end means a body made one, which this search does not follow.
       */
      readonly before: number;
      /**
       * Whether the body may choose (expressionMayChoose). Its rounds then
       * fork where a run's rounds fork the for's branch, so the search
       * waits as a choice does, and holds later choices back until it ends
       * (stepBranch in src/machine.ts).
       */
      readonly chooses: boolean;
      /**
       * Whether the for filters its items (`for (c: x; c > 0) { c }`): each
       * round then runs the filter and the body as a for of its own, and
       * gives its item's segment of the result, a tuple of the results it
       * keeps for the item (forTuple in src/each.results.ts).
       */
      readonly filtered: boolean;
    };

/**
 * One call a verification is running: its function term. Each call has an
 * object of its own, so its identity tells two calls of one function apart.
 */
export interface Call {
  readonly lambda: Lambda;
  /**
   * An inlined call: the closure called, its argument and how the source
   * names the callee. An ascription its body ends in is skolemised only
   * with these (src/skolemise.ts). Absent for the verification's own
   * function, and for the matches of a call taken by declaration.
   */
  readonly inlined?: {
    readonly closure: Extract<Value, { readonly kind: "closure" }>;
    readonly argument: Value;
    readonly name: string;
  };
}

/**
 * The calls work runs inside, innermost first: a verification's own function,
 * then each call it inlined. A call to a function already on the chain is
 * re-entrant (recursion), which verify does not unfold.
 */
export interface CallChain {
  readonly call: Call;
  readonly outer: CallChain | null;
}

/**
 * The rounds of for bodies work belongs to, innermost first: a round's body
 * and all it becomes, its calls, searches and nested fors included. Round
 * numbers come from the search the work runs in.
 */
export interface RoundChain {
  readonly round: number;
  readonly outer: RoundChain | null;
}

/**
 * The operand steps a piece of work belongs to, innermost first: each is the
 * temporary an operand step names (Equal.operand), so an operator that waits
 * for it (arithmetic.waits) knows its work is unfinished while any piece
 * of work carries it.
 */
export interface OperandChain {
  readonly operand: VariableId;
  readonly outer: OperandChain | null;
}

/**
 * What a call taken by declaration gives, instead of running the body:
 * the declared count and the declared range. It is a proof step with hypotheses, which the call site must establish
 * before it uses one (src/declaration.ts).
 */
export interface Declaration {
  readonly effect: CheckEffect;
  /** The range's match, run on the result bound to `input`. */
  readonly range: { readonly input: string; readonly check: Expression };
  /**
   * Who stands behind the count and the results. "verification": the
   * function's own verification, whose verdict the report holds the caller
   * to. "assumption": the verification assumes it of its own argument, an
   * unknown function behind a function type of its parameter.
   */
  readonly vouched: "verification" | "assumption";
}

export type VariableId = number;
export type Environment = ReadonlyMap<string, VariableId>;
export type Variable = { readonly kind: "variable"; readonly id: VariableId };

export type Value =
  | { readonly kind: "integer"; readonly value: bigint }
  /** A character, one Unicode code point (see the char atom). */
  | { readonly kind: "char"; readonly value: string }
  | Variable
  | { readonly kind: "tuple"; readonly items: readonly Value[] }
  | {
      readonly kind: "closure";
      readonly parameter: Pattern;
      readonly body: Expression;
      readonly environment: Environment;
      /**
       * The function term it was made from, where a call inside a
       * verification finds what the term declares. A closure built by hand,
       * without one, declares nothing.
       */
      readonly lambda?: Lambda;
      /**
       * Made inside a verification, and where. No verification checks such
       * a closure (only those the program's own run makes are verified), so
       * a call to it is never taken by what its term declares. "matches":
       * by the parameter's matches of the function being verified, so a
       * contract's wrapper made there states what the verification assumes
       * of its argument. "body": anywhere else, where a wrapper assumes
       * nothing: whatever it wraps must be shown to keep the type.
       */
      readonly inside?: "matches" | "body";
    }
  /** A built-in function, such as the type `int` or the reference operation `write`. */
  | { readonly kind: "builtin"; readonly name: BuiltinName }
  /** An updatable reference; its current value lives in the branch's heap. */
  | { readonly kind: "ref"; readonly id: RefId }
  /**
   * An unknown constant of a verification, plus a literal when it is an
   * integer: `x + 1`. Unlike a variable it is ground and nothing binds it;
   * what is assumed about it is in the store's world (src/world.ts).
   */
  | { readonly kind: "skolem"; readonly id: SkolemId; readonly offset: bigint };

export type RefId = number;
export type SkolemId = number;

export type Operation =
  | {
      readonly kind: "evaluate";
      readonly expression: Expression;
      readonly environment: Environment;
      readonly destination: Value;
      /**
       * Starts a new frame for this work: a function body's call, like `fact(2)`,
       * or one round of a for's body, like `for #2`.
       */
      readonly frame?: string;
      /** Verify mode only: this work, and what it becomes, runs inside this call. */
      readonly call?: Call;
      /** One round of a for's body: this work, and what it becomes, belongs to it. */
      readonly round?: number;
      /** An operand step's temporary: this work, and what it becomes, belongs to it. */
      readonly operand?: VariableId;
    }
  | { readonly kind: "unify"; readonly left: Value; readonly right: Value }
  | {
      readonly kind: "arithmetic";
      readonly operator: ArithmeticOperator;
      readonly left: Value;
      readonly right: Value;
      readonly destination: Value;
      /** The operand steps whose work must be done first (OperandChain). */
      readonly waits?: readonly VariableId[];
    }
  | {
      readonly kind: "compare";
      readonly operator: ComparisonOperator;
      readonly left: Value;
      readonly right: Value;
      readonly destination: Value;
      readonly waits?: readonly VariableId[];
    }
  | {
      readonly kind: "apply";
      /** How the source names the callee, for labelling the call: `fact`. */
      readonly name: string;
      readonly callee: Value;
      readonly argument: Value;
      readonly destination: Value;
      /**
       * Set on a type check that has already returned its unknown argument (see
       * checkType): only the check remains, so its destination is not unified.
       */
      readonly returned?: true;
      /**
       * Verify mode only: when first reached, this call to a function verify
       * cannot run (recursion, an unknown function) had an unknown in its
       * argument or its function's captures. The body could have bound it
       * then, before whatever binds it later, so the call is never taken by
       * declaration: it waits, and if the unknown comes the world is given up.
       */
      readonly late?: true;
    }
  | { readonly kind: "choose"; readonly alternatives: readonly (readonly Operation[])[] }
  | {
      /**
       * Verify mode only: check the closure just made of this function term,
       * as MFUN sequences a `verify{}` before the lambda it produces.
       */
      readonly kind: "verify";
      readonly lambda: Lambda;
      readonly environment: Environment;
    }
  | {
      /**
       * Verify mode only: the rest of a call taken by its declaration, once
       * the parameter's matches (work that carries `call`) are done and the
       * argument is ground. The call then fails or returns as declared, its
       * result an unknown the declaration describes.
       */
      readonly kind: "opaque";
      readonly call: Call;
      /** How the source names the callee, for naming the call and its result: `g`. */
      readonly name: string;
      readonly declaration: Declaration;
      /** The callee's scope with the parameter's names bound, for the range. */
      readonly environment: Environment;
      readonly argument: Value;
      readonly destination: Value;
      /** The result's skolem, once the step that makes it has run. */
      readonly result: SkolemId | null;
      /**
       * Skolemise of an ascription the inlined call's body ends in, not a
       * call taken by declaration: how the ascription's type is written,
       * `int`, for the trace.
       */
      readonly ascribed?: string;
      /**
       * For Skolemise: what the assertion runs as instead, and the names
       * whose cells its dropped part reads. Once the work before it is
       * done, a name holding an unknown, or an argument or capture of the
       * call that does, means the dropped part might bind it: then this
       * runs as written (src/skolemise.ts).
       */
      readonly unlessOpen?: { readonly body: Expression; readonly reads: readonly string[] };
    }
  | {
      /**
       * Verify mode only: a call to an unknown type in the argument
       * (callToType in src/declaration.ts), taken as one result or none. Like
       * the rest of a call taken by declaration, it waits as a choice does,
       * then splits on whether the call returns; its result is an unknown
       * of which nothing is known.
       */
      readonly kind: "type-call";
      /** How the source names the type, for naming the call and its result: `t`. */
      readonly name: string;
      readonly argument: Value;
      readonly destination: Value;
      /** The result's skolem, once the step that makes it has run. */
      readonly result: SkolemId | null;
    }
  | {
      /** Verify mode only: run a declared range on a call's unknown result. */
      readonly kind: "assume";
      readonly check: Expression;
      /** How the source names the callee whose range this is: `g`. */
      readonly callee: string;
      /** As for the assume search. */
      readonly ruledOutBy?: string;
      readonly environment: Environment;
      readonly destination: Value;
    }
  | {
      /**
       * The rest of a for, after a success's body: the condition's remaining
       * alternatives, as VC's split passes them on in a lambda. Its task keeps
       * the for's task id, under which the branch keeps the condition's search.
       */
      readonly kind: "for-next";
      readonly expression: Extract<Expression, { readonly kind: "for" }>;
      readonly environment: Environment;
      readonly destination: Value;
      readonly input?: SearchInput;
    }
  | {
      /**
       * A for's tuple, once its condition is done: as Essential Verse's
       * cons of each body, it exists only when every round's body is a
       * value, so it waits while work of one of rounds is unfinished.
       */
      readonly kind: "for-result";
      readonly rounds: readonly number[];
      readonly items: readonly Value[];
      readonly destination: Value;
    };

export interface Blocker {
  /**
   * `broken`: a check whose results have the wrong count. Essential Verse
   * has no rule for it, so the check stays as it is, stuck for good: no
   * binding wakes it, and the rest of its branch still runs (and may fail).
   */
  readonly reason:
    | "unknown"
    | "choice-order"
    | "effect-order"
    | "unsupported"
    | "search"
    | "rigid"
    | "broken";
  readonly message: string;
  readonly variables: readonly VariableId[];
}

export type Transition =
  | {
      readonly kind: "collect";
      readonly search: SearchRequest;
      readonly environment: Environment;
      readonly destination: Value;
    }
  | {
      readonly kind: "progress";
      readonly operations: readonly Operation[];
      readonly message: string;
    }
  | { readonly kind: "fork"; readonly alternatives: readonly (readonly Operation[])[] }
  | { readonly kind: "blocked"; readonly blocker: Blocker }
  | { readonly kind: "failure"; readonly message: string }
  /**
   * Inside a verification: the operation's outcome depends on a skolem and the
   * world's assumptions do not settle it. Nothing has changed; the world
   * splits on the question, and the operation runs again in each copy.
   */
  | { readonly kind: "assume"; readonly question: Question }
  /**
   * Inside a verification: the operation is outside what verify models (a
   * reference, an unknown function). The world is abandoned and the verdict
   * is inconclusive, never a guess.
   */
  | { readonly kind: "unmodelled"; readonly message: string }
  /**
   * Inside a verification: what this world assumes cannot be, as when a
   * callee's declared range rejects every result the call could have. The
   * world stands for no run and is dropped (the authors' VUnsat).
   */
  | {
      readonly kind: "discharge";
      readonly message: string;
      /**
       * What of a callee's declaration rules the world out, with the callee
       * as the source names it: "g's declared range". The discharge is then
       * relative to that declaration: no run comes here if the callee keeps
       * it. Absent where the world's own assumptions contradict each other,
       * which holds whatever is declared.
       */
      readonly declaration?: string;
    }
  /**
   * An error that stops the branch, and every search waiting on it, such as
   * a verification's own check with the wrong count, searches nested too
   * deep, or an inner branch's error passed on. Unlike failure it is not an
   * answer of the logic program. (A broken check in the program is stuck.)
   */
  | { readonly kind: "error"; readonly message: string };
