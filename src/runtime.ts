import type {
  ArithmeticOperator,
  CheckEffect,
  ComparisonOperator,
  Expression,
  Pattern,
  BuiltinName,
} from "./ast.ts";

export type SearchKind = "all" | "one" | "if" | "for" | "check";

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
    };

export type VariableId = number;
export type Environment = ReadonlyMap<string, VariableId>;
export type Variable = { readonly kind: "variable"; readonly id: VariableId };

export type Value =
  | { readonly kind: "integer"; readonly value: bigint }
  | Variable
  | { readonly kind: "tuple"; readonly items: readonly Value[] }
  | {
      readonly kind: "closure";
      readonly parameter: Pattern;
      readonly body: Expression;
      readonly environment: Environment;
    }
  /** A built-in function, such as the type `int` or the reference operation `write`. */
  | { readonly kind: "builtin"; readonly name: BuiltinName }
  /** An updatable reference; its current value lives in the branch's heap. */
  | { readonly kind: "ref"; readonly id: RefId };

export type RefId = number;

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
    }
  | { readonly kind: "unify"; readonly left: Value; readonly right: Value }
  | {
      readonly kind: "arithmetic";
      readonly operator: ArithmeticOperator;
      readonly left: Value;
      readonly right: Value;
      readonly destination: Value;
    }
  | {
      readonly kind: "compare";
      readonly operator: ComparisonOperator;
      readonly left: Value;
      readonly right: Value;
      readonly destination: Value;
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
    }
  | { readonly kind: "choose"; readonly alternatives: readonly (readonly Operation[])[] }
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
    };

export interface Blocker {
  readonly reason: "unknown" | "choice-order" | "effect-order" | "unsupported" | "search" | "rigid";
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
   * A broken check, such as `f(x)` giving no result or two. Unlike failure it
   * is not an answer of the logic program: the branch stops with the error,
   * and so does every search waiting on it.
   */
  | { readonly kind: "error"; readonly message: string };
