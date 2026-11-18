/** The core is deliberately small: compound arguments are named before application. */
import { ScopeError } from "./source.ts";
import type { SourceRange } from "./source.ts";

interface SourceNode {
  /** Present on parsed nodes; optional for manually constructed core programs. */
  readonly source?: SourceRange;
}

/**
 * A function parameter: a name, or a tuple of patterns such as `(lo, hi)`. A
 * call unifies the argument with the pattern, so an argument of another shape
 * makes the call fail rather than raising an error. The parser always gives a
 * name, as Essential Verse's `λu. u ⇝ t`: a tuple parameter is MTup's
 * equation in the body (see parameterPattern). Tuples remain for ASTs built
 * by hand and for describing the argument's shape.
 */
export type Pattern = SourceNode &
  (
    | { readonly kind: "name"; readonly name: string }
    | { readonly kind: "tuple"; readonly items: readonly Pattern[] }
  );

/**
 * Built-in types. As the VC paper suggests for Verse (§8), a type is a partial
 * identity function: `int[3]` returns 3, and `int[(1, 2)]` fails. `any` is the
 * total identity, as Essential Verse's prelude `any(x:any) := x`: it accepts
 * every value, so `x: any` binds x to whatever it matches.
 *
 * `type` is the type of the values that can be applied as types: `type[v]`
 * returns v when v is a function, whether a closure, a built-in such as
 * `int` or `type` itself, or a `type{…}` wrapper, and fails on an integer, a
 * tuple or a reference. Essential Verse's prelude has no `type` (a free name
 * there is an unknown constant, so `type[v]` is stuck); funl follows shipped
 * Verse, where `t: type` is written for a parameter that is a type.
 *
 * `char` is the reference rewriter's prelude `char`, `isChar$[x]; x`: it
 * returns a character and fails on any other value. A string is a tuple of
 * characters, as in the rewriter (see the char atom), so `tuple["ab"]` holds.
 *
 * `string` holds of a tuple whose every item is a character, `()` (`""`)
 * included: `string[x]` is `tuple[x]` and then `char` of each item. The
 * rewriter's prelude has no `string`; shipped Verse's `string` is `[]char`,
 * the same set of values (an approved departure, docs/departures.md).
 */
export type TypeName = "int" | "char" | "string" | "tuple" | "any" | "type";

/**
 * Updatable references, as in VC Appendix F: `alloc(v)` creates one holding v,
 * `read(r)` returns its value, and `write(r, v)` replaces it, returning ().
 */
export type EffectName = "alloc" | "read" | "write";

/**
 * Pure built-in functions that compute a value: `ord` gives a character's
 * code point, an integer (funl's own; the rewriter has none, an approved
 * departure in docs/departures.md). Neither a type nor a reference
 * operation.
 */
export type ComputeName = "ord";

/** Built-in functions, reserved names whose values are applied like any function. */
export type BuiltinName = TypeName | EffectName | ComputeName;

export const builtinNames: readonly BuiltinName[] = [
  "int",
  "char",
  "string",
  "tuple",
  "any",
  "type",
  "alloc",
  "read",
  "write",
  "ord",
];

export function isTypeName(name: BuiltinName): name is TypeName {
  switch (name) {
    case "int":
    case "char":
    case "string":
    case "tuple":
    case "any":
    case "type":
      return true;
    case "alloc":
    case "read":
    case "write":
    case "ord":
      return false;
  }
}

/** Whether a built-in is a reference operation: alloc, read or write. */
export function isEffectName(name: BuiltinName): name is EffectName {
  switch (name) {
    case "alloc":
    case "read":
    case "write":
      return true;
    case "int":
    case "char":
    case "string":
    case "tuple":
    case "any":
    case "type":
    case "ord":
      return false;
  }
}

/**
 * How many results `check<effect>{e}` requires of e, as in Essential Verse:
 * succeeds exactly one, decides at most one, fails none, and iterates any
 * number (the reference rewriter's Effect: Fails, Succeeds, Decides,
 * Iterates). A count outside that leaves the check stuck, not failed. Verse's
 * `f(x)` is `check<succeeds>{f[x]}`.
 */
export type CheckEffect = "succeeds" | "decides" | "fails" | "iterates";

export const checkEffects: readonly CheckEffect[] = ["succeeds", "decides", "fails", "iterates"];

/**
 * The count a function has when none is written. As in Verse, a function
 * with no count effect is `<succeeds>`: the reference rewriter makes `x => e`
 * a function with effSucceeds, and verifies it.
 */
export const defaultEffect: CheckEffect = "succeeds";

/**
 * Shipped Verse's heap effects: what state outside the call a function may
 * read, write or allocate. `<transacts>` is all three and `<computes>` none.
 * They come from shipped Verse, not from the notes or the authors' rewriter,
 * which ignores side effects.
 */
export type HeapEffect = "reads" | "writes" | "allocates";

export const heapEffects: readonly HeapEffect[] = ["reads", "writes", "allocates"];

/**
 * The effects of a function or a function type, `(p)<decides><reads>`.
 * Without a count written the parser sets `defaultEffect`, <succeeds>, as
 * Verse does, and marks it `defaulted`, so a message can say the function
 * wrote none. Without a heap effect the function may touch any state, as
 * Verse's default allows, and none is checked. heap lists the effects in
 * heapEffects' order; it is empty for `<computes>`. A function term built by
 * hand without `declared` (a type's predicate, `type{t}`) has no count and
 * is not verified.
 */
export interface Effects {
  readonly effect?: CheckEffect;
  /** No count was written: effect is defaultEffect. */
  readonly defaulted?: true;
  readonly heap?: readonly HeapEffect[];
}

/**
 * A function's declared effects, `(p)<fx> => e`. As in Essential Verse they do
 * not change a run: the authors' rewriter ignores <fx> outside verify, and
 * only verify checks the body against it. funl's one exception: `type[f]`
 * fails when f is declared <iterates> (docs/departures.md). domain counts the statements at the
 * start of the body, along its spine of sequences (through exists), that match
 * the parameter; verify checks the rest, as `p := (u ⇝ at); check<fx>{…}`.
 */
export interface DeclaredEffect extends Effects {
  readonly domain: number;
  /** A contract's wrapper (MFUN): its body calls the function it wraps. */
  readonly contract?: true;
}

/**
 * A function's declared range, from Verse's definition form `f(p)<fx>: t :=
 * e`, or from `(p)<fx> => (:t = e)`, the same core: Essential Verse
 * desugars either to `function(p)<fx>{ e |> t }`, the body `e |> t` (an
 * ascription node), which matched in the range is `y := e;
 * check<succeeds>{ t[y] }` (TOfTypeVR): the call gives t's result for y, and
 * a result t rejects breaks the check, an error, whatever the effect (the
 * rewriter is stuck there). A function has one when its body, after the
 * parameter's matches and through the names it declares, is an ascription.
 * t is in the parameters' scope, so it may mention them. check is
 * `t[input]` on its own, for verify to run on an unknown result where a
 * call is taken by its declaration; domain counts the parameter's match
 * statements at the start of the body.
 */
export interface DeclaredRange {
  readonly input: string;
  readonly check: Expression;
  readonly domain: number;
}

/**
 * A function's body as verify runs it, the authors'
 * `verify(u){ u ⇝ at; check<fx>{ body ⇝ bt } }`: the parameter's matches
 * stay outside, so an argument they reject is not a call, and the rest, in
 * `check`, must give the count the effect allows. A name the matches do not
 * mention is declared inside the check, as the authors' `q` is: the checked
 * part binds it, and a search cannot bind a variable from outside it. Null
 * without a count effect, which leaves nothing to check. One result per
 * function term, so its nodes keep their identity across verifications.
 */
export function checkedBody(
  lambda: Extract<Atom, { readonly kind: "lambda" }>,
): CheckedBody | null {
  const effect = lambda.declared?.effect;
  if (lambda.declared === undefined || effect === undefined) return null;
  const known = checkedBodies.get(lambda);
  if (known !== undefined) return known;
  const { names, matches, rest } = bodySpine(lambda.body, lambda.declared.domain);
  const matched = new Set(matches.flatMap((match) => [...freeVariables(match)]));
  const inside = names.filter((name) => !matched.has(name));
  const check: CheckedBody["check"] = {
    kind: "check",
    effect,
    body: exists(inside, rest),
    ...(rest.source === undefined ? {} : { source: rest.source }),
  };
  const body = exists(
    names.filter((name) => matched.has(name)),
    matches.reduceRight<Expression>(
      (second, first) => ({ kind: "sequence", first, second }),
      check,
    ),
  );
  const checked = { body, check };
  checkedBodies.set(lambda, checked);
  return checked;
}

/**
 * The start of a function's body: the first `domain` statements along its
 * spine of sequences, which match the parameter, the names the spine
 * declares on the way (through exists), and what follows. The walk stops
 * once the domain statements are taken: an exists after them belongs to the
 * body, and moving it out would capture a name a match refers to, like the
 * outer x of an occurrence `'1 = x` in `(x) => { x := 4; x }`.
 */
export function bodySpine(
  body: Expression,
  domain: number,
): {
  readonly names: readonly string[];
  readonly matches: readonly Expression[];
  readonly rest: Expression;
} {
  const names: string[] = [];
  const matches: Expression[] = [];
  let rest = body;
  for (;;) {
    if (rest.kind === "exists" && matches.length < domain) {
      names.push(rest.name);
      rest = rest.body;
    } else if (matches.length < domain && rest.kind === "sequence") {
      matches.push(rest.first);
      rest = rest.second;
    } else break;
  }
  return { names, matches, rest };
}

/**
 * A contract's wrapper (MFUN) taken apart: after the parameter's matches its
 * body is `q := f[p]; q ⇝ bt`, the call to the wrapped function and the
 * range's match on its result. Null for any other function.
 */
export function contractCall(lambda: Extract<Atom, { readonly kind: "lambda" }>): {
  readonly wrapped: Atom;
  readonly input: string;
  readonly check: Expression;
} | null {
  if (lambda.declared?.contract !== true) return null;
  let { rest } = bodySpine(lambda.body, lambda.declared.domain);
  // The wrapper's own names, like q, may come after its matches.
  while (rest.kind === "exists") rest = rest.body;
  if (rest.kind !== "sequence" || rest.first.kind !== "equal") return null;
  const { left, right } = rest.first;
  if (left.kind !== "variable" || right.kind !== "apply" || right.assumed === undefined) {
    return null;
  }
  return { wrapped: right.callee, input: left.name, check: rest.second };
}

export interface CheckedBody {
  readonly body: Expression;
  /** The `check<fx>` node around the checked part: verify's obligation. */
  readonly check: Extract<Expression, { readonly kind: "check" }>;
}

const checkedBodies = new WeakMap<Expression, CheckedBody>();

/**
 * Effects as written: `<decides><reads>`, `<computes>` for no heap effect,
 * `<transacts>` for all. A defaulted count is not written, so not shown.
 */
export function effectsText(effects: Effects): string {
  const parts: string[] = [];
  if (effects.effect !== undefined && effects.defaulted !== true) parts.push(effects.effect);
  const heap = effects.heap;
  if (heap !== undefined) {
    if (heap.length === 0) parts.push("computes");
    else if (heap.length === heapEffects.length) parts.push("transacts");
    else parts.push(...heap);
  }
  return parts.map((part) => `<${part}>`).join("");
}

/**
 * A finding against a function's count, worded for how the count came:
 * "declared <decides>, but this function may give several results", or,
 * where none was written, "a function with no effect is <succeeds>, but
 * this one may fail" ("no count effect" where a heap effect is written).
 * claim completes "this function …".
 */
export function countFindingText(declared: DeclaredEffect, claim: string): string {
  const effect = declared.effect ?? defaultEffect;
  const type = declared.contract === true;
  if (declared.defaulted === true) {
    // `(x)<reads> => e` has an effect, but no count.
    const none = declared.heap === undefined ? "no effect" : "no count effect";
    return type
      ? `a function type with ${none} is <${effect}>, but a function of this type ${claim}`
      : `a function with ${none} is <${effect}>, but this one ${claim}`;
  }
  return `declared <${effect}>, but ${type ? "a function of this type" : "this function"} ${claim}`;
}

export type ArithmeticOperator = "+" | "-" | "*";
export type ComparisonOperator = "<" | "<=" | ">" | ">=";

export type Atom = SourceNode &
  (
    | { readonly kind: "integer"; readonly value: bigint }
    /**
     * A character, the reference rewriter's `LChar`: one Unicode code point,
     * a literal like an integer, equal only to itself. A string literal
     * `"ab"` is no atom of its own: as the rewriter's srcToTerm, the parser
     * lowers it to the tuple of its characters, `('a', 'b')`, and `""` to
     * `()`.
     */
    | { readonly kind: "char"; readonly value: string }
    | {
        readonly kind: "variable";
        readonly name: string;
        /**
         * A bare name in a parameter, `(x) => e`: an occurrence of the x in
         * scope, as in Essential Verse, which the parser compiles to
         * `'1 = x`. An unbound one was likely meant to bind, so the scope
         * check says how.
         */
        readonly occurrence?: true;
      }
    | { readonly kind: "tuple"; readonly items: readonly Atom[] }
    | {
        readonly kind: "lambda";
        readonly parameter: Pattern;
        readonly body: Expression;
        readonly declared?: DeclaredEffect;
        readonly range?: DeclaredRange;
      }
    | { readonly kind: "builtin"; readonly name: BuiltinName }
    /**
     * The current value of the var `name`: a read of its reference, taken when
     * the enclosing step resolves its names. The parser writes it for each plain
     * `x` that refers to a var.
     */
    | { readonly kind: "current"; readonly name: string }
  );

/** What a for is matched against (MFor): see the for expression. */
export interface ForInput {
  readonly argument: Atom;
  readonly item: string;
}

export type Expression = SourceNode &
  (
    | Atom
    | { readonly kind: "exists"; readonly name: string; readonly body: Expression }
    /**
     * Verse's `var x := value; body`: x names a fresh reference holding value,
     * and reads of x in body are written as current atoms.
     */
    | {
        readonly kind: "var";
        readonly name: string;
        readonly value: Expression;
        readonly body: Expression;
      }
    /** Verse's `set x = value`: write value to the var x's reference, returning (). */
    | { readonly kind: "set"; readonly name: string; readonly value: Expression }
    | {
        readonly kind: "equal";
        readonly left: Atom;
        readonly right: Expression;
        /**
         * A step the parser writes to name an operand of an operator, left
         * the temporary: the operator's `waits` lists it, and waits until all
         * the work this step starts is done (see the arithmetic expression).
         */
        readonly operand?: true;
      }
    | { readonly kind: "sequence"; readonly first: Expression; readonly second: Expression }
    | { readonly kind: "choice"; readonly left: Expression; readonly right: Expression }
    | { readonly kind: "all" | "one"; readonly body: Expression }
    /** Collects body's results like all, then requires effect's count of them. */
    | { readonly kind: "check"; readonly effect: CheckEffect; readonly body: Expression }
    | {
        readonly kind: "if";
        /** Succeeds or fails; there are no booleans. Its leading declarations scope over thenBody. */
        readonly condition: Expression;
        readonly thenBody: Expression;
        readonly elseBody: Expression;
      }
    | {
        readonly kind: "for";
        /** Like an if condition; the body runs once for each of its successes, in order. */
        readonly condition: Expression;
        readonly body: Expression;
        /**
         * Essential Verse's MFor, `x ⇝ for(t0){t1}`: the for is matched
         * against argument. Each round's item is a new unknown, named item
         * in that round's body, which matches it against t1; once the
         * condition has no success left, argument must be the tuple of the
         * rounds' items. Absent for a for used as an expression.
         */
        readonly input?: ForInput;
      }
    | { readonly kind: "fail" }
    | {
        readonly kind: "arithmetic";
        readonly operator: ArithmeticOperator;
        readonly left: Atom;
        readonly right: Atom;
        /**
         * The temporaries naming its operands' parts, whose steps (marked
         * operand) must have no work left before it runs. In Essential Verse
         * the operands' statements stay in the primitive's argument, which is
         * reduced only once it is a value: `8 - (3 * y; 3)` waits for `3 * y`.
         */
        readonly waits?: readonly string[];
      }
    | {
        readonly kind: "compare";
        readonly operator: ComparisonOperator;
        readonly left: Atom;
        readonly right: Atom;
        /** As for arithmetic. */
        readonly waits?: readonly string[];
      }
    | {
        readonly kind: "apply";
        readonly callee: Atom;
        readonly argument: Atom;
        /**
         * A contract's call to the function it wraps, when the function term
         * declares effects: verify assumes the call has them if the function
         * is unknown, as the authors' verify assumes a count of a skolem function.
         */
        readonly assumed?: Effects;
        /**
         * A type checking a value, from `x: t` or `:t`: t[x']. The analysis
         * runs such a call where it is made, so what the type's checks learn
         * about the value (`n >= 0`) becomes a fact of the caller's path.
         */
        readonly typeCheck?: true;
      }
    /**
     * Essential Verse's assertion `value |><effect> type` (OfType). The
     * assertion is that value has type t. Outside a verification the
     * authors' rewriter runs it as the call t[value] (reduceOfType), and so
     * does funl. Inside one it is Skolemise's (see the ascription
     * expression and src/skolemise.ts), and where it came from decides
     * which verification stands behind it:
     *
     * - "range": `:t` matched in a function's range, its body or a function
     *   type's result (Mcolon1), effect being the function's; value is the
     *   matched input, which nothing else binds.
     * - "domain": the end of an ascription matched in a domain, a statement
     *   `z: t := e` (TOfTypeVD), after the check that t accepts value;
     *   effect is <succeeds>.
     * - "forget": made by verify, never by the parser: the value of an
     *   ascription of a function made inside the verification, already
     *   computed and checked, which is to be forgotten (src/skolemise.ts).
     *   Run, it is the value itself.
     */
    | {
        readonly kind: "ofType";
        readonly value: Atom;
        readonly type: Atom;
        readonly effect: CheckEffect;
        readonly position: "range" | "domain" | "forget";
      }
    /**
     * Essential Verse's `e |><effect> t` matched in a function's range: a
     * declared range `f(p)<fx>: t := e`, and an ascription `:t = e` or
     * `z: t := e` where the body's value comes from (the end of a block, an
     * if's branches, a choice's alternatives). effect is the function's
     * (Verse's `Succeeds ∩ fx`, TOfTypeXR). body is what the function's own
     * verification and a run do with it, TOfTypeVR: `y := e;
     * check<succeeds>{ t[y] }`, whose check applies this same type atom
     * (so the type is a part of the body, not a part of its own). A
     * caller's verification that runs the function's body skolemises it
     * instead (Skolemise): the value is an unknown t accepts, and e is not
     * run (src/skolemise.ts).
     */
    | {
        readonly kind: "ascription";
        readonly type: Atom;
        readonly effect: CheckEffect;
        readonly body: Expression;
      }
  );

export function integer(value: number | bigint): Atom {
  if (typeof value === "number" && !Number.isSafeInteger(value)) {
    throw new Error("Integer literals must be safe integers or bigint values.");
  }
  return { kind: "integer", value: BigInt(value) };
}

/**
 * A string's characters: its Unicode code points, as the rewriter's Haskell
 * Char is one (not UTF-16 units, nor grapheme clusters).
 */
export function codePoints(value: string): string[] {
  return Array.from(value);
}

/** A character atom; value must be exactly one Unicode code point. */
export function char(value: string): Atom {
  if (codePoints(value).length !== 1) throw new Error("A character holds exactly one code point.");
  return { kind: "char", value };
}

/** A string as the parser lowers it: the tuple of its characters. */
export function string(value: string): Atom {
  return { kind: "tuple", items: codePoints(value).map(char) };
}

export function variable(name: string): Atom {
  return { kind: "variable", name };
}

export function tuple(...items: Atom[]): Atom {
  return { kind: "tuple", items };
}

/**
 * A function term. Without `declared` it has no count and is not verified,
 * unlike one the parser reads, which has <succeeds> where none is written.
 */
export function lambda(
  parameter: string | Pattern,
  body: Expression,
  declared?: DeclaredEffect,
): Atom {
  return {
    kind: "lambda",
    parameter: typeof parameter === "string" ? { kind: "name", name: parameter } : parameter,
    body,
    ...(declared === undefined ? {} : { declared }),
  };
}

/** A built-in such as `int` or `write`: a function value, applied or passed around. */
export function builtin(name: BuiltinName): Atom {
  return { kind: "builtin", name };
}

/** The current value of the var `name`. */
export function current(name: string): Atom {
  return { kind: "current", name };
}

export function declareVar(name: string, value: Expression, body: Expression): Expression {
  return { kind: "var", name, value, body };
}

export function set(name: string, value: Expression): Expression {
  return { kind: "set", name, value };
}

export function tuplePattern(...items: (string | Pattern)[]): Pattern {
  return {
    kind: "tuple",
    items: items.map((item) => (typeof item === "string" ? { kind: "name", name: item } : item)),
  };
}

/** The names a pattern binds, left to right. */
export function patternNames(pattern: Pattern): readonly string[] {
  return pattern.kind === "name" ? [pattern.name] : pattern.items.flatMap(patternNames);
}

type ParameterOf = {
  readonly parameter: Pattern;
  readonly body: Expression;
  readonly declared?: { readonly domain: number } | undefined;
};

/**
 * The parameter's MTup equations, by the name each one splits: a tuple
 * parameter `(t1, t2)` matches as Essential Verse's MTup, so its core
 * pattern is a single name u and the body starts `u = (x1, x2)` (the
 * parser's parameterGroup). A split is a domain statement `u = (x1, …)` on
 * the parameter or one of its parts, whose items are distinct names the
 * spine declares and that no earlier statement mentions.
 */
function parameterSplits(lambda: ParameterOf): ReadonlyMap<string, readonly string[]> {
  // A function built by hand declares no domain: its whole spine is read.
  const { names, matches } = bodySpine(
    lambda.body,
    lambda.declared?.domain ?? Number.POSITIVE_INFINITY,
  );
  const declared = new Set(names);
  const parts = new Set(patternNames(lambda.parameter));
  const mentioned = new Set<string>();
  const splits = new Map<string, readonly string[]>();
  for (const match of matches) {
    if (match.kind === "equal" && match.left.kind === "variable" && match.right.kind === "tuple") {
      const name = match.left.name;
      const items = match.right.items.map((item) => (item.kind === "variable" ? item.name : null));
      const fresh = items.filter(
        (item): item is string => item !== null && declared.has(item) && !mentioned.has(item),
      );
      if (
        parts.has(name) &&
        !splits.has(name) &&
        fresh.length === items.length &&
        new Set(fresh).size === fresh.length &&
        !fresh.includes(name)
      ) {
        splits.set(name, fresh);
        for (const item of fresh) parts.add(item);
      }
    }
    for (const name of freeVariables(match)) mentioned.add(name);
  }
  return splits;
}

/**
 * The argument's structure as the parameter's MTup equations split it,
 * written as a pattern: `(x', y')` for `(x: int, y: int)`, whose core
 * pattern is a single name. For what reads the argument's shape (verify's
 * grid and path conditions) and for display; the machine runs the
 * equations themselves.
 */
export function parameterPattern(lambda: ParameterOf): Pattern {
  const splits = parameterSplits(lambda);
  const build = (pattern: Pattern): Pattern => {
    if (pattern.kind === "tuple") return { ...pattern, items: pattern.items.map(build) };
    const items = splits.get(pattern.name);
    if (items === undefined) return pattern;
    return { kind: "tuple", items: items.map((name) => build({ kind: "name", name })) };
  };
  return build(lambda.parameter);
}

/**
 * The parameter as a reader knows it: the pattern its MTup equations give,
 * each part by the source's name for it (`x` for the `x'` of `x: t` or
 * `x := e`), or by the parser's own (`'1` for `:int`).
 */
export function parameterSource(lambda: ParameterOf): string {
  const named = (pattern: Pattern): Pattern =>
    pattern.kind === "tuple"
      ? { ...pattern, items: pattern.items.map(named) }
      : {
          ...pattern,
          name: pattern.name.startsWith("'") ? pattern.name : pattern.name.replace(/'$/, ""),
        };
  return patternText(named(parameterPattern(lambda)));
}

/** `n`, `(lo, hi)`, `()`, or `(x,)` for a one-item tuple, as written in source. */
export function patternText(pattern: Pattern): string {
  if (pattern.kind === "name") return pattern.name;
  const items = pattern.items.map(patternText);
  return `(${items.join(", ")}${items.length === 1 ? "," : ""})`;
}

export function exists(names: string | readonly string[], body: Expression): Expression {
  const bindings = typeof names === "string" ? [names] : names;
  return bindings.reduceRight<Expression>(
    (expression, name) => ({ kind: "exists", name, body: expression }),
    body,
  );
}

export function equal(left: Atom, right: Expression): Expression {
  return { kind: "equal", left, right };
}

export function sequence(first: Expression, ...rest: Expression[]): Expression {
  const expressions = [first, ...rest];
  return expressions.reduceRight((second, expression) => ({
    kind: "sequence",
    first: expression,
    second,
  }));
}

export function choice(left: Expression, right: Expression): Expression {
  return { kind: "choice", left, right };
}

export function letIn(name: string, value: Expression, body: Expression): Expression {
  return exists(name, sequence(equal(variable(name), value), body));
}

/**
 * The value matched against `x: t`, whose result is x. The quote keeps it
 * apart from every name the source can write.
 */
export function typedName(name: string): string {
  return `${name}'`;
}

/**
 * Essential Verse's `x := :t`, which `x: t` means: x is the result of
 * matching x' against `:t`, that is `x = t[x']`.
 */
export function typed(name: string, type: Atom): Expression {
  return equal(variable(name), typeCheck(type, variable(typedName(name))));
}

/** A type checking a value, `t[x]` from `x: t` or `:t`. */
export function typeCheck(type: Atom, argument: Atom): Expression {
  return { kind: "apply", callee: type, argument, typeCheck: true };
}

/**
 * Essential Verse's `e |><effect> t` in a function's range: see the
 * ascription expression. checked is `y := e; check<succeeds>{ t[y] }`,
 * whose check applies this same type atom.
 */
export function ascription(
  type: Atom,
  checked: Expression,
  effect: CheckEffect = "succeeds",
): Expression {
  return { kind: "ascription", type, effect, body: checked };
}

/** Essential Verse's assertion `value |><effect> type`: see the ofType expression. */
export function ofType(
  value: Atom,
  type: Atom,
  effect: CheckEffect = "succeeds",
  position: "range" | "domain" | "forget" = "range",
): Expression {
  return { kind: "ofType", value, type, effect, position };
}

/**
 * The surface `x: t; body`, as in Verse's `i:int; as[i]`: x' is a new unknown,
 * and x is t's result for it. For int, which returns its argument, x is x' at
 * once and the check waits until it has a value.
 */
export function declare(name: string, type: Atom, body: Expression): Expression {
  return exists([name, typedName(name)], sequence(typed(name, type), body));
}

export function arithmetic(operator: ArithmeticOperator, left: Atom, right: Atom): Expression {
  return { kind: "arithmetic", operator, left, right };
}

export function compare(operator: ComparisonOperator, left: Atom, right: Atom): Expression {
  return { kind: "compare", operator, left, right };
}

export function apply(callee: Atom, argument: Atom): Expression {
  return { kind: "apply", callee, argument };
}

/**
 * `check<fx>{body}`. An iterates check claims nothing about the count, so,
 * as the reference rewriter's `mkCheck Iterates blk = mkCrl blk`, it is the
 * body itself: no search, nothing collected. (A function's own verification
 * check is built apart, in `checkedBody`.)
 */
export function check(effect: CheckEffect, body: Expression): Expression {
  return effect === "iterates" ? body : { kind: "check", effect, body };
}

/** Verse's `f(x)`: `check<succeeds>{f[x]}`, a call that must give exactly one result. */
export function call(callee: Atom, argument: Atom): Expression {
  return check("succeeds", apply(callee, argument));
}

export function all(body: Expression): Expression {
  return { kind: "all", body };
}

export function one(body: Expression): Expression {
  return { kind: "one", body };
}

export function conditional(
  condition: Expression,
  thenBody: Expression,
  elseBody: Expression,
): Expression {
  return { kind: "if", condition, thenBody, elseBody };
}

export function forEach(condition: Expression, body: Expression): Expression {
  return { kind: "for", condition, body };
}

export const fail: Expression = { kind: "fail" };

/**
 * Split a condition into the variables it declares and the checks that remain.
 * As in VC's `if (∃x. e1) then e2 else e3`, declarations scope over the then
 * body, so `if (y := 1 | 2; y > 1) then { y } else { 0 }` returns 2. We accept
 * declarations anywhere along the condition's top-level sequence, not only at
 * its start; a name used before its declaration or declared twice is rejected,
 * since hoisting it would change what that earlier use refers to. The parser
 * never produces either: it places each exists before a name's first use.
 */
export function splitCondition(condition: Expression): {
  readonly names: readonly string[];
  readonly checks: Expression;
} {
  const names: string[] = [];
  const earlier: Expression[] = [];
  function strip(expression: Expression): Expression {
    if (expression.kind === "exists") {
      const name = expression.name;
      if (names.includes(name) || earlier.some((part) => freeVariables(part).has(name))) {
        throw new Error(`Condition variable ${name} must be declared once, before it is used.`);
      }
      names.push(name);
      return strip(expression.body);
    }
    if (expression.kind === "sequence") {
      earlier.push(expression.first);
      return { ...expression, second: strip(expression.second) };
    }
    return expression;
  }
  const checks = strip(condition);
  return { names, checks };
}

export function unreachable(value: never): never {
  throw new Error(`Unexpected variant: ${String(value)}`);
}

/**
 * Whether the program's text, function bodies included, mentions a reference
 * at all: a var, a set, a read of a var, or the built-in alloc, read or
 * write. Without one no reference can exist, so nothing needs the heap's
 * order (the machine's purity gate: see stepBranch).
 */
export function mentionsReferences(expression: Expression): boolean {
  const visit = mentionsReferences;
  switch (expression.kind) {
    case "var":
    case "set":
    case "current":
      return true;
    case "builtin":
      return isEffectName(expression.name);
    case "integer":
    case "char":
    case "variable":
    case "fail":
      return false;
    case "tuple":
      return expression.items.some(visit);
    case "lambda":
      return (
        visit(expression.body) || (expression.range !== undefined && visit(expression.range.check))
      );
    case "exists":
    case "one":
    case "all":
    case "check":
      return visit(expression.body);
    case "if":
      return (
        visit(expression.condition) || visit(expression.thenBody) || visit(expression.elseBody)
      );
    case "for":
      return (
        visit(expression.condition) ||
        visit(expression.body) ||
        (expression.input !== undefined && visit(expression.input.argument))
      );
    case "equal":
      return visit(expression.left) || visit(expression.right);
    case "sequence":
      return visit(expression.first) || visit(expression.second);
    case "choice":
      return visit(expression.left) || visit(expression.right);
    case "arithmetic":
    case "compare":
      return visit(expression.left) || visit(expression.right);
    case "apply":
      return visit(expression.callee) || visit(expression.argument);
    case "ofType":
      return visit(expression.value) || visit(expression.type);
    case "ascription":
      return visit(expression.type) || visit(expression.body);
    default:
      return unreachable(expression);
  }
}

/** Names needed from an enclosing environment, including closure captures. */
export function freeVariables(expression: Expression): ReadonlySet<string> {
  const names = new Set<string>();
  visitFreeVariables(expression, (node) => names.add(node.name));
  return names;
}

/** Each use of a name that no enclosing binder binds, in source order, with its node. */
export function visitFreeVariables(
  expression: Expression,
  found: (node: { readonly name: string; readonly source?: SourceRange }) => void,
): void {
  function visit(node: Expression, bound: ReadonlySet<string>): void {
    switch (node.kind) {
      case "integer":
      case "char":
      case "builtin":
      case "fail":
        return;
      case "variable":
      case "current":
        if (!bound.has(node.name)) found(node);
        return;
      case "var":
        visit(node.value, bound);
        visit(node.body, new Set([...bound, node.name]));
        return;
      case "set":
        if (!bound.has(node.name)) found(node);
        visit(node.value, bound);
        return;
      case "tuple":
        for (const item of node.items) visit(item, bound);
        return;
      case "lambda":
        visit(node.body, new Set([...bound, ...patternNames(node.parameter)]));
        return;
      case "exists":
        visit(node.body, new Set([...bound, node.name]));
        return;
      case "all":
      case "one":
      case "check":
        visit(node.body, bound);
        return;
      case "if": {
        const { names: declared, checks } = splitCondition(node.condition);
        const inCondition = new Set([...bound, ...declared]);
        visit(checks, inCondition);
        visit(node.thenBody, inCondition);
        visit(node.elseBody, bound);
        return;
      }
      case "for": {
        const { names: declared, checks } = splitCondition(node.condition);
        const inCondition = new Set([...bound, ...declared]);
        visit(checks, inCondition);
        // A round's item is bound in its body; the argument is outside the for.
        const inBody =
          node.input === undefined ? inCondition : new Set([...inCondition, node.input.item]);
        visit(node.body, inBody);
        if (node.input !== undefined) visit(node.input.argument, bound);
        return;
      }
      case "sequence":
        visit(node.first, bound);
        visit(node.second, bound);
        return;
      case "equal":
      case "choice":
      case "arithmetic":
      case "compare":
        visit(node.left, bound);
        visit(node.right, bound);
        return;
      case "apply":
        visit(node.callee, bound);
        visit(node.argument, bound);
        return;
      case "ofType":
        visit(node.value, bound);
        visit(node.type, bound);
        return;
      case "ascription":
        visit(node.type, bound);
        visit(node.body, bound);
        return;
      default:
        return unreachable(node);
    }
  }
  visit(expression, new Set());
}

/**
 * Reject unbound names before execution, including inside uncalled functions,
 * at the name's range. A bare name in a parameter (an occurrence) that is
 * unbound was likely meant to be bound, so the message says how.
 */
export function validateScope(expression: Expression): void {
  visitFreeVariables(expression, (node) => {
    const range = node.source ?? null;
    const { name } = node;
    if ("occurrence" in node && node.occurrence === true) {
      throw new ScopeError(
        `${name} is not in scope. A name in a parameter is an occurrence; to bind it, write ${name}: any (or ${name}: int, …).`,
        range,
      );
    }
    throw new ScopeError(`Unbound variable: ${name}`, range);
  });
}

/** The expressions directly inside one, a function's body included. */
export function subexpressions(node: Expression): readonly Expression[] {
  switch (node.kind) {
    case "integer":
    case "char":
    case "variable":
    case "builtin":
    case "current":
    case "fail":
      return [];
    case "tuple":
      return node.items;
    case "lambda":
    case "exists":
    case "all":
    case "one":
    case "check":
      return [node.body];
    case "var":
      return [node.value, node.body];
    case "set":
      return [node.value];
    case "equal":
    case "choice":
    case "arithmetic":
    case "compare":
      return [node.left, node.right];
    case "sequence":
      return [node.first, node.second];
    case "if":
      return [node.condition, node.thenBody, node.elseBody];
    case "for":
      return node.input === undefined
        ? [node.condition, node.body]
        : [node.condition, node.body, node.input.argument];
    case "apply":
      return [node.callee, node.argument];
    case "ofType":
      return [node.value, node.type];
    case "ascription":
      // The type is the atom the body's check applies: a part of the body.
      return [node.body];
    default:
      return unreachable(node);
  }
}
