import { countFindingText, effectsText, freeVariables, heapEffects, unreachable } from "./ast.ts";
import type {
  Atom,
  BuiltinName,
  CheckEffect,
  DeclaredEffect,
  Effects,
  Expression,
  HeapEffect,
  Pattern,
} from "./ast.ts";
import {
  anyShape,
  anyTupleShape,
  appendShape,
  arrayShape,
  externalShape,
  countText,
  either,
  functionShape,
  intShape,
  charShape,
  isEmpty,
  isExternal,
  join,
  many,
  maybe,
  meet,
  never,
  none,
  once,
  plus,
  power,
  referenceShape,
  shapeKey,
  shapeWithFunctions,
  times,
  tupleItems,
  tupleShape,
  unknownFunction,
  within,
} from "./shape.ts";
import type { Callee, Closure, Count, Shape } from "./shape.ts";
import {
  ask,
  assume,
  comparisons,
  constant as constantNumber,
  forget,
  join as joinFacts,
  MAX_VARIABLES,
  negate,
  noFacts,
  valueOf,
  variable as numberVariable,
  variables,
} from "./solver.ts";
import type { Comparison, Facts, Term as Number_ } from "./solver.ts";

/**
 * Inference shown, not enforced: for each core node, the shape of its values
 * and how many results it can give. Nothing here changes a run.
 *
 * The analysis is an abstract run of the core in evaluation order. Values are
 * terms: cells (logic variables), tuples of terms, and values known only by
 * their shape. Equations unify terms as the machine does, binding a free cell,
 * linking two cells, and giving no result for a cell bound to a term that
 * contains it (the machine holds that equation for good), so identity survives
 * through tuples, parameters, indexing and results. A value known only by its
 * shape is opaque when it may hide unknowns (a reference's content, a join of
 * paths, an unknown call's result): binding a free cell to it leaves the cell
 * unsure, bound on some runs and free on others, and the binding only decides.
 * A choice runs both alternatives on copies of the cells and joins them. A
 * call to a known function analyzes its body again with that call's argument,
 * and a recursive call iterates to a fixpoint from "no result yet".
 *
 * References are abstract locations, one per allocation site, whose content
 * is the join of every value written there anywhere in the program. That is
 * flow-insensitive, so it holds whatever order ordered choice, all, for or
 * recursion give the writes; the whole analysis repeats until the contents
 * stop growing.
 *
 * Each path also carries facts about its integers (docs/verify.md, "The analysis"): a ground
 * value has a number, a constant or a symbol plus an offset, and a comparison
 * or equation on numbered values asks the facts whether it holds, fails or
 * may do either, and adds itself to them on success. Facts travel with the
 * cells of a path, so a branch copies them and a join keeps what both sides
 * know. They do not cross calls: a body starts with none, and its caller's
 * stand after it, since they are about values that cannot change.
 *
 * It follows evaluation order, not suspension: a use of a variable before the
 * equation that binds it sees what is known at that point. Divergence, stuck
 * work and step limits are not counts; a count says how many results a
 * finished run can have.
 */
export interface Inference {
  info(node: Expression): NodeInfo | undefined;
  /** What calls to a lambda take, give and how many results, over the calls analyzed. */
  signature(lambda: Expression): Signature | undefined;
  /** A shape as text, with each known function as its signature: `(int)<decides> => int`. */
  shapeText(shape: Shape): string;
  /**
   * What verify found of a function with declared effects on an unknown
   * ground argument: see Summary. Undefined for a function no run makes
   * outside a verify, one that declares nothing, or one whose verify
   * stopped on its budget.
   */
  summary(lambda: Expression): Summary | undefined;
  /**
   * What verify finds: each function whose body may break its declared
   * effect, and each check whose body may give the wrong count. Diagnostics
   * only; the program runs as before.
   */
  readonly diagnostics: readonly Diagnostic[];
  /** False when the analysis stopped early on its budget; unanalyzed calls are unknown. */
  readonly complete: boolean;
}

/**
 * A function, or a check such as `f(x)`, whose count may break its effect.
 * culprits are the nodes of its body, outside failure contexts (if and for
 * conditions, one, all, check and nested functions), that may fail or give
 * several results.
 */
export interface Diagnostic {
  readonly node: Expression;
  readonly message: string;
  readonly culprits: readonly Expression[];
  /**
   * For a diagnostic on a function term about an effect it declares: which
   * one, its count effect (`<succeeds>`) or a heap effect (`<writes>`).
   */
  readonly effect?: "count" | "heap";
}

export interface NodeInfo {
  readonly shape: Shape;
  /** Null when no run reaches a result, as a call that only recurses. */
  readonly count: Count | null;
  /** The name an exists or var binds, with the shape it ends with (a var's content). */
  readonly binder: { readonly name: string; readonly shape: Shape } | null;
  /** Problems it may have, such as a check whose count can be wrong. */
  readonly notes: readonly string[];
  /** Facts known about named integers once it succeeds, as `x > 5`. */
  readonly facts: readonly string[];
}

/**
 * A function's inferred signature, joined over the calls the analysis
 * followed: the shapes of their arguments and results, and their count,
 * which is the function's effect.
 */
export interface Signature {
  readonly domain: Shape;
  readonly range: Shape;
  readonly count: Count | null;
}

/**
 * A function's results on any ground argument its parameter accepts, with
 * the captures it has where the program makes it: the join over its
 * verifies, each of which analyzes the body on an unknown argument from
 * outside. Unlike a signature it does not depend on the calls the program
 * happens to make, so it holds at a call the analysis never saw. Verify
 * does not use it (docs/verify.md, "The analysis").
 */
export interface Summary {
  readonly range: Shape;
  /** Null when no run gets through the body. */
  readonly count: Count | null;
}

export function infer(program: Expression): Inference {
  const analysis = new Analysis();
  analysis.run(program);
  const signature = (lambda: Expression) => analysis.signatures.get(lambda);
  return {
    info: (node) => analysis.records.get(node),
    signature,
    shapeText: (shape) => shapeText(shape, signature),
    summary: (lambda) => analysis.summary(lambda),
    diagnostics: analysis.diagnostics(),
    complete: analysis.complete,
  };
}

/** Functions are shown as signatures this deep in a shape, then as `function`. */
const SIGNATURE_DEPTH = 2;
/** At most this many signatures are written out in one shape, so shared ones stay compact. */
const SIGNATURE_BUDGET = 12;
/** Shape text longer than this is cut short. */
const SHAPE_TEXT_LENGTH = 400;

/**
 * The values a checking built-in holds of. A string is a tuple of characters
 * of any length, `()` included.
 */
function builtinTypeShape(name: "int" | "char" | "string" | "tuple" | "type"): Shape {
  switch (name) {
    case "int":
      return intShape;
    case "char":
      return charShape;
    case "string":
      return arrayShape(charShape);
    case "tuple":
      return arrayShape(anyShape);
    case "type":
      return unknownFunction;
  }
}

/** Built-in functions as signatures, so that the function int never reads as an integer. */
const builtinSignatures: Readonly<Record<BuiltinName, string>> = {
  int: "(any)<decides> => int",
  char: "(any)<decides> => char",
  string: "(any)<decides> => []char",
  tuple: "(any)<decides> => []any",
  any: "(any)<succeeds> => any",
  type: "(any)<decides> => function",
  alloc: "(any)<succeeds> => ref",
  read: "(ref)<succeeds> => any",
  write: "(ref, any)<succeeds> => ()",
  ord: "(char)<succeeds> => int",
};

interface SignatureContext {
  readonly signature: (lambda: Expression) => Signature | undefined;
  /** Signatures still to write out; past it, functions are `function`. */
  budget: number;
  /** Lambdas being written out, so a function in its own signature is `function`. */
  readonly expanding: Set<Expression>;
}

function shapeText(shape: Shape, signature: (lambda: Expression) => Signature | undefined): string {
  const text = signatureText(
    shape,
    { signature, budget: SIGNATURE_BUDGET, expanding: new Set() },
    0,
  );
  return text.length > SHAPE_TEXT_LENGTH ? `${text.slice(0, SHAPE_TEXT_LENGTH)}…` : text;
}

/**
 * A shape with each function written as its signature, the effect after the
 * parameters as Verse writes it: `(int)<decides> => int`. A shape that is only
 * one function reads as it is at the top or as a whole parameter list (bare);
 * anywhere else, as inside a tuple or next to other values, each signature is
 * parenthesized.
 */
function signatureText(
  shape: Shape,
  context: SignatureContext,
  depth: number,
  bare = depth === 0,
): string {
  const alone =
    bare && shape.kind === "union" && shape.functions !== null && countParts(shape) === 1;
  return shapeWithFunctions(shape, (callees) => {
    if (callees === "unknown" || depth >= SIGNATURE_DEPTH) return "function";
    const shown = callees.map((callee) => calleeText(callee, context, depth));
    if (alone && shown.length === 1) return shown.join("");
    return shown.map((text) => (text.includes(" ") ? `(${text})` : text)).join(" | ");
  });
}

function calleeText(callee: Callee, context: SignatureContext, depth: number): string {
  if (callee.kind === "builtin") return builtinSignatures[callee.name];
  const lambda = callee.closure.lambda;
  const known = context.signature(lambda);
  if (known === undefined || context.expanding.has(lambda) || context.budget <= 0) {
    return "function";
  }
  context.budget--;
  context.expanding.add(lambda);
  const effect = known.count === null ? "no result" : countText(known.count);
  const domain = parameters(known.domain, context, depth + 1);
  const range = signatureText(known.range, context, depth + 1);
  context.expanding.delete(lambda);
  return `(${domain})<${effect}> => ${range}`;
}

/** A domain that is only a tuple is a parameter list: `(f, int)`, not `((f, int))`. */
function parameters(domain: Shape, context: SignatureContext, depth: number): string {
  const [items] = domain.kind === "union" ? domain.tuples : [];
  if (
    domain.kind === "union" &&
    countParts(domain) === 1 &&
    items !== undefined &&
    items.length !== 1
  ) {
    return items.map((item) => signatureText(item, context, depth)).join(", ");
  }
  return signatureText(domain, context, depth, true);
}

/** How many kinds of value a union holds, to know whether a function stands alone. */
function countParts(shape: Extract<Shape, { kind: "union" }>): number {
  return (
    (shape.int ? 1 : 0) +
    (shape.char ? 1 : 0) +
    shape.tuples.length +
    (shape.array === null ? 0 : 1) +
    (shape.functions === null ? 0 : 1) +
    (shape.reference === null ? 0 : 1)
  );
}

/**
 * An abstract value: a cell, a tuple of terms, or a value known only by its
 * shape, which is opaque when it may be or contain an unbound unknown.
 */
type Term =
  | { readonly kind: "cell"; readonly id: number }
  | { readonly kind: "tuple"; readonly items: readonly Term[] }
  | {
      readonly kind: "value";
      readonly shape: Shape;
      readonly opaque: boolean;
      /**
       * Which value it is, for facts: a constant, or a symbol plus an offset.
       * Two terms with the same number are the same value.
       */
      readonly number?: Number_;
      /**
       * The call analysis the number belongs to. A body's analysis stands for
       * every argument with the same call key, so inside it a value from
       * outside has no number: not even a constant may specialize it.
       */
      readonly frame?: number;
      /**
       * Which character it is, for a character literal, and the call
       * analysis it was written in: as for numbers, a literal from another
       * frame does not specialize this one.
       */
      readonly literal?: { readonly char: string; readonly frame: number };
    };

/**
 * A logic variable. A free cell is unbound, with the shape its waiting type
 * checks allow; a bound cell holds a term, or only a shape after a join
 * (opaque when that may hide unknowns); an unsure cell is bound on some runs
 * and free on others. Linking two cells makes one stand for the other, as
 * unifying two unknowns does.
 */
interface Cell {
  readonly binding: "free" | "bound" | "unsure";
  /** The search level that owns it: a nested search cannot bind its outer cells. */
  readonly level: number;
  readonly link: number | null;
  readonly shape: Shape;
  readonly term: Term | null;
  readonly opaque: boolean;
  /**
   * Whether work waiting on unknowns will check the cell's value later, as a
   * suspended sum's result is: binding it then only decides.
   */
  readonly pending: boolean;
  /** The value known only by its shape an unsure cell was bound to, as a read's. */
  readonly opaqueValue?: Term;
}

/**
 * The cells of one path, and the facts known there about its integers. A
 * branch copies both and a join joins both, so a fact never reaches a path
 * where it was not established.
 */
class Store extends Map<number, Cell> {
  facts: Facts = noFacts;
}

function copyStore(store: Store, facts: Facts = store.facts): Store {
  const next = new Store(store);
  next.facts = facts;
  return next;
}
type Environment = ReadonlyMap<string, number>;

interface Result {
  readonly term: Term;
  readonly count: Count | null;
  /**
   * Certainly fails, as fail or an equation that cannot hold: nothing after
   * it runs. No result from stuck work is not this, since the machine goes on
   * past a suspended statement.
   */
  readonly failed?: true;
  readonly binder?: { readonly name: string; readonly shape: Shape };
  readonly notes?: readonly string[];
}

/**
 * A heap operation a verify's hypothetical call performs. Whether it touches
 * state outside the call is decided when the verify ends, once it is known
 * which locations allocated in the call may stand for older ones or escape.
 * store is the path's store where it ran, to follow the cells of its value.
 */
type Operation =
  | {
      readonly kind: "read" | "write";
      readonly node: Expression;
      /** The locations it may touch; "unknown" for any. */
      readonly locations: readonly number[] | "unknown";
      /** What was read or written. */
      readonly value: Term;
      readonly store: Store;
    }
  | {
      readonly kind: "allocate";
      readonly node: Expression;
      readonly location: number;
      /** The initial value, the first thing the call puts there. */
      readonly value: Term;
      readonly store: Store;
    }
  | {
      /** A call to a function the analysis cannot follow, with the heap effects it may have. */
      readonly kind: "call";
      readonly node: Expression | null;
      readonly effects: readonly HeapEffect[];
      readonly argument: Term;
      readonly store: Store;
    };

interface Approximation {
  readonly shape: Shape;
  readonly opaque: boolean;
  readonly count: Count | null;
}

/** A record or signature replaced while a call is analyzed, with what it was before. */
type Entry =
  | { readonly kind: "node"; readonly node: Expression; readonly previous: NodeInfo | undefined }
  | {
      readonly kind: "signature";
      readonly lambda: Expression;
      readonly previous: Signature | undefined;
    }
  | {
      readonly kind: "verification";
      readonly key: string;
      readonly previous: Verification | undefined;
    }
  | { readonly kind: "deferred"; readonly length: number }
  | { readonly kind: "settled"; readonly item: Deferred }
  | { readonly kind: "cache"; readonly key: string };

/** A closure to verify once the definitions around it have bound what it captures. */
interface Deferred {
  readonly closure: Closure;
  readonly declared: DeclaredEffect;
  /** The store it was made in, for one whose unknowns no exists in view declares. */
  readonly store: Store;
  /** The captured cells still unknown when it was made: it is verified when their exists ends. */
  readonly waits: ReadonlySet<number>;
}

/**
 * A node whose count is wanted (verify's range, or a declared function's
 * range at a call), and how deep inside it the analysis is: a recursive call
 * analyzes it again inside, and only the outermost analysis counts.
 */
interface Target {
  readonly node: Expression;
  depth: number;
  count: Count | null | undefined;
}

/** A call being analyzed: its approximation so far, and whether recursion used it. */
interface ActiveCall {
  result: Approximation | null;
  recursed: boolean;
}

/** A reference location's content: every value written there, and whether one may hide unknowns. */
interface Content {
  readonly shape: Shape;
  readonly opaque: boolean;
}

/** Each analyzed node costs one step; past the budget, calls are left unknown. */
const STEP_BUDGET = 100_000;
/** Expressions analyzed inside one another, across calls, nest at most this deep. */
const ANALYSIS_DEPTH = 600;
/** Copying a store costs a step per this many cells. */
const STORE_COST = 16;
/** Nested calls deeper than this are left unknown, so host recursion stays bounded. */
const CALL_DEPTH = 40;
/** Fixpoint rounds before a recursive call's count is widened, and before it gives up. */
const WIDEN_AFTER = 3;
const ROUND_LIMIT = 8;
/** Whole-program rounds while reference contents grow. */
const HEAP_ROUNDS = 8;
/**
 * Walks through terms stop this deep: a term can share its parts, as the
 * argument of `f(x) := f[(x, x)]` does, so its tree grows exponentially.
 * Past the limit a term counts as any shape that may hide unknowns.
 */
const TERM_DEPTH = 6;
/** And they visit at most this many parts, since a wide shared term grows even within the depth. */
const WALK_PARTS = 2_000;

/** A walk's remaining budget of parts, shared by all its branches. */
interface Walk {
  left: number;
}

function newWalk(): Walk {
  return { left: WALK_PARTS };
}
/** At most this many verifications per round; past it the inference is partial. */
const VERIFY_LIMIT = 200;
/** Each verification has a step budget of its own, so the main pass never starves it. */
const VERIFY_STEPS = 20_000;
/**
 * All verifications together take at most this many steps over the whole
 * analysis, as the main pass's steps are counted over all its rounds.
 */
const VERIFY_BUDGET = 3 * STEP_BUDGET;

/** An all or for with an exact count up to this gives a fixed-length tuple shape. */
const EXACT_TUPLE = 8;

/** A value known by its shape that hides no unknown, as an integer or a computed sum. */
function known(shape: Shape): Term {
  return { kind: "value", shape, opaque: false };
}

/** A value known only by its shape, which may be or contain an unbound unknown. */
function opaque(shape: Shape): Term {
  return { kind: "value", shape, opaque: true };
}

const unit: Term = { kind: "tuple", items: [] };
const unknown: Result = { term: opaque(anyShape), count: many };

class Analysis {
  records = new Map<Expression, NodeInfo>();
  complete = true;
  private store: Store = new Store();
  /** Inside a verify, the heap operations of its hypothetical call; null outside. */
  private operations: Operation[] | null = null;
  /** Closures whose verify is running: a call to one there assumes its effect, by induction. */
  private proving = new Set<string>();
  /** Symbols handed out to numbered values; never reused. */
  private numbers = 0;
  /** The call analysis numbers belong to now, and the last one handed out. */
  private frame = 0;
  private frames = 0;
  private level = 0;
  private cells = 0;
  /**
   * How many times a check has narrowed a pending cell to fewer values than
   * its shape holds. That check waits for the work that gives the cell its
   * value, so it may fail after an enclosing check<succeeds> has returned:
   * then the failure is the enclosing search's, not the check's stuck end.
   */
  private pendingNarrowings = 0;
  /**
   * Cells of exists that nothing has read yet. Such a cell occurs in no
   * term, so an equation that is its first use cannot fail the occurs check:
   * MDef's `x = (u ⇝ t)` binds a new x surely, and MTup's `u = (x1, x2)`
   * fails only by u's shape. Forgetting a cell here only loses precision.
   */
  private unmentioned = new Set<number>();
  /**
   * Parameter cells, and the parts MTup's `u = (x1, x2)` split them into.
   * Matching one against new unknowns is the tuple pattern it stands for.
   */
  private parameterParts = new Set<number>();
  private steps = 0;
  private nesting = 0;
  private closures: Closure[] = [];
  /** Lambdas some call has analyzed, so the pass over unused ones skips them. */
  private called = new Set<Expression>();
  /** Set while analyzing a function no call reaches: its writes never happen. */
  private speculative = false;
  /**
   * Set during verify, which analyzes a function's body for an unknown
   * argument. A contract's call to an unknown function then assumes the
   * effect the function term declares.
   */
  private verifying = false;
  /** Nodes whose count is wanted, innermost last. */
  private targets: Target[] = [];
  /**
   * Each verification, by the closure's key and the state of what it
   * captured, so a closure made again in the same state is verified once.
   * Journaled like records, since a fixpoint round may be undone.
   */
  private verifications = new Map<string, Verification>();
  private verifies = 0;
  /** Checks that may get stuck and calls that may break an effect, in the calls followed. */
  private checkNotes = new Map<Expression, Set<string>>();
  /** The call verify last assumed, whose range match is assumed with it. */
  private assumedAt: Expression | null = null;
  /** The store each closure was first made in, for the pass over uncalled ones. */
  private madeIn = new Map<string, Store>();
  /**
   * Every write verify's hypothetical calls make, which any verify may see:
   * a function verified here may run after another's call wrote there.
   */
  private verifyHeap = new Map<number, Content>();
  private verifyHeapGrew = false;
  /** Steps all verifications took so far. */
  private verifySteps = 0;
  /** Bumped whenever a heap's content grows, so a cached call never reads a stale heap. */
  private heapVersion = 0;
  /**
   * Ground calls already analyzed, by call key: one per round, and one per
   * verify. Calling again with the same key gives the same result, since
   * nothing the call reaches can be bound and its writes are in the heap.
   */
  private callCache = new Map<string, Result>();
  /** Deferred closures verified in this round, before the end of the pass. */
  private settled = new Set<Deferred>();
  /** Cells whose exists has ended: their blocks bound what they will. */
  private ended = new Set<number>();
  /** Uses of a recursive approximation, so a call that used one is not cached. */
  private approximations = 0;
  /** Set when the main pass made a call it could not follow, which may call any function. */
  private lost = false;
  /** Closures made while something they capture was still unknown, verified after the pass. */
  private deferred: Deferred[] = [];
  /** Keys of the closures made, for finding one at once. */
  private closureKeys = new Set<string>();
  private readonly active = new Map<string, ActiveCall>();
  /** Records replaced while a call is analyzed, so a fixpoint round can be undone. */
  private journal: Entry[] = [];
  /** Each lambda's signature, joined over the calls analyzed. */
  signatures = new Map<Expression, Signature>();
  private readonly lambdaKeys = new Map<Expression, number>();
  private readonly captures = new Map<Expression, readonly string[]>();
  /** Each allocation site's location, and what any write has put there. */
  private readonly locations = new Map<Expression, number>();
  private heap = new Map<number, Content>();
  private heapGrew = false;
  private heapWidened = false;

  run(program: Expression): void {
    this.verifyHeap = new Map();
    for (let round = 0; ; round++) {
      this.records = new Map();
      this.signatures = new Map();
      this.store = new Store();
      this.level = 0;
      this.closures = [];
      this.closureKeys = new Set();
      this.madeIn = new Map();
      this.called = new Set();
      this.journal = [];
      this.verifications = new Map();
      this.verifies = 0;
      this.lost = false;
      this.deferred = [];
      this.settled = new Set();
      this.ended = new Set();
      this.callCache = new Map();
      this.heapGrew = false;
      this.verifyHeapGrew = false;
      this.analyze(program, new Map());
      this.verifyDeferred();
      this.checkNotes = new Map();
      this.collectChecks(this.records);
      // A function no call reaches is analyzed once with an unknown argument,
      // so its body still shows what it can.
      // Each lambda is analyzed once there, whatever closures of it exist.
      const after = this.store;
      this.speculative = true;
      for (let index = 0; index < this.closures.length; index++) {
        const closure = this.closures[index];
        if (closure === undefined || this.called.has(closure.lambda)) continue;
        this.store = this.copy(this.madeIn.get(closure.key) ?? after);
        this.level = 0;
        this.callClosure(closure, opaque(anyShape));
      }
      this.speculative = false;
      this.verifyDeferred();
      // A call the main pass could not follow may call any function, so what
      // the pass over uncalled ones finds counts too.
      if (this.lost) this.collectChecks(this.records);
      // Growing contents, real or hypothetical, mean another round.
      if (!(this.heapGrew || this.verifyHeapGrew) || this.heapWidened) return;
      if (round >= HEAP_ROUNDS) {
        // Contents still growing are widened to any value, and one last round
        // runs with them, so what it shows holds for any order of writes.
        this.complete = false;
        this.heapWidened = true;
        for (const location of this.heap.keys()) {
          this.heap.set(location, { shape: anyShape, opaque: true });
        }
        for (const location of this.locations.values()) {
          this.verifyHeap.set(location, { shape: anyShape, opaque: true });
        }
      }
    }
  }

  /** Remember the checks that may get stuck, and the calls that may break an effect, in records. */
  private collectChecks(records: ReadonlyMap<Expression, NodeInfo>): void {
    for (const [node, notes] of reported(records)) {
      const kept = this.checkNotes.get(node) ?? new Set();
      for (const note of notes) kept.add(note);
      this.checkNotes.set(node, kept);
    }
  }

  /** A copy of a store for one path; copying costs steps in proportion to its cells. */
  private copy(store: Store): Store {
    this.steps += 1 + Math.floor(store.size / STORE_COST);
    return copyStore(store);
  }

  private analyze(expression: Expression, environment: Environment): Result {
    this.steps++;
    // Nesting is bounded so the host stack is too; deeper work is a call it cannot follow.
    if (this.nesting >= ANALYSIS_DEPTH) {
      this.complete = false;
      const result = this.unknownCall();
      this.record(expression, result, environment);
      return result;
    }
    this.nesting++;
    const watched = this.targets.filter((target) => target.node === expression);
    for (const target of watched) target.depth++;
    try {
      const result = this.evaluate(expression, environment);
      this.record(expression, result, environment);
      // Only the outermost analysis of a watched node counts; a recursive
      // call analyzes it again inside.
      for (const target of watched) if (target.depth === 1) target.count = result.count;
      return result;
    } finally {
      this.nesting--;
      for (const target of watched) target.depth--;
    }
  }

  private record(expression: Expression, result: Result, environment?: Environment): void {
    const earlier = this.records.get(expression);
    if (this.active.size > 0) {
      this.journal.push({ kind: "node", node: expression, previous: earlier });
    }
    const shape = this.shapeOf(result.term);
    const binder = result.binder ?? null;
    const notes = result.notes ?? [];
    const facts = environment === undefined ? [] : this.factsText(environment);
    if (earlier === undefined) {
      this.records.set(expression, { shape, count: result.count, binder, notes, facts });
      return;
    }
    // A node analyzed in several calls shows what any of them can give.
    this.records.set(expression, {
      shape: join(earlier.shape, shape),
      count: joinCount(earlier.count, result.count),
      binder:
        earlier.binder === null || binder === null
          ? (earlier.binder ?? binder)
          : { name: binder.name, shape: join(earlier.binder.shape, binder.shape) },
      notes: [...new Set([...earlier.notes, ...notes])],
      // Only what every analysis of it knew.
      facts: earlier.facts.filter((fact) => facts.includes(fact)),
    });
  }

  /** The facts of this path about integers the environment names, as text. */
  private factsText(environment: Environment): string[] {
    const facts = this.store.facts;
    if (facts.bounds.size === 0 && facts.disequalities.length === 0) return [];
    // Names from the source first: a parameter's internal x' or a $1 the
    // desugaring made only stand in when nothing else names the value.
    const internal = (name: string): boolean => name.includes("$") || name.includes("'");
    const names = new Map<number, string>();
    for (const [name, id] of environment) {
      const number = this.numberOf({ kind: "cell", id }, false);
      if (number?.variable == null || number.offset !== 0n) continue;
      const held = names.get(number.variable);
      if (held === undefined || (internal(held) && !internal(name))) {
        names.set(number.variable, name);
      }
    }
    for (const [variable, name] of names) {
      // A parameter x' is the argument x is matched from: show it as x.
      if (name.includes("$")) names.delete(variable);
      else names.set(variable, name.replaceAll("'", ""));
    }
    if (names.size === 0) return [];
    return factTexts(comparisons(facts), names);
  }

  private evaluate(expression: Expression, environment: Environment): Result {
    switch (expression.kind) {
      case "integer":
      case "char":
      case "variable":
      case "current":
      case "tuple":
      case "lambda":
      case "builtin":
        return { term: this.atomTerm(expression, environment, true), count: once };
      case "exists": {
        const id = this.newCell("free", anyShape, null);
        this.unmentioned.add(id);
        const body = this.analyze(expression.body, new Map(environment).set(expression.name, id));
        // Its block has bound what it will: closures that waited on it are
        // verified now, in this store.
        this.settle(id);
        // A name its block never reached before certainly failing, as a
        // tuple parameter's x when the argument does not split, has no value.
        const binder =
          body.failed === true && this.unmentioned.has(id)
            ? undefined
            : { name: expression.name, shape: this.shapeOf({ kind: "cell", id }) };
        return {
          term: body.term,
          count: body.count,
          ...(binder === undefined ? {} : { binder }),
          ...failure(body),
        };
      }
      case "var": {
        const initial = this.analyze(expression.value, environment);
        // An initializer that fails or never returns allocates nothing, and
        // the body never runs.
        if (initial.failed === true) return { term: known(none), count: never, failed: true };
        if (initial.count === null) return { term: known(none), count: null };
        const location = this.location(expression);
        this.operations?.push({
          kind: "allocate",
          node: expression,
          location,
          value: initial.term,
          store: this.store,
        });
        this.write([location], initial.term);
        const id = this.newCell("bound", anyShape, known(referenceShape([location])));
        const body = this.analyze(expression.body, new Map(environment).set(expression.name, id));
        return {
          term: body.term,
          count: timesCount(initial.count, body.count),
          binder: { name: expression.name, shape: this.read(referenceShape([location])).shape },
          ...failure(body),
        };
      }
      case "set": {
        const written = this.analyze(expression.value, environment);
        const id = this.cellId(environment, expression.name);
        const reference = id === undefined ? anyShape : this.shapeOf({ kind: "cell", id });
        this.access("write", expression, reference, written.term);
        this.writeTo(reference, written.term);
        return { term: unit, count: written.count, ...failure(written) };
      }
      case "equal": {
        // Read before either side is analyzed, which mentions their cells.
        const fresh = this.firstUse(expression.left, environment, expression.right);
        const split = this.isSplit(expression.left, expression.right, environment);
        const right = this.analyze(expression.right, environment);
        const left = this.atomTerm(expression.left, environment, false);
        // A side with no values is stuck work's, not a value that mismatches.
        // Nor is one still to come, as a suspended sum's result.
        // A parameter's part against new unknowns, MTup's `u = (x1, x2)`,
        // is a tuple pattern, which fails by the argument's shape (see body).
        const valued = split
          ? !isEmpty(this.shapeOf(left))
          : !isEmpty(this.shapeOf(left)) &&
            !isEmpty(this.shapeOf(right.term)) &&
            !this.mayHoldUnknowns(left) &&
            !this.mayHoldUnknowns(right.term);
        const unified = this.unify(left, right.term);
        // A new unknown takes any value it does not occur in.
        const matched = fresh && unified.max > 0 ? once : unified;
        // On success the two sides are equal, so the left is within the right's shape.
        if (matched.max > 0) this.narrowTerm(left, this.shapeOf(right.term));
        this.settleBound();
        this.analyze(expression.left, environment);
        const notes =
          matched.max === 0 && reaches(right.count) ? ["fails: the two sides cannot be equal"] : [];
        // It certainly fails when every run of the right side gives a value
        // the left cannot equal.
        const failed =
          right.failed === true ||
          (valued && matched.max === 0 && right.count !== null && right.count.min > 0);
        return {
          term: matched.max === 0 ? known(none) : left,
          count: timesCount(right.count, matched),
          notes,
          ...(failed ? { failed: true as const } : {}),
        };
      }
      case "sequence": {
        this.assumedAt = null;
        const first = this.analyze(expression.first, environment);
        // Nothing runs after a statement that fails, or never returns.
        if (first.failed === true) return { term: known(none), count: never, failed: true };
        if (first.count === null) return { term: known(none), count: null };
        const call = expression.first.kind === "equal" ? expression.first.right : null;
        if (call !== null && this.assumedAt === call) {
          // A contract's range match after an assumed call is assumed too, as
          // the authors' verify assumes range assertions.
          const second = this.analyze(expression.second, environment);
          return { term: second.term, count: first.count };
        }
        const second = this.analyze(expression.second, environment);
        return {
          term: second.term,
          count: timesCount(first.count, second.count),
          ...failure(second),
        };
      }
      case "choice":
        return this.choice(expression.left, expression.right, environment);
      case "all": {
        // all keeps no bindings; its writes are in the heap, which every path shares.
        const body = this.nested(() => this.analyze(expression.body, environment), false);
        const shape = termShape(body.store, body.result.term);
        const hidden =
          termOpaque(body.store, body.result.term) || hasCells(body.store, body.result.term);
        const items = collected(shape, body.result.count);
        return { term: hidden ? opaque(items) : known(items), count: once };
      }
      case "one": {
        // one's winner keeps its bindings, and its cells become this branch's.
        const body = this.nested(() => this.analyze(expression.body, environment), true);
        return {
          term: body.result.term,
          count: atMostOne(body.result.count),
          ...failure(body.result),
        };
      }
      case "check":
        return this.check(expression.effect, expression.body, environment);
      case "if":
        return this.conditional(expression, environment);
      case "for":
        return this.loop(expression, environment);
      case "fail":
        return { term: known(none), count: never, failed: true };
      case "arithmetic":
      case "compare": {
        if (expression.kind === "arithmetic" && expression.operator === "+") {
          const appended = this.append(expression, environment);
          if (appended !== null) return appended;
        }
        const operands = [expression.left, expression.right].map((operand) =>
          this.atomTerm(operand, environment, false),
        );
        // An operand that may be something other than an integer is stuck then.
        // An unbound one of this search waits instead: narrowed to integers, it
        // is where a later binding to anything else fails.
        const integers = operands.every((term) => {
          const target = this.deref(term);
          return (
            (target.kind === "cell" && this.isFree(target.id)) ||
            within(this.shapeOf(term), intShape)
          );
        });
        const [left, right] = operands.map((term) => this.narrow(term, intShape));
        this.analyze(expression.left, environment);
        this.analyze(expression.right, environment);
        if (left === undefined || right === undefined || isEmpty(left) || isEmpty(right)) {
          return {
            term: known(none),
            count: never,
            notes: ["stuck: an operand is not an integer"],
          };
        }
        // Both wait for known integers; a comparison returns its left operand, or fails.
        // While an operand may be unknown the operation waits, and its result
        // is an unknown integer that the operation checks once it resumes.
        const waits = [expression.left, expression.right].some((operand) =>
          this.mayHoldUnknowns(this.atomTerm(operand, environment, false)),
        );
        if (waits) {
          const result = this.newCell("free", intShape, null, true);
          return {
            term: { kind: "cell", id: result },
            count: expression.kind === "arithmetic" && integers ? once : maybe,
          };
        }
        // Known integers: the facts may decide a comparison, and an
        // arithmetic result has a number when it is linear in its operands.
        const [first, second] = operands.map((term) => this.numberOf(term));
        if (expression.kind === "arithmetic") {
          const number =
            (first ?? null) !== null && (second ?? null) !== null
              ? arithmeticNumber(expression.operator, first ?? null, second ?? null)
              : null;
          return {
            term: this.numbered(
              number === null ? known(intShape) : valueWithNumber(intShape, number, this.frame),
            ),
            count: integers ? once : maybe,
          };
        }
        const [low, relation, high] = comparisonFact(
          expression.operator,
          first ?? null,
          second ?? null,
        );
        // A comparison succeeds only on integers, so its fact holds after it
        // even when an operand may be something else, which gets it stuck.
        const decided = this.decide(low, relation, high);
        if (decided?.max === 0) {
          return integers
            ? { term: known(none), count: never, failed: true }
            : { term: known(none), count: never };
        }
        // A comparison gives its left operand, which is an integer then.
        const [operand] = operands;
        return {
          term: operand === undefined ? known(intShape) : this.narrowTerm(operand, intShape),
          count: integers ? (decided ?? maybe) : maybe,
        };
      }
      case "apply": {
        const callee = this.analyze(expression.callee, environment);
        const argument = this.analyze(expression.argument, environment);
        return this.call(expression, callee.term, argument.term, expression.assumed);
      }
      case "ofType": {
        // Outside verify the assertion runs as the type check t[v].
        const type = this.analyze(expression.type, environment);
        const value = this.analyze(expression.value, environment);
        return this.call(expression, type.term, value.term);
      }
      case "ascription":
        // As a run does it: the value is computed and its type checked.
        return this.analyze(expression.body, environment);
      default:
        return unreachable(expression);
    }
  }

  /**
   * `a + b` where both operands may be tuples: as in the authors' rewriter,
   * + appends two tuples, adds two integers, and is stuck on one of each. It
   * waits only for the operands themselves, not for unknown items in them.
   * Null when an operand cannot be a tuple: then + is the integers' rule.
   */
  private append(
    expression: Extract<Expression, { readonly kind: "arithmetic" }>,
    environment: Environment,
  ): Result | null {
    const operands = [expression.left, expression.right].map((operand) =>
      this.atomTerm(operand, environment, false),
    );
    const sides = operands.map((term) => {
      const target = this.deref(term);
      const free = target.kind === "cell" && this.isFree(target.id);
      const shape = this.shapeOf(term);
      return {
        free,
        mayInt: free || !isEmpty(meet(shape, intShape)),
        mayTuple: free || !isEmpty(meet(shape, anyTupleShape)),
        tuple: !free && within(shape, anyTupleShape),
      };
    });
    if (!sides.every((side) => side.mayTuple)) return null;
    this.analyze(expression.left, environment);
    this.analyze(expression.right, environment);
    // Each operand must be what + accepts; two integers are allowed only
    // where both may be integers. The narrowing is per operand, so where
    // both are integers or tuples, an integer with a tuple stays possible.
    const integers = sides.every((side) => side.mayInt);
    const accepted = integers ? join(intShape, anyTupleShape) : anyTupleShape;
    const [left, right] = operands.map((term) => this.narrow(term, accepted));
    if (left === undefined || right === undefined) return { term: known(none), count: never };
    const shape = join(integers ? intShape : none, appendShape(left, right));
    if (isEmpty(shape)) {
      return {
        term: known(none),
        count: never,
        notes: ["stuck: + is given an integer and a tuple"],
      };
    }
    // It surely runs when both are tuples, or one is and the other is an
    // unknown it narrowed to tuples (a later integer for it fails here).
    const sure = sides.every((side) => side.tuple || side.free) && sides.some((side) => side.tuple);
    const count = sure ? once : maybe;
    const targets = operands.map((term) => this.deref(term));
    if (targets.some((target) => this.mayBeUnknown(target))) {
      const result = this.newCell("free", shape, null, true);
      return { term: { kind: "cell", id: result }, count };
    }
    const [first, second] = targets;
    if (first?.kind === "tuple" && second?.kind === "tuple") {
      return { term: { kind: "tuple", items: [...first.items, ...second.items] }, count };
    }
    const hidden = operands.some((term) => this.mayHoldUnknowns(term));
    return { term: hidden ? opaque(shape) : known(shape), count };
  }

  /** An atom's term; record says whether to record its parts as nodes. */
  private atomTerm(atom: Atom, environment: Environment, record: boolean): Term {
    switch (atom.kind) {
      case "integer":
        return valueWithNumber(intShape, constantNumber(atom.value), this.frame);
      case "char":
        return {
          kind: "value",
          shape: charShape,
          opaque: false,
          literal: { char: atom.value, frame: this.frame },
        };
      case "variable": {
        const id = this.cellId(environment, atom.name);
        return id === undefined ? opaque(anyShape) : { kind: "cell", id };
      }
      case "current": {
        const id = this.cellId(environment, atom.name);
        const reference = id === undefined ? anyShape : this.shapeOf({ kind: "cell", id });
        const value = this.readTerm(reference);
        this.access("read", atom, reference, value);
        return value;
      }
      case "tuple":
        return {
          kind: "tuple",
          items: atom.items.map((item) =>
            record ? this.analyze(item, environment).term : this.atomTerm(item, environment, false),
          ),
        };
      case "lambda":
        return known(functionShape(this.closure(atom, environment)));
      case "builtin":
        return known(functionShape({ kind: "builtin", name: atom.name }));
      default:
        return unreachable(atom);
    }
  }

  /**
   * Unify two terms, as the machine does, and say how surely it holds: a free
   * cell takes the other side (unless it occurs there), two tuples unify item
   * by item, and anything else must already be equal, which holds at best
   * maybe, and surely not when the shapes do not meet.
   */
  private unify(leftTerm: Term, rightTerm: Term, walk: Walk = newWalk(), depth = 0): Count {
    // Past the walk, the parts left may bind any free cell of this search.
    if (depth > TERM_DEPTH || --walk.left < 0) {
      this.releaseAll();
      return maybe;
    }
    const left = this.deref(leftTerm);
    const right = this.deref(rightTerm);
    if (left.kind === "cell" && right.kind === "cell" && left.id === right.id) return once;
    if (left.kind === "cell" && this.isFree(left.id)) return this.bindFree(left.id, right);
    if (right.kind === "cell" && this.isFree(right.id)) return this.bindFree(right.id, left);
    if (left.kind === "cell") return this.constrain(left.id, right, walk, depth);
    if (right.kind === "cell") return this.constrain(right.id, left, walk, depth);
    if (left.kind === "tuple" && right.kind === "tuple") {
      if (left.items.length !== right.items.length) return never;
      return left.items.reduce<Count>(
        (count, item, index) =>
          times(count, this.unify(item, right.items[index] ?? unit, walk, depth + 1)),
        once,
      );
    }
    if (left.kind === "tuple" && right.kind === "value") {
      return this.unifyTuple(left, right, walk, depth);
    }
    if (right.kind === "tuple" && left.kind === "value") {
      return this.unifyTuple(right, left, walk, depth);
    }
    if (left.kind === "value" && right.kind === "value") {
      if (isEmpty(meet(left.shape, right.shape))) return never;
      // Two character literals are equal exactly when they are the same
      // character (the rewriter's EqVal and EqValFail).
      const [leftChar, rightChar] = [this.charOf(left), this.charOf(right)];
      if (leftChar !== null && rightChar !== null) return leftChar === rightChar ? once : never;
      // On success the two are equal, whatever they are, so that is a fact
      // after it. Only integers are surely equal by it: two closures that
      // are the same value may still not unify.
      const decided = this.decide(this.numberOf(left), "=", this.numberOf(right)) ?? maybe;
      const integers = within(left.shape, intShape) && within(right.shape, intShape);
      return integers || decided.max === 0 ? decided : maybe;
    }
    return maybe;
  }

  /**
   * A comparison or equation between two numbered values, decided by the
   * facts: surely (once), never, or maybe. On success it holds, so it joins
   * the facts of the path that goes on. Null when a side has no number.
   */
  private decide(
    left: Number_ | null,
    relation: "<" | "<=" | "=",
    right: Number_ | null,
  ): Count | null {
    if (left === null || right === null) return null;
    const fact: Comparison = { left, relation, right };
    const answer = ask(this.store.facts, fact);
    if (answer === "false") return never;
    this.remember(this.store, fact);
    return answer === "true" ? once : maybe;
  }

  /**
   * Add a fact to a path's facts. When they are full, symbols no cell of the
   * path holds any more are forgotten first, then the oldest: forgetting is
   * exact on what remains, and knowing less is sound. An unsat fact is not
   * added (the caller has decided it cannot hold, or the path is dead).
   */
  private remember(store: Store, fact: Comparison): void {
    const own = new Set(
      [fact.left.variable, fact.right.variable].filter((v): v is number => v !== null),
    );
    let facts = store.facts;
    const known = variables(facts);
    const added = [...own].filter((v) => !known.has(v)).length;
    if (known.size + added > MAX_VARIABLES) {
      const live = liveSymbols(store);
      for (const symbol of known) {
        if (!live.has(symbol) && !own.has(symbol)) facts = forget(facts, symbol);
      }
      const oldest = [...variables(facts)].filter((v) => !own.has(v)).sort((a, b) => a - b);
      while (variables(facts).size + added > MAX_VARIABLES && oldest.length > 0) {
        const symbol = oldest.shift();
        if (symbol !== undefined) facts = forget(facts, symbol);
      }
    }
    const next = assume(facts, fact);
    if (next !== "unsat") store.facts = next;
  }

  /**
   * A term's number when it is a ground value: its constant if the facts fix
   * it. Without the facts' help, only the number it carries.
   */
  /** The character a term is known to be, in this call analysis; null when not known. */
  private charOf(term: Term): string | null {
    const target = this.deref(term);
    if (target.kind !== "value" || target.opaque || target.literal === undefined) return null;
    return target.literal.frame === this.frame ? target.literal.char : null;
  }

  private numberOf(term: Term, fold = true): Number_ | null {
    const target = this.deref(term);
    if (target.kind !== "value" || target.opaque || target.number === undefined) return null;
    if (target.frame !== this.frame) return null;
    const fixed = fold ? valueOf(this.store.facts, target.number) : null;
    return fixed === null ? target.number : constantNumber(fixed);
  }

  /**
   * A ground value without a number of this call's analysis gets a fresh
   * symbol, which stands for it from now on.
   */
  private numbered(term: Term): Term {
    if (term.kind !== "value" || term.opaque) return term;
    if (term.number !== undefined && term.frame === this.frame) return term;
    return { ...term, number: numberVariable(++this.numbers), frame: this.frame };
  }

  /** A tuple of terms against a value: item by item, if its shape has such tuples. */
  private unifyTuple(
    tuple: Extract<Term, { kind: "tuple" }>,
    other: Extract<Term, { kind: "value" }>,
    walk: Walk,
    depth: number,
  ): Count {
    const parts = tupleItems(other.shape, tuple.items.length);
    if (parts === null) return never;
    const count = tuple.items.reduce<Count>((total, item, index) => {
      const part = parts.items[index] ?? anyShape;
      const value = other.opaque ? opaque(part) : known(part);
      return times(total, this.unify(item, value, walk, depth + 1));
    }, once);
    return parts.sure && !other.opaque ? count : either(count, never);
  }

  /**
   * A free cell takes a term. Another cell is linked; a term that contains
   * the cell gives no result, as the machine holds that equation for good
   * (Essential Verse has no occurs check). A waiting type check on the cell is where
   * a binding may fail. A term that may hide unknowns (or this very cell)
   * leaves the cell unsure, and the binding only decides.
   */
  private bindFree(id: number, term: Term): Count {
    const cell = this.store.get(id);
    if (cell === undefined) return maybe;
    const shape = this.shapeOf(term);
    const allowed = meet(shape, cell.shape);
    const sure = within(shape, cell.shape);
    if (term.kind === "cell") {
      // A pending cell gets its value from waiting work, not from a binding
      // this search checks: narrowing it here only decides.
      const linked = this.store.get(term.id);
      const narrowsPending =
        (linked?.pending === true && !sure) || (cell.pending && !within(cell.shape, shape));
      this.store.set(id, { ...cell, link: term.id });
      this.narrowTerm(term, cell.shape);
      const target = this.store.get(term.id);
      // The cell it stands for now carries any check waiting on this one.
      if (target !== undefined && cell.pending)
        this.store.set(term.id, { ...target, pending: true });
      // Linking to a cell that may hold this one can fail the occurs check.
      if (target?.binding !== "free") return isEmpty(allowed) ? never : maybe;
      // Two unknowns that both stand for values to come may get different ones.
      if (narrowsPending) this.pendingNarrowings++;
      if ((cell.pending && target.pending) || narrowsPending) {
        return isEmpty(allowed) ? never : maybe;
      }
      // Linking two unknowns of this search never fails: their checks wait
      // for a value, and the binding that gives one is where a check can
      // fail. An outer search's unknown may get its value only after this
      // search ends, when the check it now carries decides there.
      // A value to come may also differ from the one the outer search gives.
      if (isEmpty(allowed)) return never;
      return this.isFree(term.id) || (sure && !cell.pending) ? once : maybe;
    }
    // A value for a cell that waiting work will check may fail that check.
    if (cell.pending) {
      this.store.set(id, { ...cell, pending: false });
      const count = this.bindFree(id, term);
      // Its parts are values to come as well, as `(a,) = f[0]` unpacks one.
      this.markPending(term, newWalk(), 0);
      return { min: 0, max: count.max };
    }
    if (this.occurs(id, term) === "yes") {
      return never;
    } else if ((term.kind === "value" && term.opaque) || this.occurs(id, term) === "unknown") {
      const value = term.kind === "value" && term.opaque ? { opaqueValue: term } : {};
      this.store.set(id, { ...cell, binding: "unsure", shape: allowed, ...value });
      if (isEmpty(allowed)) return never;
      // Only a tuple can fail the occurs check (x = x waits instead), so a
      // value with no tuple in its shape fails only by its shape.
      const flat = term.kind === "value" && term.shape.kind === "union" && !hasTuples(term.shape);
      return flat && sure ? once : maybe;
    } else {
      const bound = this.numbered(sure ? term : this.narrowTerm(term, cell.shape));
      this.store.set(id, { ...cell, binding: "bound", shape: anyShape, term: bound });
      if (this.hidesUnknowns(term)) return isEmpty(allowed) ? never : maybe;
    }
    if (isEmpty(allowed)) return never;
    return sure ? once : maybe;
  }

  /**
   * A cell this search cannot bind (outer, unsure, or bound to a shape) meets
   * a term: both narrow to what they share, and free cells in the term take
   * the corresponding values. It holds at best maybe.
   */
  private constrain(id: number, term: Term, walk: Walk = newWalk(), depth = 0): Count {
    const cell = this.store.get(id);
    if (cell === undefined) return maybe;
    const shape = meet(cell.shape, this.shapeOf(term));
    // A value it is bound to narrows too: on success it is within both.
    const bound =
      cell.term?.kind === "value"
        ? { ...cell.term, shape: meet(cell.term.shape, this.shapeOf(term)) }
        : cell.term;
    this.store.set(id, { ...cell, shape, term: bound });
    if (isEmpty(shape)) return never;
    const inner =
      term.kind === "cell"
        ? this.constrain(term.id, known(shape), walk, depth + 1)
        : this.unify(term, opaque(shape), walk, depth + 1);
    return { min: 0, max: inner.max };
  }

  /** Free cells in a term stand for values to come, which equations only decide. */
  private markPending(term: Term, walk: Walk, depth: number): void {
    if (depth > TERM_DEPTH || --walk.left < 0) {
      // Past the walk, any free cell of this search may be such a part.
      for (const [id, cell] of this.store) {
        if (cell.binding === "free" && cell.level === this.level) {
          this.store.set(id, { ...cell, pending: true });
        }
      }
      return;
    }
    const target = this.deref(term);
    if (target.kind === "tuple") {
      for (const item of target.items) this.markPending(item, walk, depth + 1);
    } else if (target.kind === "cell") {
      const cell = this.store.get(target.id);
      if (cell?.binding === "free") this.store.set(target.id, { ...cell, pending: true });
    }
  }

  /** Whether the cell occurs in the term; unknown past the depth limit. */
  private occurs(
    id: number,
    term: Term,
    walk: Walk = newWalk(),
    depth = 0,
  ): "yes" | "no" | "unknown" {
    if (depth > TERM_DEPTH || --walk.left < 0) return "unknown";
    const target = this.deref(term);
    if (target.kind === "cell") {
      if (target.id === id) return "yes";
      // A cell bound on some runs, or to a summary, may hold this one.
      return this.store.get(target.id)?.binding === "free" ? "no" : "unknown";
    }
    if (target.kind !== "tuple") return target.opaque ? "unknown" : "no";
    let answer: "yes" | "no" | "unknown" = "no";
    for (const item of target.items) {
      const found = this.occurs(id, item, walk, depth + 1);
      if (found === "yes") return "yes";
      if (found === "unknown") answer = "unknown";
    }
    return answer;
  }

  /**
   * Whether a term is ground: holding no unknown, even through a reference's
   * content or a function's captures. Verify proves effects for ground
   * arguments, as the authors' verify does for a skolem.
   */
  private isGround(term: Term): boolean {
    return !this.mayHoldUnknowns(term) && !reachesMore(this.shapeOf(term), 0);
  }

  /** Whether a term is, holds or may hide an unknown. */
  private mayHoldUnknowns(term: Term): boolean {
    return this.hidesUnknowns(term) || hasCells(this.store, term);
  }

  private mayBeUnknown(term: Term): boolean {
    if (term.kind === "value") return term.opaque;
    if (term.kind === "tuple") return false;
    const cell = this.store.get(term.id);
    return cell === undefined || cell.binding !== "bound" || cell.opaque;
  }

  /** Whether a term may hide an unknown behind a shape, so a binding to it is not sure. */
  private hidesUnknowns(term: Term): boolean {
    return termOpaque(this.store, term);
  }

  /** A term with the cells it is bound through replaced by their values. */
  private deref(term: Term): Term {
    if (term.kind !== "cell") return term;
    const id = this.resolve(term.id);
    const cell = this.store.get(id);
    if (cell?.binding === "bound" && cell.term !== null) return this.deref(cell.term);
    return { kind: "cell", id };
  }

  /** What an operation that needs a type learns: the term holds only values of it. */
  private narrow(term: Term, type: Shape): Shape {
    return this.shapeOf(this.narrowTerm(term, type));
  }

  private narrowTerm(term: Term, type: Shape, walk: Walk = newWalk(), depth = 0): Term {
    if (depth > TERM_DEPTH || --walk.left < 0) return term;
    switch (term.kind) {
      case "value":
        return { ...term, shape: meet(term.shape, type) };
      case "tuple": {
        const parts = tupleItems(type, term.items.length);
        if (parts === null) return known(none);
        return {
          kind: "tuple",
          items: term.items.map((item, index) =>
            this.narrowTerm(item, parts.items[index] ?? anyShape, walk, depth + 1),
          ),
        };
      }
      case "cell": {
        const id = this.resolve(term.id);
        const cell = this.store.get(id);
        if (cell === undefined) return term;
        if (cell.term !== null) {
          this.store.set(id, { ...cell, term: this.narrowTerm(cell.term, type, walk, depth + 1) });
        } else {
          this.store.set(id, { ...cell, shape: meet(cell.shape, type) });
        }
        return { kind: "cell", id };
      }
      default:
        return unreachable(term);
    }
  }

  private choice(left: Expression, right: Expression, environment: Environment): Result {
    const start = this.store;
    const paths = [left, right].map((alternative) => {
      this.store = this.copy(start);
      const result = this.analyze(alternative, environment);
      return { result, store: this.store };
    });
    const count = paths.reduce<Count | null>(
      (total, { result }) => plusCount(total, result.count),
      null,
    );
    const failed = paths.every(({ result }) => result.failed === true);
    return { ...this.merge(paths, count, start), ...(failed ? { failed: true as const } : {}) };
  }

  /**
   * Paths that ran from one store: what they can give, joined. A path that
   * surely fails tells nothing about the cells after it. Paths that all give
   * the same term keep it; otherwise the result is known by its shape.
   */
  private merge(
    paths: readonly { readonly result: Result; readonly store: Store }[],
    count: Count | null,
    start: Store,
  ): Result {
    const reached = paths.filter(({ result }) => reaches(result.count));
    const [first, ...rest] = reached;
    if (first === undefined) {
      this.store = this.copy(start);
      return { term: known(none), count };
    }
    if (rest.every(({ result }) => sameTerm(result.term, first.result.term))) {
      this.store = rest.reduce((joined, { store }) => joinStores(joined, store), first.store);
      return { term: first.result.term, count };
    }
    // Values with numbers on every path are one value after the join: a new
    // symbol, equal on each path to that path's value, keeps what they share.
    const numbers = reached.map(({ result, store }) => {
      this.store = store;
      return this.numberOf(result.term);
    });
    let joinedNumber: Number_ | null = null;
    if (numbers.every((number) => number !== null)) {
      joinedNumber = numberVariable(++this.numbers);
      for (const [index, { store }] of reached.entries()) {
        const number = numbers[index];
        if (number === null || number === undefined) continue;
        this.remember(store, { left: joinedNumber, relation: "=", right: number });
      }
    }
    this.store = rest.reduce((joined, { store }) => joinStores(joined, store), first.store);
    let shape: Shape = none;
    let hidden = false;
    for (const { result, store } of reached) {
      shape = join(shape, termShape(store, result.term));
      hidden ||= termOpaque(store, result.term) || hasCells(store, result.term);
    }
    if (hidden) return { term: opaque(shape), count };
    return {
      term: joinedNumber === null ? known(shape) : valueWithNumber(shape, joinedNumber, this.frame),
      count,
    };
  }

  /**
   * A nested search runs one level down, where the cells of the searches
   * around it are rigid. keep says whether its bindings carry on after it, as
   * one's and check's do for their result; its cells then become this level's.
   */
  private nested(
    run: () => Result,
    keep: boolean,
  ): { readonly result: Result; readonly store: Store } {
    const start = this.store;
    const firstCell = this.cells + 1;
    this.store = this.copy(start);
    this.level++;
    try {
      const result = run();
      return { result, store: this.store };
    } finally {
      this.level--;
      if (keep) this.rebase(firstCell);
      else this.store = start;
    }
  }

  /** Cells made by a nested search whose success this branch takes are this level's now. */
  private rebase(firstCell: number): void {
    for (const [id, cell] of this.store) {
      if (id >= firstCell && cell.level > this.level) {
        this.store.set(id, { ...cell, level: this.level });
      }
    }
  }

  /**
   * check<fx>{e}: e's count must suit fx, or the check is stuck. The node's
   * count is that of its results when it is not stuck.
   */
  private check(effect: CheckEffect, body: Expression, environment: Environment): Result {
    const narrowedBefore = this.pendingNarrowings;
    const { result: inner } = this.nested(() => this.analyze(body, environment), true);
    // A check in the body that waits on a value still to come may fail
    // after this check has its one result (pendingNarrowings).
    const deferred = this.pendingNarrowings > narrowedBefore;
    // A body with no result yet, as a recursive call's first round, decides nothing.
    if (inner.count === null) return { term: inner.term, count: null };
    const allowed = effectCount(effect);
    const counted = inner.count;
    const low = Math.max(counted.min, allowed.min);
    const high = Math.min(counted.max, allowed.max);
    const notes =
      low > high
        ? [`is stuck: its body ${countPhrase(counted)}`]
        : counted.min < allowed.min || counted.max > allowed.max
          ? [`may get stuck: its body ${countPhrase(counted)}`]
          : [];
    // A body that fails makes the check fail or stuck: it gives no result.
    if (low > high) return { term: known(none), count: never, notes, ...failure(inner) };
    // No result is a failure, so only one result counts as the value.
    const count =
      effect === "succeeds" && !deferred ? once : { min: deferred ? 0 : low, max: high };
    return {
      term: count.max === 0 ? known(none) : inner.term,
      count,
      notes,
      ...failure(inner),
    };
  }

  /**
   * The condition is a nested search. Its first success runs the then body
   * with the condition's variables; no success runs the else body.
   */
  private conditional(
    expression: Extract<Expression, { kind: "if" }>,
    environment: Environment,
  ): Result {
    const start = this.store;
    const condition = this.condition(expression.condition, environment);
    const paths: { result: Result; store: Store }[] = [];
    let count: Count | null = null;
    if (reaches(condition.result.count)) {
      this.store = condition.store;
      const then = this.analyze(expression.thenBody, condition.environment);
      // The condition's names scope over the then body, which has bound them now.
      for (const id of condition.declared) this.settle(id);
      paths.push({ result: then, store: this.store });
      count = joinCount(count, then.count);
    }
    if (condition.result.count === null || condition.result.count.min === 0) {
      this.store = this.copy(start);
      // The else runs when the condition failed: when it is one comparison
      // or equation on known values, its negation holds there.
      const negation = this.negation(expression.condition, environment);
      if (negation !== null) {
        this.remember(this.store, negation);
      }
      const otherwise = this.analyze(expression.elseBody, environment);
      paths.push({ result: otherwise, store: this.store });
      count = joinCount(count, otherwise.count);
    }
    if (paths.length === 0) return { term: known(none), count: null };
    // A stuck condition runs neither body, and a count of one does not show
    // it resolved (a suspended sum counts one), so only a condition that
    // surely fails passes the else body's failure on.
    const failed =
      condition.result.failed === true && paths.every(({ result }) => result.failed === true);
    return { ...this.merge(paths, count, start), ...(failed ? { failed: true as const } : {}) };
  }

  /** The negation of a condition that is a single comparison or equation on numbered values. */
  private negation(condition: Expression, environment: Environment): Comparison | null {
    const number = (expression: Expression): Number_ | null =>
      expression.kind === "integer" || expression.kind === "variable"
        ? this.numberOf(this.atomTerm(expression, environment, false))
        : null;
    if (condition.kind === "compare") {
      const [low, relation, high] = comparisonFact(
        condition.operator,
        number(condition.left),
        number(condition.right),
      );
      if (low === null || high === null) return null;
      return negate({ left: low, relation, right: high });
    }
    if (condition.kind === "equal") {
      const left = number(condition.left);
      const right = number(condition.right);
      if (left === null || right === null) return null;
      return { left, relation: "!=", right };
    }
    return null;
  }

  /**
   * for (c) { body }: the body runs for each of the condition's successes,
   * and the for gives the tuple of their results. A body with several results
   * forks the for, one tuple per combination; a body that fails fails it.
   * Later iterations run after earlier ones, whose bindings they share, so the
   * body is analyzed twice: once as the first iteration, once as any later one.
   */
  private loop(expression: Extract<Expression, { kind: "for" }>, environment: Environment): Result {
    const start = this.store;
    const condition = this.condition(expression.condition, environment);
    const successes = condition.result.count ?? never;
    if (successes.max === 0) {
      this.store = start;
      return { term: unit, count: once };
    }
    this.store = condition.store;
    // A matched for (MFor): each round's item is a new unknown its body matches.
    const input = expression.input;
    const withItem = (scope: Environment): Environment =>
      input === undefined
        ? scope
        : new Map([...scope, [input.item, this.newCell("free", anyShape, null)]]);
    const first = this.analyze(expression.body, withItem(condition.environment));
    for (const id of condition.declared) this.settle(id);
    const afterFirst = this.store;
    // A later success imports fresh condition variables, as the machine does.
    let later = first;
    if (successes.max > 1) {
      const next = this.condition(expression.condition, environment);
      this.store = next.store;
      later = this.analyze(expression.body, withItem(next.environment));
      for (const id of next.declared) this.settle(id);
    }
    const afterLater = this.store;
    let store = successes.max > 1 ? joinStores(afterFirst, afterLater) : afterFirst;
    if (successes.min === 0) store = joinStores(store, start);
    this.store = store;
    const bodyShape = join(this.shapeOf(first.term), this.shapeOf(later.term));
    const hidden = [first.term, later.term].some(
      (term) => this.hidesUnknowns(term) || hasCells(this.store, term),
    );
    if (first.count === null || later.count === null) {
      // Only the run with no success, which gives (), finishes.
      return successes.min === 0 ? { term: unit, count: once } : { term: known(none), count: null };
    }
    const exact = successes.min === successes.max && successes.max <= EXACT_TUPLE;
    const tupleOf = (item: Shape): Shape =>
      exact
        ? tupleShape(Array.from({ length: successes.max }, () => item))
        : join(arrayShape(item), successes.min === 0 ? tupleShape([]) : none);
    const shape = tupleOf(bodyShape);
    let count = iterations(successes, first.count, later.count);
    if (input !== undefined) {
      // The argument is a tuple of as many unknowns as rounds, which the
      // rounds' matches may have constrained in ways not tracked here.
      const argument = this.atomTerm(input.argument, environment, false);
      count = times(count, this.unify(argument, opaque(tupleOf(anyShape))));
    }
    return { term: hidden ? opaque(shape) : known(shape), count };
  }

  /**
   * An if or for condition, one level down: its leading declarations become
   * cells the body can see, and each records the shape it ends with. A success
   * passes its cells to the body's branch, so they belong to this level after.
   */
  private condition(
    condition: Expression,
    environment: Environment,
  ): { result: Result; store: Store; environment: Environment; declared: readonly number[] } {
    const start = this.store;
    const firstCell = this.cells + 1;
    this.store = this.copy(start);
    this.level++;
    // Each declaration, with the stripped body it stands for.
    const declared: { node: Expression; name: string; id: number; body: Expression }[] = [];
    const scope = new Map(environment);
    const strip = (expression: Expression): Expression => {
      if (expression.kind === "exists") {
        const id = this.newCell("free", anyShape, null);
        scope.set(expression.name, id);
        const body = strip(expression.body);
        declared.push({ node: expression, name: expression.name, id, body });
        return body;
      }
      if (expression.kind === "sequence") {
        return { ...expression, second: strip(expression.second) };
      }
      return expression;
    };
    const checks = strip(condition);
    const result = this.analyze(checks, scope);
    this.level--;
    this.rebase(firstCell);
    for (const { node, name, id, body } of declared) {
      const info = this.records.get(body);
      const shape = info?.shape ?? this.shapeOf(result.term);
      this.record(node, {
        term: known(shape),
        count: info === undefined ? result.count : info.count,
        binder: { name, shape: this.shapeOf({ kind: "cell", id }) },
      });
    }
    this.recordCopies(condition, checks);
    const store = this.store;
    this.store = start;
    return { result, store, environment: scope, declared: declared.map(({ id }) => id) };
  }

  /** Records of a stripped condition's copied sequences go to the sequences they copy. */
  private recordCopies(original: Expression, copy: Expression): void {
    if (original === copy) return;
    if (original.kind === "exists") return this.recordCopies(original.body, copy);
    if (original.kind === "sequence" && copy.kind === "sequence") {
      const info = this.records.get(copy);
      if (info !== undefined) {
        this.record(original, { term: known(info.shape), count: info.count, notes: info.notes });
      }
      this.recordCopies(original.second, copy.second);
    }
  }

  /**
   * Each thing the callee may be is called on its own copy of the cells, as
   * separate paths would be; the paths are then joined.
   */
  private call(node: Expression, calleeTerm: Term, argument: Term, assumed?: Effects): Result {
    const callee = this.shapeOf(calleeTerm);
    if (callee.kind === "any") {
      // Only a value from outside the verify (its skolem argument or a
      // contract's result) is trusted to keep a contract; a value the
      // analysis lost track of is plain any. The contract holds for ground
      // arguments, which is also what verify proves.
      const trusted = isExternal(callee) && !this.hidesUnknowns(calleeTerm);
      return trusted && this.isGround(argument)
        ? this.unknownCall(assumed, argument, node)
        : this.unknownCall(undefined, argument, node);
    }
    const targets: (() => Result)[] = [];
    const hidden = this.mayHoldUnknowns(calleeTerm);
    const asTerm = (shape: Shape): Term => (hidden ? opaque(shape) : known(shape));
    const target = this.deref(calleeTerm);
    for (const items of callee.tuples) {
      // A tuple written as a term keeps its items' identity.
      const terms =
        target.kind === "tuple" && target.items.length === items.length
          ? target.items
          : items.map(asTerm);
      targets.push(() => this.index(terms, null, argument));
    }
    const array = callee.array;
    if (array !== null) targets.push(() => this.index(null, asTerm(array), argument));
    if (callee.functions === "unknown") {
      targets.push(() => this.unknownCall(undefined, argument, node));
    } else if (callee.functions !== null) {
      for (const function_ of callee.functions) {
        targets.push(() => this.callee(node, function_, argument));
      }
    }
    // An integer, a character or a reference applied is stuck: no result, and no failure either.
    if (targets.length === 0) {
      return {
        term: known(none),
        count: never,
        notes: ["stuck: the callee is not a function or tuple"],
      };
    }
    const start = this.store;
    const paths = targets.map((run) => {
      this.store = this.copy(start);
      return { result: run(), store: this.store };
    });
    const count = paths.reduce<Count | null>(
      (joined, { result }, index) => (index === 0 ? result.count : joinCount(joined, result.count)),
      null,
    );
    const merged = this.merge(paths, count, start);
    const notes = [...new Set(paths.flatMap(({ result }) => result.notes ?? []))];
    // A call fails when every function it may call fails.
    const failed = paths.every(({ result }) => result.failed === true);
    return { ...merged, notes, ...(failed ? { failed: true as const } : {}) };
  }

  /**
   * Indexing a tuple: a known index selects at most one item, and an unknown
   * one forks over every position. fixed is a fixed tuple's item terms; each
   * is the one term for every item of a tuple of any length.
   */
  private index(fixed: readonly Term[] | null, each: Term | null, argument: Term): Result {
    if (isEmpty(meet(this.shapeOf(argument), intShape))) {
      return { term: known(none), count: never };
    }
    const choices = fixed ?? (each === null ? [] : [each]);
    if (choices.length === 0) return { term: known(none), count: never };
    // A known index selects its item, or fails outside the tuple.
    const index = this.numberOf(argument);
    if (fixed !== null && index?.variable === null) {
      const item = index.offset >= 0n ? fixed[Number(index.offset)] : undefined;
      return item === undefined
        ? { term: known(none), count: never, failed: true }
        : { term: item, count: once };
    }
    const start = this.store;
    // Each position is its own path, so selecting a cell keeps it as it is.
    // On a numbered index, the path knows which position it took, and a
    // position the facts rule out is no path.
    const paths = choices.flatMap((item, position) => {
      this.store = this.copy(start);
      if (fixed !== null && index !== null) {
        const facts = assume(this.store.facts, {
          left: index,
          relation: "=",
          right: constantNumber(BigInt(position)),
        });
        if (facts === "unsat") return [];
        this.store.facts = facts;
      }
      const result: Result = { term: item, count: once };
      return [{ result, store: this.store }];
    });
    this.store = start;
    if (paths.length === 0) return { term: known(none), count: never, failed: true };
    const target = this.deref(argument);
    const positions = fixed === null ? many : { min: fixed.length, max: fixed.length };
    let count: Count;
    if (target.kind === "cell" && this.isFree(target.id)) {
      // An index that waiting work will check may fail that check.
      const pending = this.store.get(target.id)?.pending === true;
      count = pending ? { min: 0, max: positions.max } : positions;
    } else {
      // An index that may still be unknown (unsure, hidden behind a shape, or
      // a cell of a search whose bindings are gone) may fork over every position.
      count = this.mayBeUnknown(target) ? either(maybe, positions) : maybe;
    }
    const merged = this.merge(paths, count, start);
    if (target.kind === "cell" && this.isFree(target.id)) this.bindFree(target.id, known(intShape));
    return merged;
  }

  private callee(node: Expression, callee: Callee, argument: Term): Result {
    if (callee.kind === "closure") {
      const typeCheck =
        (node.kind === "apply" && node.typeCheck === true) || node.kind === "ofType";
      const inlined = typeCheck ? this.typeCall(callee.closure, argument) : null;
      if (inlined !== null) return inlined;
      const called = this.callClosure(callee.closure, argument);
      return this.ranged(
        callee.closure,
        argument,
        this.summarized(callee.closure, argument, called),
      );
    }
    switch (callee.name) {
      case "int":
      case "char":
      case "string":
      case "tuple":
      case "type": {
        // A type is a partial identity: it returns its argument when the check holds.
        const type = builtinTypeShape(callee.name);
        const shape = this.shapeOf(argument);
        // `type` rejects a function declared <iterates>.
        const held = callee.name === "type" ? withoutIterating(shape) : shape;
        if (isEmpty(meet(held, type))) {
          // A value outside the type certainly fails it; stuck work's does not.
          const definite = !isEmpty(shape) && !this.mayHoldUnknowns(argument);
          return {
            term: known(none),
            count: never,
            ...(definite ? { failed: true as const } : {}),
          };
        }
        const target = this.deref(argument);
        // An unknown is returned at once and its check waits: the cell now
        // holds only values of the type, so a later binding in this search is
        // where it may fail. An outer search's unknown may be bound by that
        // search to anything, so there the check only decides. So may
        // `type`'s: a function shape does not say whether the function it
        // is bound to later is declared <iterates>, which `type` rejects.
        // A pending cell, a suspended sum's result, gets its value from that
        // work, not from a binding this search checks, so there the check
        // decides too, unless the cell's shape already meets the type.
        const cell = target.kind === "cell" ? this.store.get(target.id) : undefined;
        if (target.kind === "cell" && cell?.binding === "free") {
          const settled = !cell.pending || within(cell.shape, type);
          if (!settled) this.pendingNarrowings++;
          this.narrowTerm(target, type);
          return {
            term: target,
            count: this.isFree(target.id) && settled && callee.name !== "type" ? once : maybe,
          };
        }
        const narrowed = this.narrowTerm(argument, type);
        const sure =
          within(shape, type) &&
          !this.hidesUnknowns(argument) &&
          (callee.name !== "type" || !mayIterate(shape));
        return { term: narrowed, count: sure ? once : maybe };
      }
      case "any":
        // The total identity: every value, known or not, is returned as it is.
        return { term: argument, count: once };
      case "alloc": {
        const location = this.location(node);
        this.operations?.push({
          kind: "allocate",
          node,
          location,
          value: argument,
          store: this.store,
        });
        this.write([location], argument);
        return { term: known(referenceShape([location])), count: once };
      }
      case "read": {
        const reference = this.shapeOf(argument);
        if (reference.kind === "union" && reference.reference === null) {
          return { term: known(none), count: never, notes: ["stuck: read needs a reference"] };
        }
        const value = this.readTerm(reference);
        this.access("read", node, reference, value);
        return { term: value, count: once };
      }
      case "write": {
        const target = this.deref(argument);
        const [reference, written] = target.kind === "tuple" ? target.items : [];
        if (target.kind === "tuple" && reference !== undefined && written !== undefined) {
          this.access("write", node, this.shapeOf(reference), written);
          this.writeTo(this.shapeOf(reference), written);
        } else {
          const parts = tupleItems(this.shapeOf(argument), 2);
          if (parts !== null) {
            const value = opaque(parts.items[1] ?? anyShape);
            this.access("write", node, parts.items[0] ?? anyShape, value);
            this.writeTo(parts.items[0] ?? anyShape, value);
          }
        }
        return { term: unit, count: once };
      }
      case "ord": {
        // A character's code point: stuck on anything else, waiting on an
        // unknown, which a later binding to a non-character leaves stuck.
        const target = this.deref(argument);
        const free = target.kind === "cell" && this.isFree(target.id);
        const characters = free || within(this.shapeOf(argument), charShape);
        const narrowed = this.narrow(argument, charShape);
        if (narrowed === undefined || isEmpty(narrowed)) {
          return { term: known(none), count: never, notes: ["stuck: ord needs a character"] };
        }
        if (this.mayHoldUnknowns(argument)) {
          const result = this.newCell("free", intShape, null, true);
          return { term: { kind: "cell", id: result }, count: characters ? once : maybe };
        }
        return { term: known(intShape), count: characters ? once : maybe };
      }
      default:
        return unreachable(callee.name);
    }
  }

  /**
   * Verify, as in Essential Verse, where a function term is matched (the
   * authors' matchFun): `verify(u){ p := (u ⇝ at); check<fx>{…} }` with u a
   * skolem, a ground value from outside. It runs when the closure is made,
   * in the context there, as a hypothetical call whose records, signatures,
   * journal and heap are set aside. Its count after the parameter's matches
   * must suit the declared effect. Closures made inside a verify are not
   * verified, as in the authors' verify; they are where a run makes them.
   */
  private verifyAtCreation(closure: Closure, declared: DeclaredEffect): void {
    const state = this.callKey(closure, unit);
    // A key cut short stands for several states, so it is not reused.
    const key = state.includes("*") ? `${state}#${this.verifies}` : state;
    if (this.verifications.has(key)) return;
    if (this.verifies >= VERIFY_LIMIT || this.verifySteps >= VERIFY_BUDGET) {
      this.complete = false;
      return;
    }
    this.verifies++;
    this.proving.add(key);
    const saved = {
      store: this.store,
      records: this.records,
      signatures: this.signatures,
      journal: this.journal,
      heap: this.heap,
      heapGrew: this.heapGrew,
      speculative: this.speculative,
      complete: this.complete,
      steps: this.steps,
      assumedAt: this.assumedAt,
      callCache: this.callCache,
      targets: this.targets,
      operations: this.operations,
    };
    // A verify is part of the round it runs in: it keeps the level of the
    // closure's store, and shares the calls being analyzed, so a call there
    // may take an enclosing call's approximation. Its result is journaled,
    // so when that round is undone it is too, and the last round verifies
    // with the fixpoint.
    // A verify starts with no facts, as a call's body does: its verdict is
    // memoized by the closure, whatever path made it.
    this.store = copyStore(this.store, noFacts);
    this.records = new Map();
    this.signatures = new Map();
    this.journal = [];
    // The hypothetical call's writes are visible to its own reads, in a heap
    // of its own that real runs never see.
    this.heap = new Map(saved.heap);
    for (const [location, content] of this.verifyHeap) joinContent(this.heap, location, content);
    this.speculative = false;
    this.verifying = true;
    this.complete = true;
    this.steps = STEP_BUDGET - VERIFY_STEPS;
    this.assumedAt = null;
    this.callCache = new Map();
    this.operations = [];
    const target: Target = {
      node: rangeOf(closure.body, declared.domain),
      depth: 0,
      count: undefined,
    };
    this.targets = [target];
    let found: Omit<Verification, "partial"> | null = null;
    try {
      // A capture still free here may be bound before the closure runs, by
      // any branch, so verify takes it as unknown.
      this.release(closure, unit);
      const environment = new Map(closure.environment);
      const parameter = this.patternTerm(closure.parameter, environment);
      this.unify(parameter, known(externalShape));
      const result = this.analyze(closure.body, environment);
      // A body no run gets through, as one whose parameter never matches,
      // breaks no effect.
      const domain = domainOf(closure.body, declared.domain);
      const matches = domain.every((statement) => {
        const count = this.records.get(statement)?.count;
        return count !== undefined && count !== null && count.max > 0;
      });
      const count = target.count === undefined || !matches ? null : target.count;
      // A contract's culprits are in the functions it wraps, whose bodies
      // this verify analyzed through its call.
      const roots =
        declared.contract === true ? wrappedBodies(target.node, this.records) : [target.node];
      const culpritsWhere = (wrong: (count: Count) => boolean) =>
        roots.flatMap((root) => culprits(root, this.records, wrong));
      found = {
        lambda: closure.lambda,
        declared,
        count,
        range: this.shapeOf(result.term),
        fails: culpritsWhere((count) => count.min === 0),
        several: culpritsWhere((count) => count.max > 1),
        notes: reported(this.records),
        heap: this.outsideEffects(closure, result.term, this.operations),
      };
    } finally {
      for (const [location, content] of this.heap) {
        // Values from outside it are only trusted inside it.
        const shared = { shape: internalized(content.shape), opaque: content.opaque };
        if (joinContent(this.verifyHeap, location, shared)) this.verifyHeapGrew = true;
      }
      // What a fallback on the budget found is not reported, only that the
      // analysis stopped early.
      const partial = !this.complete;
      this.proving.delete(key);
      this.store = saved.store;
      this.records = saved.records;
      this.signatures = saved.signatures;
      this.journal = saved.journal;
      this.heap = saved.heap;
      this.heapGrew = saved.heapGrew;
      this.speculative = saved.speculative;
      this.verifying = false;
      this.complete = saved.complete && !partial;
      this.verifySteps += this.steps - (STEP_BUDGET - VERIFY_STEPS);
      this.steps = saved.steps;
      this.assumedAt = saved.assumedAt;
      this.callCache = saved.callCache;
      this.targets = saved.targets;
      this.operations = saved.operations;
      if (found !== null) {
        if (this.active.size > 0) {
          this.journal.push({ kind: "verification", key, previous: this.verifications.get(key) });
        }
        this.verifications.set(key, { ...found, partial });
      }
    }
  }

  /** A function's results over its verifies; undefined when one is missing or stopped early. */
  summary(lambda: Expression): Summary | undefined {
    let joined: Summary | undefined;
    for (const verification of this.verifications.values()) {
      if (verification.lambda !== lambda) continue;
      if (verification.partial) return undefined;
      joined =
        joined === undefined
          ? { range: verification.range, count: verification.count }
          : {
              range: join(joined.range, verification.range),
              count: joinCount(joined.count, verification.count),
            };
    }
    return joined;
  }

  /** Verify's findings, then checks and calls that may break an effect, in source order. */
  diagnostics(): Diagnostic[] {
    const joined = new Map<Expression, Verification>();
    const notes = new Map<Expression, Set<string>>();
    for (const [node, kept] of this.checkNotes) notes.set(node, new Set(kept));
    for (const verification of this.verifications.values()) {
      if (verification.partial) continue;
      for (const [node, found] of verification.notes) {
        const kept = notes.get(node) ?? new Set();
        for (const note of found) kept.add(note);
        notes.set(node, kept);
      }
      const earlier = joined.get(verification.lambda);
      joined.set(
        verification.lambda,
        earlier === undefined
          ? verification
          : {
              ...earlier,
              count: joinCount(earlier.count, verification.count),
              fails: [...earlier.fails, ...verification.fails],
              several: [...earlier.several, ...verification.several],
              heap: joinHeap(earlier.heap, verification.heap),
            },
      );
    }
    const found: Diagnostic[] = [];
    for (const [lambda, verification] of joined) {
      found.push(...effectDiagnostics(lambda, verification));
    }
    for (const [node, kept] of notes) {
      for (const message of kept) found.push({ node, message, culprits: [] });
    }
    return found.sort(
      (left, right) => (left.node.source?.start ?? 0) - (right.node.source?.start ?? 0),
    );
  }

  /**
   * A call to a lambda analyzes its body with this argument. A call already
   * being analyzed (recursion) gives its approximation so far, starting from
   * no result; the outer call repeats until that approximation is stable.
   * Only the round that reaches the fixpoint keeps its records.
   */
  /**
   * A type's check, run where it is made: in this path's frame and with its
   * facts, so what the type's checks learn about the value (`n >= 0`) is a
   * fact of this path, and the facts here may decide them. It is not cached,
   * since its result depends on the facts. A type that recurses is an
   * ordinary call; null then.
   */
  private typeCall(closure: Closure, argument: Term): Result | null {
    // A declared type outside what its verify proves is checked as a call is
    // (callClosure), against its effect.
    const declared = closure.lambda.kind === "lambda" && closure.lambda.declared !== undefined;
    if (declared && (!this.isGround(argument) || this.callKey(closure, unit).includes("?"))) {
      return null;
    }
    const key = this.callKey(closure, argument);
    if (this.active.has(key)) return null;
    if (this.steps > STEP_BUDGET || this.active.size >= CALL_DEPTH) return null;
    if (!this.verifying) this.called.add(closure.lambda);
    const entry: ActiveCall = { result: null, recursed: false };
    const domain = this.shapeOf(argument);
    const start = this.store;
    const mark = this.journal.length;
    this.active.set(key, entry);
    this.store = this.copy(start);
    let result: Result;
    try {
      result = this.body(closure, argument);
    } finally {
      this.active.delete(key);
    }
    if (entry.recursed) {
      this.undo(mark);
      this.store = start;
    }
    if (this.active.size === 0) this.journal.length = 0;
    return entry.recursed ? null : this.signed(closure, domain, result);
  }

  /**
   * A call to a function that declares its effect, as the authors' verify
   * takes it: the argument is checked against the domain under this path's
   * facts, and the rest has the declared effect, once verify has proved it
   * (or, inside its own verify, by induction, which holds for finished runs).
   * The count is what both this and the analysis of the body allow.
   */
  private summarized(closure: Closure, argument: Term, result: Result): Result {
    const declared = closure.lambda.kind === "lambda" ? closure.lambda.declared : undefined;
    const effect = declared?.effect;
    if (
      declared === undefined ||
      effect === undefined ||
      declared.contract === true ||
      result.count === null
    ) {
      return result;
    }
    // Verify proves the effect for ground arguments and settled captures.
    const key = this.callKey(closure, unit);
    if (!this.isGround(argument) || key.includes("?")) return result;
    const verification = this.verifications.get(key);
    const proved =
      this.proving.has(key) ||
      (verification !== undefined &&
        !verification.partial &&
        (verification.count === null || effectProblems(effect, verification.count).length === 0));
    if (!proved) return result;
    const domain = this.domainCount(closure, argument, declared.domain);
    if (domain === null) return result;
    const summary = times(domain, effectCount(effect));
    const min = Math.max(result.count.min, summary.min);
    const max = Math.min(result.count.max, summary.max);
    return min > max ? result : { ...result, count: { min, max } };
  }

  /**
   * A call to a function with a declared range: its body ends matching the
   * result against the range, so a call that returns satisfies it, proved or
   * not. Here the range's match runs again, assumed, where the call is made:
   * the parameter's matches bind the argument in this path's frame (they
   * held, since the call returned), the result's numbers become this
   * frame's, and what the range's checks learn about them, and about the
   * argument where the range mentions a parameter, are facts here. Its
   * count is the call's own: the match already ran in the body.
   */
  private ranged(closure: Closure, argument: Term, result: Result): Result {
    const range = closure.lambda.kind === "lambda" ? closure.lambda.range : undefined;
    if (range === undefined || result.count === null || result.count.max === 0) return result;
    // On a copy, kept only when every step holds.
    const start = this.store;
    this.store = this.copy(start);
    let kept = false;
    try {
      let environment = new Map(closure.environment);
      const parameter = this.patternTerm(closure.parameter, environment);
      if (this.unify(parameter, argument).max === 0) return result;
      let node = closure.body;
      for (let left = range.domain; ;) {
        if (node.kind === "exists") {
          environment = new Map(environment).set(node.name, this.newCell("free", anyShape, null));
          node = node.body;
        } else if (left > 0 && node.kind === "sequence") {
          if (this.analyze(node.first, environment).failed === true) return result;
          node = node.second;
          left--;
        } else {
          break;
        }
      }
      // The result is the range's output for some input its checks passed.
      // Only a range that gives back what it checked says something here:
      // then the result is that input, and the checks hold of it. Whether it
      // does is tried first on a fresh input of any shape, so a range that
      // returns something it captured, or that branches on its input's
      // shape, is not taken for one.
      const probe = this.probe();
      const gives = this.isolated(() => {
        const tried = this.analyze(
          range.check,
          new Map(environment).set(range.input, this.newCell("bound", anyShape, probe)),
        );
        // Its number is new, so a value with it is the probe, narrowed or not.
        const output = this.deref(tried.term);
        return (
          tried.failed !== true &&
          output.kind === "value" &&
          probe.kind === "value" &&
          output.frame === probe.frame &&
          sameNumber(output.number, probe.number)
        );
      });
      if (!gives) return result;
      // The result's values get fresh numbers, this frame's; an unknown in
      // it is the caller's own, which the checks constrain as they did the
      // input at run time.
      const local = this.localized(result.term);
      const value = this.newCell("bound", anyShape, local);
      const checked = this.analyze(range.check, new Map(environment).set(range.input, value));
      kept =
        checked.failed !== true &&
        checked.count !== null &&
        checked.count.max > 0 &&
        sameTerm(this.deref(checked.term), local);
      return kept ? { ...result, term: local } : result;
    } finally {
      if (!kept) this.store = start;
    }
  }

  /**
   * Analysis that leaves nothing behind: what it learns is only its result.
   * It runs as the pass over uncalled functions does, writing no heap,
   * calling nothing lost, verifying and checking no call, recording no heap
   * operation, and on copies of the store, the records, signatures, call
   * cache, called functions, verifications and closures made, which are put
   * back after; so is the journal.
   */
  private isolated<T>(run: () => T): T {
    const saved = {
      store: this.store,
      records: this.records,
      signatures: this.signatures,
      callCache: this.callCache,
      called: this.called,
      verifications: this.verifications,
      closures: this.closures.length,
      closureKeys: this.closureKeys,
      madeIn: this.madeIn,
      journal: this.journal.length,
      speculative: this.speculative,
      lost: this.lost,
      operations: this.operations,
    };
    this.store = this.copy(saved.store);
    this.records = new Map(saved.records);
    this.signatures = new Map(saved.signatures);
    this.callCache = new Map(saved.callCache);
    this.called = new Set(saved.called);
    this.verifications = new Map(saved.verifications);
    this.closureKeys = new Set(saved.closureKeys);
    this.madeIn = new Map(saved.madeIn);
    this.speculative = true;
    this.lost = false;
    this.operations = null;
    try {
      return run();
    } finally {
      this.store = saved.store;
      this.records = saved.records;
      this.signatures = saved.signatures;
      this.callCache = saved.callCache;
      this.called = saved.called;
      this.verifications = saved.verifications;
      this.closures.length = saved.closures;
      this.closureKeys = saved.closureKeys;
      this.madeIn = saved.madeIn;
      this.journal.length = saved.journal;
      this.speculative = saved.speculative;
      this.lost = saved.lost;
      this.operations = saved.operations;
    }
  }

  /**
   * An input no other term has, and about which nothing is known: not even
   * the result's shape, since the range's input may differ from its output.
   * A range that gives it back on every path gives back whatever it checked.
   */
  private probe(): Term {
    return {
      kind: "value",
      shape: anyShape,
      opaque: false,
      number: numberVariable(++this.numbers),
      frame: this.frame,
    };
  }

  /** A term whose numbers are this frame's: a value from another frame gets a fresh one. */
  private localized(term: Term, depth = 0): Term {
    const target = this.deref(term);
    if (target.kind === "tuple" && depth < TERM_DEPTH) {
      return { kind: "tuple", items: target.items.map((item) => this.localized(item, depth + 1)) };
    }
    return target.kind === "value" ? this.numbered(target) : target;
  }

  /**
   * How many ways the argument matches a function's domain statements, under
   * this path's facts and in its frame; on a copy, which is dropped after.
   * Null when a statement has no result yet.
   */
  private domainCount(closure: Closure, argument: Term, statements: number): Count | null {
    const start = this.store;
    this.store = this.copy(start);
    try {
      let environment = new Map(closure.environment);
      const parameter = this.patternTerm(closure.parameter, environment);
      const unified = this.unify(parameter, argument);
      if (unified.max === 0) return never;
      let count: Count | null = closure.parameter.kind === "name" ? once : unified;
      let node = closure.body;
      let left = statements;
      for (;;) {
        if (node.kind === "exists") {
          environment = new Map(environment).set(node.name, this.newCell("free", anyShape, null));
          node = node.body;
        } else if (left > 0 && node.kind === "sequence") {
          const statement = this.analyze(node.first, environment);
          if (statement.failed === true) return never;
          count = timesCount(count, statement.count);
          node = node.second;
          left--;
        } else {
          return count;
        }
      }
    } finally {
      this.store = start;
    }
  }

  private callClosure(closure: Closure, argument: Term): Result {
    if (!this.verifying) this.called.add(closure.lambda);
    const key = this.callKey(closure, argument);
    const active = this.active.get(key);
    // A key cut short may stand for other arguments too, whose approximation
    // this call cannot reuse.
    if (active !== undefined && key.includes("*")) return this.unknownCall();
    if (active !== undefined) {
      active.recursed = true;
      this.approximations++;
      // The recursive call may bind what it can reach, as the whole call does.
      this.release(closure, argument);
      return active.result === null
        ? { term: known(none), count: null }
        : { term: approximated(active.result), count: active.result.count };
    }
    // A ground call is analyzed once per key and heap: nothing it reaches
    // can be bound, and what it reads has not changed. A hit gives what
    // analyzing again would: the first analysis's records stand until its
    // round is undone, and then so is the entry (see undo).
    const cache = this.callCache;
    const cacheable = !key.includes("*") && !key.includes("?") && this.isGround(argument);
    const cacheKey = `${key}@${this.heapVersion}`;
    const hit = cacheable ? cache.get(cacheKey) : undefined;
    if (hit !== undefined) return hit;
    if (this.steps > STEP_BUDGET || this.active.size >= CALL_DEPTH) {
      this.complete = false;
      return this.unknownCall();
    }
    // Verify proves the effect for ground arguments and settled captures. A
    // call outside that (an argument that is not ground, or a capture still
    // unknown when the call is made) is checked itself against the effect,
    // in the main pass and, once a lost call may have called anything, in
    // the pass over uncalled functions.
    const declared = closure.lambda.kind === "lambda" ? closure.lambda.declared : undefined;
    const effect = declared?.effect;
    // A call's heap effects need no check here: verify's skolem argument may
    // be any value, so it covers every argument.
    const outside =
      effect !== undefined &&
      !this.verifying &&
      (!this.speculative || this.lost) &&
      (!this.isGround(argument) || this.callKey(closure, unit).includes("?"));
    const target: Target | null =
      declared !== undefined && outside
        ? { node: rangeOf(closure.body, declared.domain), depth: 0, count: undefined }
        : null;
    const approximations = this.approximations;
    // Read before the call is followed: the body may bind an unknown argument,
    // which would then look ground.
    const groundArgument = this.isGround(argument);
    // Verify's skolem argument is ground: a call whose argument may hold an
    // unknown can bind it to a reference it makes, so it is checked here.
    const heapCheck =
      declared?.heap !== undefined &&
      !this.verifying &&
      (!this.speculative || this.lost) &&
      !groundArgument;
    // Inside another call's check it is checked on its own too, and its
    // operations are the outer call's as well.
    const outer = this.operations;
    if (heapCheck) this.operations = [];
    let followed: Result;
    let effects: Map<HeapEffect, Expression[]> | null = null;
    try {
      followed = this.followCall(closure, argument, key, target);
      if (heapCheck && this.operations !== null) {
        effects = this.outsideEffects(closure, followed.term, this.operations, argument);
      }
    } finally {
      if (heapCheck && outer !== null && this.operations !== null) {
        outer.push(...this.operations);
      }
      this.operations = outer;
    }
    const heapNotes =
      effects === null || declared?.heap === undefined
        ? []
        : heapEffects
            // What verify already reports of the function is not repeated.
            .filter(
              (effect) =>
                !(declared.heap ?? []).includes(effect) &&
                effects.has(effect) &&
                this.verifications.get(this.callKey(closure, unit))?.heap.has(effect) !== true,
            )
            .map(
              (effect) =>
                `declared ${effectsText({ heap: declared.heap ?? [] })}, but this call ${heapProblems[effect]} with this argument`,
            );
    const result =
      heapNotes.length === 0
        ? followed
        : { ...followed, notes: [...(followed.notes ?? []), ...heapNotes] };
    // Only a plain value is kept: a result with cells has an identity a
    // shape cannot give back. Nor is one that used a recursive approximation.
    const plain = !this.hidesUnknowns(result.term) && !hasCells(this.store, result.term);
    if (cacheable && plain && this.approximations === approximations) {
      if (this.active.size > 0) this.journal.push({ kind: "cache", key: cacheKey });
      cache.set(`${key}@${this.heapVersion}`, {
        ...result,
        term: known(this.shapeOf(result.term)),
      });
    }
    if (effect === undefined || target === null || target.count === undefined) return result;
    if (target.count === null) return result;
    const problems = effectProblems(effect, target.count);
    if (problems.length === 0) return result;
    // Verify proved the effect for ground arguments and settled captures.
    const reason = groundArgument
      ? "before what the function captures is known"
      : "with this argument";
    const notes = problems.map((problem) =>
      declared?.defaulted === true
        ? `${CALL_DEFAULTED} ${declared.heap === undefined ? "effect" : "count effect"} is <${effect}>, but this call ${problem} ${reason}`
        : `declared <${effect}>, but this call ${problem} ${reason}`,
    );
    return { ...result, notes: [...(result.notes ?? []), ...notes] };
  }

  /**
   * Analyze a call's body, iterating to a fixpoint when it recurses; target,
   * when given, records the count of its range in the last round.
   */
  private followCall(closure: Closure, argument: Term, key: string, target: Target | null): Result {
    const entry: ActiveCall = { result: null, recursed: false };
    const domain = this.shapeOf(argument);
    this.active.set(key, entry);
    const start = this.store;
    const outerFrame = this.frame;
    try {
      for (let round = 0; ; round++) {
        // A body starts with no facts and no numbers of its own: the
        // caller's are about its own path and its own arguments.
        this.frame = ++this.frames;
        this.store = copyStore(start, noFacts);
        this.steps += 1 + Math.floor(start.size / STORE_COST);
        entry.recursed = false;
        const mark = this.journal.length;
        if (target !== null) target.count = undefined;
        const result = this.body(closure, argument, target);
        if (!entry.recursed) return this.signed(closure, domain, result);
        // A later round cannot name this round's cells, so they become hidden unknowns.
        const found: Approximation = {
          shape: this.shapeOf(result.term),
          opaque: this.hidesUnknowns(result.term) || hasCells(this.store, result.term),
          count: result.count,
        };
        const previous = entry.result;
        const next =
          previous === null
            ? found
            : round >= WIDEN_AFTER
              ? widen(previous, found)
              : {
                  shape: join(previous.shape, found.shape),
                  opaque: previous.opaque || found.opaque,
                  count: joinCount(previous.count, found.count),
                };
        if (previous !== null && sameApproximation(previous, next)) {
          return this.signed(closure, domain, { term: approximated(next), count: next.count });
        }
        if (round >= ROUND_LIMIT) return this.unknownCall();
        entry.result = next;
        this.undo(mark);
      }
    } finally {
      // The caller's facts and numbers hold after the call: they are about values.
      this.frame = outerFrame;
      this.store.facts = start.facts;
      this.active.delete(key);
      if (this.active.size === 0) this.journal.length = 0;
    }
  }

  /**
   * A call the analysis cannot follow may bind any free cell it can reach,
   * which may be any of this search's, and write anything to any reference.
   */
  private unknownCall(assumed?: Effects, argument: Term = unit, node?: Expression): Result {
    // Without a declared heap effect it may touch any state, as Verse's default allows.
    this.operations?.push({
      kind: "call",
      node: node ?? null,
      effects: assumed?.heap ?? heapEffects,
      argument,
      store: this.store,
    });
    const effect = assumed?.effect;
    if (effect === undefined || !this.verifying) {
      // Any function may be the one called, so none is surely uncalled.
      if (!this.speculative && !this.verifying) this.lost = true;
      this.write([...this.locations.values()], opaque(anyShape));
      this.releaseAll();
      return unknown;
    }
    // Verify assumes a contract's unknown function keeps its count, as the
    // authors' verify does for a skolem function: what verify proves holds
    // for ground arguments and such functions. Every call that passes a
    // function is checked where it is made (callClosure), against the
    // function passed. What it may write is in the heap already: the heap
    // holds every write of the program's functions, and the call's heap
    // effects are those it declares, or any.
    this.release(null, argument);
    this.assumedAt = node ?? null;
    // It has the declared effect, and its result is a ground value from
    // outside, as the authors' verify binds it to a fresh skolem: equations
    // on it decide, and the range's checks narrow it. With <fails> it fails.
    return {
      term: known(externalShape),
      count: effectCount(effect),
      ...(effect === "fails" ? { failed: true as const } : {}),
    };
  }

  /** Free cells a call can reach, through its argument and captures, may be bound by it. */
  private release(closure: Closure | null, argument: Term): void {
    const walk = newWalk();
    const seen = new Set<string>();
    let truncated = false;
    const visit = (term: Term, depth: number): void => {
      if (depth > TERM_DEPTH || --walk.left < 0) {
        truncated = true;
        return;
      }
      const target = this.deref(term);
      if (target.kind === "tuple") {
        for (const item of target.items) visit(item, depth + 1);
      } else if (target.kind === "cell") {
        const cell = this.store.get(target.id);
        if (cell?.binding === "free") this.store.set(target.id, { ...cell, binding: "unsure" });
        else if (cell !== undefined) shape(cell.shape, depth + 1);
      } else {
        shape(target.shape, depth + 1);
      }
    };
    // Functions in a value reach the cells they capture, and those reach theirs.
    const shape = (value: Shape, depth: number): void => {
      if (value.kind === "any") return;
      if (depth > TERM_DEPTH || --walk.left < 0) {
        truncated = true;
        return;
      }
      if (value.functions !== null && value.functions !== "unknown") {
        for (const callee of value.functions) {
          if (callee.kind === "closure") captured(callee.closure, depth + 1);
        }
      }
      for (const part of [...value.tuples.flat(), ...(value.array === null ? [] : [value.array])]) {
        shape(part, depth + 1);
      }
    };
    const captured = (callee: Closure, depth: number): void => {
      if (seen.has(callee.key)) return;
      seen.add(callee.key);
      for (const name of this.captures.get(callee.lambda) ?? []) {
        const id = callee.environment.get(name);
        // A capture made on a path this store left cannot be followed.
        if (id !== undefined && resolvedCell(this.store, id) === undefined) truncated = true;
        else if (id !== undefined) visit({ kind: "cell", id }, depth);
      }
    };
    visit(argument, 0);
    if (closure !== null) captured(closure, 0);
    // What the walk could not reach may be any of this search's free cells.
    if (truncated) this.releaseAll();
  }

  /** Every free cell of this search may be bound by work the analysis cannot follow. */
  private releaseAll(): void {
    for (const [id, cell] of this.store) {
      if (cell.binding === "free" && cell.level === this.level && cell.link === null) {
        this.store.set(id, { ...cell, binding: "unsure" });
      }
    }
  }

  /** Join a finished call into its lambda's signature, and give back its result. */
  private signed(closure: Closure, domain: Shape, result: Result): Result {
    const lambda = closure.lambda;
    const previous = this.signatures.get(lambda);
    if (this.active.size > 1) this.journal.push({ kind: "signature", lambda, previous });
    const range = this.shapeOf(result.term);
    this.signatures.set(
      lambda,
      previous === undefined
        ? { domain, range, count: result.count }
        : {
            domain: join(previous.domain, domain),
            range: join(previous.range, range),
            count: joinCount(previous.count, result.count),
          },
    );
    return result;
  }

  private undo(mark: number): void {
    while (this.journal.length > mark) {
      const entry = this.journal.pop();
      if (entry === undefined) break;
      if (entry.kind === "signature") {
        if (entry.previous === undefined) this.signatures.delete(entry.lambda);
        else this.signatures.set(entry.lambda, entry.previous);
      } else if (entry.kind === "deferred") {
        this.deferred.length = entry.length;
      } else if (entry.kind === "settled") {
        this.settled.delete(entry.item);
      } else if (entry.kind === "cache") {
        this.callCache.delete(entry.key);
      } else if (entry.kind === "verification") {
        if (entry.previous === undefined) this.verifications.delete(entry.key);
        else this.verifications.set(entry.key, entry.previous);
      } else if (entry.previous === undefined) {
        this.records.delete(entry.node);
      } else {
        this.records.set(entry.node, entry.previous);
      }
    }
  }

  /** The parameter, as fresh cells unified with the argument, then the body. */
  private body(closure: Closure, argument: Term, target: Target | null = null): Result {
    const environment = new Map(closure.environment);
    const parameter = this.patternTerm(closure.parameter, environment);
    // Read before unifying, which narrows a mismatched argument to nothing.
    const valued = !isEmpty(this.shapeOf(argument));
    const unified = this.unify(parameter, argument);
    // A name parameter is a fresh cell no argument can contain, so taking the
    // argument always holds, even one that may hide unknowns.
    const matched = closure.parameter.kind === "name" && unified.max > 0 ? once : unified;
    // A parameter that cannot match leaves the body unreached; an argument
    // with no values is stuck work's, which the machine goes on past.
    if (matched.max === 0 && valued) {
      return { term: known(none), count: never, failed: true };
    }
    if (target !== null) this.targets.push(target);
    let body: Result;
    try {
      body = this.analyze(closure.body, environment);
    } finally {
      if (target !== null) this.targets.pop();
    }
    return {
      term: body.term,
      count: timesCount(matched, body.count),
      ...(body.failed === true ? { failed: true as const } : {}),
    };
  }

  private patternTerm(pattern: Pattern, environment: Map<string, number>): Term {
    if (pattern.kind === "name") {
      const id = this.newCell("free", anyShape, null);
      this.parameterParts.add(id);
      environment.set(pattern.name, id);
      return { kind: "cell", id };
    }
    return {
      kind: "tuple",
      items: pattern.items.map((item) => this.patternTerm(item, environment)),
    };
  }

  /** A closure's key is its lambda and the cells its free names stand for. */
  private closure(lambda: Extract<Atom, { kind: "lambda" }>, environment: Environment): Callee {
    let number = this.lambdaKeys.get(lambda);
    if (number === undefined) {
      number = this.lambdaKeys.size + 1;
      this.lambdaKeys.set(lambda, number);
    }
    let names = this.captures.get(lambda);
    if (names === undefined) {
      names = [...freeVariables(lambda)].sort();
      this.captures.set(lambda, names);
    }
    const ids = names.map((name) => environment.get(name) ?? 0);
    // A closure holds what it captures: those cells are mentioned now.
    for (const id of ids) this.unmentioned.delete(id);
    const captured = ids.join(",");
    const closure: Closure = {
      lambda,
      key: `${number}@${captured}`,
      parameter: lambda.parameter,
      body: lambda.body,
      environment,
    };
    // Only closures a run may make: not those made inside a verify.
    if (!this.verifying) {
      if (!this.closureKeys.has(closure.key)) {
        this.closureKeys.add(closure.key);
        this.closures.push(closure);
      }
      if (!this.madeIn.has(closure.key)) this.madeIn.set(closure.key, this.store);
    }
    // Verified where it is made; in the pass over uncalled functions only
    // once a call the main pass could not follow may have called them.
    const declared = lambda.declared;
    if (declared !== undefined && !this.verifying && (!this.speculative || this.lost)) {
      // A definition binds its name after making the closure, as in
      // `f(n) := … f[n - 1] …`: one that captures an unknown waits for
      // the end of the pass, its path's store having bound it by then.
      const waits = this.unknownCaptures(closure);
      if (waits.size > 0) {
        if (this.active.size > 0) {
          this.journal.push({ kind: "deferred", length: this.deferred.length });
        }
        this.deferred.push({ closure, declared, store: this.store, waits });
      } else {
        this.verifyAtCreation(closure, declared);
      }
    }
    return { kind: "closure", closure };
  }

  /**
   * The exists of a cell ends: verify the closures that waited on it, in
   * the store there, which holds what its block bound. A closure is verified
   * once every cell it waits on has ended, as the definitions of a block
   * bind its names together (`f := … g …; g := …`).
   */
  private settle(id: number): void {
    this.ended.add(id);
    for (const item of this.deferred) {
      if (!item.waits.has(id) || this.settled.has(item)) continue;
      // Each name it waits on must have been bound by its block.
      if (![...item.waits].every((waited) => this.ended.has(waited))) continue;
      if (this.active.size > 0) this.journal.push({ kind: "settled", item });
      this.settled.add(item);
      this.verifyAtCreation(item.closure, item.declared);
    }
  }

  /**
   * The unknown cells a closure reaches through what it captures, and
   * through the captures of the functions bound there in turn: `odd`
   * captures `even`, which captures `odd` itself, still unknown while `odd`
   * is being made. Past the walk, a cell that never ends (-1) keeps the
   * closure waiting for the end of the pass.
   */
  private unknownCaptures(closure: Closure): Set<number> {
    const found = new Set<number>();
    const seen = new Set<string>();
    const walk = newWalk();
    const visit = (term: Term, depth: number): void => {
      if (depth > TERM_DEPTH || --walk.left < 0) {
        found.add(-1);
        return;
      }
      // Every cell on a link chain to an unknown: each one's exists must
      // end, since one of them ending does not bind the others.
      if (term.kind === "cell") {
        const chain: number[] = [];
        for (let id: number | null = term.id; id !== null;) {
          chain.push(id);
          id = this.store.get(id)?.link ?? null;
        }
        const root = chain.at(-1);
        const cell = root === undefined ? undefined : this.store.get(root);
        if (cell?.binding === "free") {
          for (const id of chain) found.add(id);
          return;
        }
      }
      const target = this.deref(term);
      if (target.kind === "tuple") for (const item of target.items) visit(item, depth + 1);
      else if (target.kind === "cell") {
        const cell = this.store.get(target.id);
        if (cell?.binding === "free") found.add(target.id);
        else if (cell !== undefined) shape(cell.shape, depth + 1);
      } else shape(target.shape, depth + 1);
    };
    const shape = (value: Shape, depth: number): void => {
      if (value.kind === "any") return;
      if (depth > TERM_DEPTH || --walk.left < 0) {
        found.add(-1);
        return;
      }
      for (const callee of value.functions === "unknown" ? [] : (value.functions ?? [])) {
        if (callee.kind === "closure") captured(callee.closure, depth + 1);
      }
      for (const part of [...value.tuples.flat(), ...(value.array === null ? [] : [value.array])]) {
        shape(part, depth + 1);
      }
    };
    const captured = (callee: Closure, depth: number): void => {
      if (seen.has(callee.key)) return;
      seen.add(callee.key);
      for (const name of this.captures.get(callee.lambda) ?? []) {
        const id = callee.environment.get(name);
        if (id !== undefined) visit({ kind: "cell", id }, depth);
      }
    };
    captured(closure, 0);
    return found;
  }

  /**
   * Verify the deferred closures whose waited cells an equation has just
   * bound, as `f := … f …` binds f: then calls of f later in the block take
   * its proved effect as their summary. Only on the store it was made in,
   * before any fork: a binding on one branch is not what another sees, and
   * the verdict is memoized by cells, not by their values.
   */
  private settleBound(): void {
    if (this.verifying) return;
    // A snapshot: verifying may defer more closures.
    for (const item of this.deferred.slice()) {
      if (this.settled.has(item) || item.store !== this.store) continue;
      const bound = [...item.waits].every(
        (waited) => this.store.get(this.resolve(waited))?.binding === "bound",
      );
      if (!bound || this.unknownCaptures(item.closure).size > 0) continue;
      if (this.active.size > 0) this.journal.push({ kind: "settled", item });
      this.settled.add(item);
      this.verifyAtCreation(item.closure, item.declared);
    }
  }

  /** Verify the closures that no exist settled, in the store they were made in. */
  private verifyDeferred(): void {
    const store = this.store;
    for (const item of this.deferred) {
      if (this.settled.has(item)) continue;
      this.store = item.store;
      this.verifyAtCreation(item.closure, item.declared);
    }
    this.deferred = [];
    this.settled = new Set();
    this.store = store;
  }

  /** A read or a write, for the running verify's operations. */
  private access(kind: "read" | "write", node: Expression, reference: Shape, value: Term): void {
    if (this.operations === null) return;
    const locations =
      reference.kind === "any" || reference.reference === "unknown"
        ? "unknown"
        : (reference.reference ?? []);
    this.operations.push({ kind, node, locations, value, store: this.store });
  }

  /**
   * The heap effects a verify's call has on state outside it, each with the
   * nodes that have it. The call's own state does not count, as Verse lets a
   * function keep local vars. Locations are allocation sites, so a site the
   * call allocates may also stand for references earlier calls made there,
   * which are outside state. Those reach the call only through its captures
   * or what it reads from outside state: its argument and an unknown call's
   * result are values from outside, whose references are unknown, and an
   * unknown reference is always outside. So a site the call allocates is its
   * own unless its references may reach outside: through the captures, what
   * is read or written in outside state, or an unknown call's argument. An
   * allocation also counts when the result may hold it. Where the walk loses
   * track of what a value holds (a shape widened to any), it may hold any of
   * the call's sites: then none of them is its own.
   */
  private outsideEffects(
    closure: Closure,
    result: Term,
    operations: readonly Operation[],
    argument: Term = unit,
  ): Map<HeapEffect, Expression[]> {
    const own = new Set<number>();
    for (const operation of operations) {
      if (operation.kind === "allocate") own.add(operation.location);
    }
    const shared = new Set<number>();
    let lost = false;
    const outside = (locations: readonly number[] | "unknown") =>
      locations === "unknown" ||
      locations.some((location) => !own.has(location) || shared.has(location));
    // The captures and the argument are walked as the call leaves them: an
    // unknown of the caller's that the call bound holds what it was bound to.
    let early = false;
    for (const name of this.captures.get(closure.lambda) ?? []) {
      const id = closure.environment.get(name);
      if (id !== undefined && !this.reach({ kind: "cell", id }, this.store, shared)) early = true;
    }
    if (!this.reach(argument, this.store, shared)) early = true;
    for (const operation of operations) {
      if (
        operation.kind === "call" &&
        !this.reach(operation.argument, operation.store, shared, true)
      ) {
        early = true;
      }
    }
    // A read gives what writes put there. Outside state held, before the
    // call, none of its references, and its writes there are walked as
    // escapes: what the walk misses in such a value is none of the call's.
    // The call's own location holds what the call put there, its initial
    // value and its writes, whose walks are kept per location: a read of it
    // names their references, and loses track where one of them did.
    const reads = new Map<Term, readonly number[] | "unknown">();
    for (const operation of operations) {
      if (operation.kind === "read") reads.set(operation.value, operation.locations);
    }
    const holds = new Map<number, Set<number>>();
    const lossy = new Set<number>();
    const expand = (value: Term, into: Set<number>): boolean | null => {
      const locations = reads.get(value);
      if (locations === undefined) return null;
      this.reach(value, this.store, into);
      if (locations === "unknown") return true;
      let whole = true;
      for (const location of locations) {
        if (!own.has(location) || shared.has(location)) continue;
        for (const held of holds.get(location) ?? []) into.add(held);
        if (lossy.has(location)) whole = false;
      }
      return whole;
    };
    const measure = () =>
      shared.size + lossy.size + [...holds.values()].reduce((sum, held) => sum + held.size, 0);
    for (;;) {
      const size = measure();
      lost = false;
      for (const operation of operations) {
        if (operation.kind === "read" && outside(operation.locations)) {
          this.reach(operation.value, operation.store, shared);
        }
      }
      for (const operation of operations) {
        if (operation.kind !== "write" && operation.kind !== "allocate") continue;
        const locations =
          operation.kind === "allocate" ? [operation.location] : operation.locations;
        // A value written may hold unknowns bound after, which the walk cannot see.
        if (outside(locations)) {
          if (!this.reach(operation.value, operation.store, shared, true, expand)) lost = true;
        }
        if (locations === "unknown") continue;
        for (const location of locations) {
          if (!own.has(location) || shared.has(location)) continue;
          const held = holds.get(location) ?? new Set<number>();
          holds.set(location, held);
          if (!this.reach(operation.value, operation.store, held, true, expand)) {
            lossy.add(location);
          }
        }
      }
      if (measure() === size) break;
    }
    if (lost || early) for (const location of own) shared.add(location);
    const returned = new Set<number>();
    const whole = this.reach(result, this.store, returned, false, expand);
    const found = new Map<HeapEffect, Expression[]>();
    const add = (effect: HeapEffect, node: Expression | null) => {
      const nodes = found.get(effect) ?? [];
      if (node !== null) nodes.push(node);
      found.set(effect, nodes);
    };
    for (const operation of operations) {
      switch (operation.kind) {
        case "read":
          if (outside(operation.locations)) add("reads", operation.node);
          break;
        case "write":
          if (outside(operation.locations)) add("writes", operation.node);
          break;
        case "allocate": {
          const location = operation.location;
          if (!whole || shared.has(location) || returned.has(location)) {
            add("allocates", operation.node);
          }
          break;
        }
        case "call":
          for (const effect of operation.effects) add(effect, operation.node);
          break;
        default:
          unreachable(operation);
      }
    }
    return found;
  }

  /**
   * Add the locations a term's references may be, through its parts and the
   * captures of its closures, in a store; false when the walk lost track,
   * as at a shape widened to any or a value hiding unknowns. An unknown bound
   * on some paths (unsure) may hold what its shape allows. One still unbound
   * holds nothing yet; when the term is walked as it was then (later), what
   * binds it after is unseen, so the walk loses track there.
   */
  private reach(
    term: Term,
    store: Store,
    into: Set<number>,
    later = false,
    expand: (value: Term, into: Set<number>) => boolean | null = () => null,
  ): boolean {
    const saved = this.store;
    this.store = store;
    const walk = newWalk();
    const seen = new Set<string>();
    let whole = true;
    const visit = (part: Term, depth: number): void => {
      if (depth > TERM_DEPTH || --walk.left < 0) {
        whole = false;
        return;
      }
      const target = this.deref(part);
      // A value a read gave: what it may hold is what was written there.
      const read = expand(part, into) ?? (target === part ? null : expand(target, into));
      if (read !== null) {
        if (!read) whole = false;
        return;
      }
      if (target.kind === "tuple") {
        for (const item of target.items) visit(item, depth + 1);
      } else if (target.kind === "cell") {
        const cell = this.store.get(target.id);
        // One bound to a value a read gave, though only by shape.
        const bound = cell?.opaqueValue === undefined ? null : expand(cell.opaqueValue, into);
        if (bound !== null) {
          if (!bound) whole = false;
          return;
        }
        // A cell bound on every path whose term a join dropped is no unknown,
        // and one whose shape holds no reference nor function stays without one.
        if (cell === undefined) whole = false;
        else if (later && cell.binding !== "bound" && !referenceFree(cell.shape)) whole = false;
        else if (cell.binding !== "free") shape(cell.shape, depth + 1);
      } else {
        if (target.opaque) whole = false;
        shape(target.shape, depth + 1);
      }
    };
    const shape = (value: Shape, depth: number): void => {
      if (value.kind === "any") {
        if (value.external !== true) whole = false;
        return;
      }
      if (depth > TERM_DEPTH || --walk.left < 0) {
        whole = false;
        return;
      }
      if (value.reference === "unknown") whole = false;
      else if (value.reference !== null) for (const location of value.reference) into.add(location);
      if (value.functions === "unknown") whole = false;
      else if (value.functions !== null) {
        for (const callee of value.functions) {
          if (callee.kind === "closure") captured(callee.closure, depth + 1);
        }
      }
      for (const part of [...value.tuples.flat(), ...(value.array === null ? [] : [value.array])]) {
        shape(part, depth + 1);
      }
    };
    const captured = (closure: Closure, depth: number): void => {
      if (seen.has(closure.key)) return;
      seen.add(closure.key);
      for (const name of this.captures.get(closure.lambda) ?? []) {
        const id = closure.environment.get(name);
        if (id === undefined) continue;
        if (resolvedCell(this.store, id) === undefined) whole = false;
        else visit({ kind: "cell", id }, depth);
      }
    };
    try {
      visit(term, 0);
    } finally {
      this.store = saved;
    }
    return whole;
  }

  /** Each allocation site's location, as a number. */
  private location(node: Expression): number {
    let location = this.locations.get(node);
    if (location === undefined) {
      location = this.locations.size + 1;
      this.locations.set(node, location);
    }
    return location;
  }

  /**
   * Join a value into locations; growing contents mean another whole-program
   * round. A value that is or holds a cell may hold an unknown when read.
   */
  private write(locations: readonly number[], written: Term): void {
    if (this.speculative) return;
    const shape = this.shapeOf(written);
    const hidden = this.hidesUnknowns(written) || hasCells(this.store, written);
    for (const location of locations) {
      const held = this.heap.get(location) ?? { shape: none, opaque: false };
      const next = { shape: join(held.shape, shape), opaque: held.opaque || hidden };
      if (shapeKey(next.shape) !== shapeKey(held.shape) || next.opaque !== held.opaque) {
        this.heap.set(location, next);
        this.heapGrew = true;
        this.heapVersion++;
      }
    }
  }

  /** A write through a reference of a shape: an unknown reference may be any location. */
  private writeTo(reference: Shape, written: Term): void {
    if (reference.kind === "any" || reference.reference === "unknown") {
      this.write([...this.locations.values()], written);
    } else if (reference.reference !== null) {
      this.write(reference.reference, written);
    }
  }

  private read(reference: Shape): Content {
    if (reference.kind === "any" || reference.reference === "unknown") {
      return { shape: anyShape, opaque: true };
    }
    if (reference.reference === null) return { shape: none, opaque: false };
    return reference.reference.reduce<Content>(
      (content, location) => {
        const held = this.heap.get(location) ?? { shape: none, opaque: false };
        return { shape: join(content.shape, held.shape), opaque: content.opaque || held.opaque };
      },
      { shape: none, opaque: false },
    );
  }

  private readTerm(reference: Shape): Term {
    const content = this.read(reference);
    return content.opaque ? opaque(content.shape) : known(content.shape);
  }

  private shapeOf(term: Term): Shape {
    return termShape(this.store, term);
  }

  /**
   * A key for a call: the closure, then its argument and captured cells as
   * shapes. Free cells are numbered by first appearance, so `(a, a)` and
   * `(a, b)` differ, and a captured cell bound since an earlier call gives a
   * different key from when it was free.
   */
  private callKey(closure: Closure, argument: Term): string {
    const numbers = new Map<number, number>();
    const walk = newWalk();
    const key = (term: Term, depth: number): string => {
      if (depth > TERM_DEPTH || --walk.left < 0) return "*";
      const target = this.deref(term);
      if (target.kind === "cell") {
        const whole = this.shapeOf(target);
        // Keys tell external values apart, since verify trusts them.
        const shape = brief(shapeKey(whole));
        if (!this.isFree(target.id)) return `~${shape}${functions(whole, depth)}`;
        let number = numbers.get(target.id);
        if (number === undefined) {
          number = numbers.size;
          numbers.set(target.id, number);
        }
        // A pending cell's binding may fail its waiting check; a plain one's may not.
        const pending = this.store.get(target.id)?.pending === true ? "!" : "";
        return `?${number}${pending}${shape}`;
      }
      if (target.kind === "tuple") {
        return `(${target.items.map((item) => key(item, depth + 1)).join(",")})`;
      }
      return `${target.opaque ? "~" : ""}${brief(shapeKey(target.shape))}${functions(target.shape, depth)}`;
    };
    // A closure's state is that of the cells it captures, and of theirs in turn.
    const seen = new Set<string>();
    const state = (callee: Closure, depth: number): string => {
      if (seen.has(callee.key)) return "";
      seen.add(callee.key);
      return (this.captures.get(callee.lambda) ?? [])
        .map((name) => {
          const id = callee.environment.get(name);
          return id === undefined ? "" : key({ kind: "cell", id }, depth + 1);
        })
        .join(",");
    };
    // Closures anywhere in a shape, inside tuples too, bring their captured state.
    const functions = (shape: Shape, depth: number): string => {
      if (shape.kind === "any") return "";
      // State left out makes the key partial, so it is never reused for recursion.
      if (depth > TERM_DEPTH || --walk.left < 0) return "*";
      const known = shape.functions;
      const own =
        known !== null && known !== "unknown"
          ? known
              .map((callee) =>
                callee.kind === "closure" ? `{${state(callee.closure, depth)}}` : "",
              )
              .join("")
          : "";
      const parts = [...shape.tuples.flat(), ...(shape.array === null ? [] : [shape.array])];
      return own + parts.map((part) => functions(part, depth + 1)).join("");
    };
    return `${closure.key}:${key(argument, 0)}|${state(closure, 0)}`;
  }

  /** Whether a cell is free and belongs to this search, so unification can bind it. */
  private isFree(id: number): boolean {
    const cell = this.store.get(this.resolve(id));
    return cell !== undefined && cell.binding === "free" && cell.level === this.level;
  }

  private cellId(environment: Environment, name: string): number | undefined {
    const id = environment.get(name);
    if (id === undefined) return undefined;
    this.unmentioned.delete(id);
    return this.resolve(id);
  }

  /**
   * Whether an equation `left = right` is the first use of a new unknown
   * left, which right does not mention: it then binds left surely.
   */
  private firstUse(left: Atom, environment: Environment, right: Expression): boolean {
    if (left.kind !== "variable") return false;
    const id = environment.get(left.name);
    return (
      id !== undefined &&
      this.unmentioned.has(id) &&
      this.isFree(id) &&
      !freeVariables(right).has(left.name)
    );
  }

  /**
   * Whether `left = right` is MTup's `u = (x1, x2)` on a parameter's part u:
   * the items distinct new unknowns. They become parts in turn.
   */
  private isSplit(left: Atom, right: Expression, environment: Environment): boolean {
    if (left.kind !== "variable" || right.kind !== "tuple") return false;
    const part = environment.get(left.name);
    if (part === undefined || !this.parameterParts.has(part)) return false;
    const ids = right.items.map((item) =>
      item.kind === "variable" ? environment.get(item.name) : undefined,
    );
    const split =
      new Set(ids).size === ids.length &&
      ids.every(
        (id) => id !== undefined && id !== part && this.unmentioned.has(id) && this.isFree(id),
      );
    if (split) for (const id of ids) if (id !== undefined) this.parameterParts.add(id);
    return split;
  }

  private resolve(id: number): number {
    let current = id;
    for (let cell = this.store.get(current); cell?.link != null; cell = this.store.get(current)) {
      current = cell.link;
    }
    return current;
  }

  private newCell(
    binding: Cell["binding"],
    shape: Shape,
    term: Term | null,
    pending = false,
  ): number {
    const id = ++this.cells;
    this.store.set(id, {
      binding,
      level: this.level,
      link: null,
      shape,
      term,
      opaque: false,
      pending,
    });
    return id;
  }
}

/**
 * Whether a value of the shape may reach more than its own parts: through a
 * reference's content or a function's captures. Any value may.
 */
function reachesMore(shape: Shape, depth: number): boolean {
  // An external value is ground, as verify takes its argument; call sites
  // check calls with other arguments.
  if (shape.kind === "any") return shape.external !== true;
  if (depth > TERM_DEPTH) return true;
  if (shape.reference !== null || shape.functions !== null) return true;
  const parts = [...shape.tuples.flat(), ...(shape.array === null ? [] : [shape.array])];
  return parts.some((part) => reachesMore(part, depth + 1));
}

/** Join content into a heap's location; whether that changed it. */
function joinContent(heap: Map<number, Content>, location: number, content: Content): boolean {
  const held = heap.get(location);
  const next =
    held === undefined
      ? content
      : { shape: join(held.shape, content.shape), opaque: held.opaque || content.opaque };
  if (
    held !== undefined &&
    shapeKey(next.shape) === shapeKey(held.shape) &&
    next.opaque === held.opaque
  ) {
    return false;
  }
  heap.set(location, next);
  return true;
}

/** What one verification of a closure found. */
interface Verification {
  readonly lambda: Expression;
  readonly declared: DeclaredEffect;
  /** Null when no run gets through the body, which breaks no effect. */
  readonly count: Count | null;
  /** The shape of the body's results on the unknown argument. */
  readonly range: Shape;
  /** Nodes that may fail, and nodes that may give several results. */
  readonly fails: readonly Expression[];
  readonly several: readonly Expression[];
  /** The heap effects its call may have on state outside it, each with the nodes that have it. */
  readonly heap: ReadonlyMap<HeapEffect, readonly Expression[]>;
  /** Checks and calls in it that may break their effect. */
  readonly notes: ReadonlyMap<Expression, readonly string[]>;
  /** Stopped on its budget: what it found may come from a fallback, so it reports nothing. */
  readonly partial: boolean;
}

/** How a call's note begins where the function wrote no count (countFindingText). */
const CALL_DEFAULTED = "a function with no";

/** The notes in records that are diagnostics: checks that may get stuck, calls that may break an effect. */
function reported(records: ReadonlyMap<Expression, NodeInfo>): Map<Expression, string[]> {
  const found = new Map<Expression, string[]>();
  for (const [node, info] of records) {
    const notes = info.notes.filter(
      (note) =>
        (node.kind === "check" && note.includes("stuck: its body")) ||
        (node.kind === "apply" &&
          (note.startsWith("declared <") || note.startsWith(CALL_DEFAULTED))),
    );
    if (notes.length > 0) found.set(node, notes);
  }
  return found;
}

/** A shape with no value from outside a verify in it: what other verifies may see. */
function internalized(shape: Shape): Shape {
  if (shape.kind === "any") return anyShape;
  return {
    ...shape,
    tuples: shape.tuples.map((items) => items.map(internalized)),
    array: shape.array === null ? null : internalized(shape.array),
  };
}

/** Whether a shape has no tuple of any length, so no value of it can contain a cell. */
function hasTuples(shape: Extract<Shape, { kind: "union" }>): boolean {
  return shape.tuples.length > 0 || shape.array !== null;
}

function effectCount(effect: CheckEffect): Count {
  switch (effect) {
    case "succeeds":
      return once;
    case "decides":
      return maybe;
    case "fails":
      return never;
    case "iterates":
      return many;
    default:
      return unreachable(effect);
  }
}

/**
 * The part of a function's body that verify checks: past its first domain
 * statements, along the spine of sequences, through the exists around them.
 */
function rangeOf(body: Expression, domain: number): Expression {
  let node = body;
  let left = domain;
  for (;;) {
    // An exists past the domain statements is the body's (see bodySpine).
    if (node.kind === "exists" && left > 0) node = node.body;
    else if (left > 0 && node.kind === "sequence") {
      node = node.second;
      left--;
    } else return node;
  }
}

/** The domain statements that rangeOf passes. */
function domainOf(body: Expression, domain: number): Expression[] {
  const statements: Expression[] = [];
  let node = body;
  for (;;) {
    if (node.kind === "exists" && statements.length < domain) node = node.body;
    else if (statements.length < domain && node.kind === "sequence") {
      statements.push(node.first);
      node = node.second;
    } else return statements;
  }
}

/**
 * The innermost nodes of a body with a wrong count, outside failure
 * contexts: a node is a culprit when none of its parts in the same context is.
 */
function culprits(
  node: Expression,
  records: ReadonlyMap<Expression, NodeInfo>,
  wrong: (count: Count) => boolean,
): Expression[] {
  const info = records.get(node);
  if (info === undefined || info.count === null || !wrong(info.count)) return [];
  const inner = sameContext(node).flatMap((part) => culprits(part, records, wrong));
  return inner.length > 0 ? inner : [node];
}

/**
 * A node's parts whose failure or choices are its own. An if or for
 * condition, one, all, check and a function body are contexts of their own.
 */
function sameContext(node: Expression): readonly Expression[] {
  switch (node.kind) {
    case "exists":
      return [node.body];
    case "var":
      return [node.value, node.body];
    case "set":
      return [node.value];
    case "equal":
      return [node.right];
    case "sequence":
      return [node.first, node.second];
    case "choice":
      return [node.left, node.right];
    case "if":
      return [node.thenBody, node.elseBody];
    case "for":
      return [node.body];
    case "integer":
    case "char":
    case "variable":
    case "current":
    case "tuple":
    case "lambda":
    case "builtin":
    case "all":
    case "one":
    case "check":
    case "fail":
    case "arithmetic":
    case "compare":
    case "apply":
    case "ofType":
      return [];
    case "ascription":
      return [node.body];
    default:
      return unreachable(node);
  }
}

/** The bodies of the known functions a contract's call reaches. */
function wrappedBodies(
  range: Expression,
  records: ReadonlyMap<Expression, NodeInfo>,
): Expression[] {
  const call = assumedCall(range);
  const shape = call === null ? undefined : records.get(call.callee)?.shape;
  if (shape === undefined || shape.kind === "any") return [];
  if (shape.functions === null || shape.functions === "unknown") return [];
  return shape.functions.flatMap((callee) =>
    callee.kind === "closure" ? [callee.closure.body] : [],
  );
}

function assumedCall(node: Expression): Extract<Expression, { kind: "apply" }> | null {
  if (node.kind === "apply" && node.assumed !== undefined) return node;
  for (const part of sameContext(node)) {
    const found = assumedCall(part);
    if (found !== null) return found;
  }
  return null;
}

/** How a count breaks an effect: "may fail", "fails", "may give several results"… */
function effectProblems(effect: CheckEffect, count: Count): string[] {
  const problems: string[] = [];
  if (effect === "succeeds" && count.min === 0) {
    problems.push(count.max === 0 ? "fails" : "may fail");
  }
  if ((effect === "succeeds" || effect === "decides") && count.max > 1) {
    problems.push("may give several results");
  }
  if (effect === "fails" && count.max > 0)
    problems.push(count.min > 0 ? "succeeds" : "may succeed");
  return problems;
}

/** What a function's verified count says against its declared effect. */
function effectDiagnostics(lambda: Expression, verified: Verification): Diagnostic[] {
  const { count, declared } = verified;
  const subject = declared.contract === true ? "a function of this type" : "this function";
  const unique = (nodes: readonly Expression[]) => [...new Set(nodes)];
  const found: Diagnostic[] = [];
  // Heap effects hold for any run, finished or not: they happen as it goes.
  const allowed = declared.heap;
  if (allowed !== undefined) {
    for (const effect of heapEffects) {
      const nodes = verified.heap.get(effect);
      if (allowed.includes(effect) || nodes === undefined) continue;
      found.push({
        node: lambda,
        message: `declared ${effectsText({ heap: allowed })}, but ${subject} ${heapProblems[effect]}`,
        culprits: unique(nodes),
        effect: "heap",
      });
    }
  }
  const effect = declared.effect;
  if (count === null || effect === undefined) return found;
  return found.concat(
    effectProblems(effect, count).map((problem): Diagnostic => ({
      node: lambda,
      effect: "count",
      message: countFindingText(declared, problem),
      culprits:
        problem === "may give several results"
          ? unique(verified.several)
          : problem === "may fail" || problem === "fails"
            ? unique(verified.fails)
            : [],
    })),
  );
}

/** Whether no value of a shape is or holds a reference or a function. */
function referenceFree(shape: Shape): boolean {
  if (shape.kind === "any") return false;
  if (shape.reference !== null || shape.functions !== null) return false;
  return (
    shape.tuples.every((items) => items.every(referenceFree)) &&
    (shape.array === null || referenceFree(shape.array))
  );
}

/** What a heap effect on outside state is, in a diagnostic. */
const heapProblems: Record<HeapEffect, string> = {
  reads: "may read state from outside it",
  writes: "may write state outside it",
  allocates: "may allocate state that outlives the call",
};

function joinHeap(
  left: ReadonlyMap<HeapEffect, readonly Expression[]>,
  right: ReadonlyMap<HeapEffect, readonly Expression[]>,
): Map<HeapEffect, readonly Expression[]> {
  const joined = new Map(left);
  for (const [effect, nodes] of right)
    joined.set(effect, [...(joined.get(effect) ?? []), ...nodes]);
  return joined;
}

/** A key part kept short; a longer one is cut to "*", which marks the key as partial. */
function brief(key: string): string {
  return key.length > 120 ? "*" : key;
}

function resolvedCell(store: ReadonlyMap<number, Cell>, id: number): Cell | undefined {
  let cell = store.get(id);
  while (cell?.link != null) cell = store.get(cell.link);
  return cell;
}

function termShape(store: Store, term: Term, walk: Walk = newWalk(), depth = 0): Shape {
  if (depth > TERM_DEPTH || --walk.left < 0) return anyShape;
  switch (term.kind) {
    case "value":
      return term.shape;
    case "tuple":
      return tupleShape(term.items.map((item) => termShape(store, item, walk, depth + 1)));
    case "cell": {
      const cell = resolvedCell(store, term.id);
      if (cell === undefined) return anyShape;
      return cell.term === null ? cell.shape : termShape(store, cell.term, walk, depth + 1);
    }
    default:
      return unreachable(term);
  }
}

/** Whether a term may hide an unknown behind a shape (not counting cells it names). */
function termOpaque(store: Store, term: Term, walk: Walk = newWalk(), depth = 0): boolean {
  if (depth > TERM_DEPTH || --walk.left < 0) return true;
  switch (term.kind) {
    case "value":
      return term.opaque;
    case "tuple":
      return term.items.some((item) => termOpaque(store, item, walk, depth + 1));
    case "cell": {
      const cell = resolvedCell(store, term.id);
      if (cell === undefined) return true;
      if (cell.term !== null) return termOpaque(store, cell.term, walk, depth + 1);
      return cell.binding === "bound" && cell.opaque;
    }
    default:
      return unreachable(term);
  }
}

/** Whether a term is or holds a cell that is not surely bound. */
function hasCells(store: Store, term: Term, walk: Walk = newWalk(), depth = 0): boolean {
  if (depth > TERM_DEPTH || --walk.left < 0) return true;
  switch (term.kind) {
    case "value":
      return false;
    case "tuple":
      return term.items.some((item) => hasCells(store, item, walk, depth + 1));
    case "cell": {
      const cell = resolvedCell(store, term.id);
      if (cell === undefined || cell.binding !== "bound") return true;
      return cell.term !== null && hasCells(store, cell.term, walk, depth + 1);
    }
    default:
      return unreachable(term);
  }
}

function sameTerm(left: Term, right: Term, walk: Walk = newWalk(), depth = 0): boolean {
  if (depth > TERM_DEPTH || --walk.left < 0) return false;
  if (left.kind === "cell" && right.kind === "cell") return left.id === right.id;
  if (left.kind === "tuple" && right.kind === "tuple") {
    return (
      left.items.length === right.items.length &&
      left.items.every((item, index) => sameTerm(item, right.items[index] ?? unit, walk, depth + 1))
    );
  }
  if (left.kind === "value" && right.kind === "value") {
    return (
      left.opaque === right.opaque &&
      shapeKey(left.shape) === shapeKey(right.shape) &&
      left.frame === right.frame &&
      sameNumber(left.number, right.number) &&
      left.literal?.char === right.literal?.char &&
      left.literal?.frame === right.literal?.frame
    );
  }
  return false;
}

/**
 * After paths from one store, what any of them knows of each cell. A cell
 * that both left the same, or linked to the same cell, is kept; otherwise it
 * keeps the join of its shapes, and is unsure when it is bound on one path
 * and free on another, or free on both but constrained or linked differently.
 */
function joinStores(left: Store, right: Store): Store {
  const joined = copyStore(left, joinFacts(left.facts, right.facts));
  for (const [id, cell] of right) {
    const other = left.get(id);
    if (
      other === undefined ||
      other === cell ||
      (other.link !== null && other.link === cell.link)
    ) {
      joined.set(id, cell);
      continue;
    }
    // The same value on both sides, in cells a branch copied but did not
    // change: keep it, number and all, so its facts outlive the branch.
    if (
      other.binding === "bound" &&
      cell.binding === "bound" &&
      other.link === null &&
      cell.link === null &&
      other.term?.kind === "value" &&
      cell.term?.kind === "value" &&
      sameTerm(other.term, cell.term) &&
      other.pending === cell.pending &&
      other.opaque === cell.opaque &&
      other.level === cell.level &&
      shapeKey(other.shape) === shapeKey(cell.shape)
    ) {
      joined.set(id, cell);
      continue;
    }
    const before = resolvedCell(left, id);
    const after = resolvedCell(right, id);
    const beforeBinding = before?.binding ?? "unsure";
    const afterBinding = after?.binding ?? "unsure";
    const differs =
      other.link !== cell.link ||
      before === undefined ||
      after === undefined ||
      shapeKey(before.shape) !== shapeKey(after.shape);
    const same = beforeBinding === afterBinding && !(beforeBinding === "free" && differs);
    const binding = same ? beforeBinding : "unsure";
    const cellTerm: Term = { kind: "cell", id };
    joined.set(id, {
      binding,
      level: cell.level,
      link: null,
      shape: join(termShape(left, cellTerm), termShape(right, cellTerm)),
      term: null,
      pending: (before?.pending ?? false) || (after?.pending ?? false),
      opaque:
        binding === "bound" &&
        (termOpaque(left, cellTerm) ||
          termOpaque(right, cellTerm) ||
          hasCells(left, cellTerm) ||
          hasCells(right, cellTerm)),
    });
  }
  return joined;
}

/** A result's definite failure, to carry over to the result around it. */
function failure(result: Result): { readonly failed?: true } {
  return result.failed === true ? { failed: true } : {};
}

/**
 * How many results a for gives, for k condition successes between the
 * bounds: the first iteration's count times the later ones' to the k - 1,
 * and the one result () when k can be zero.
 */
function iterations(successes: Count, first: Count, later: Count): Count {
  const fewest = Math.max(successes.min, 1);
  const product = (left: number, right: number) => (left === 0 || right === 0 ? 0 : left * right);
  // More successes multiply by later.min, which only lowers the count when it is 0.
  const min =
    later.min === 0 && successes.max > fewest
      ? 0
      : product(first.min, power(later.min, fewest - 1));
  const max =
    later.max === 0
      ? fewest === 1
        ? first.max
        : 0
      : product(first.max, power(later.max, successes.max - 1));
  return successes.min === 0 ? { min: Math.min(min, 1), max: Math.max(max, 1) } : { min, max };
}

/** all's result: a tuple of its body's results, of a fixed length when the count is exact. */
function collected(shape: Shape, count: Count | null): Shape {
  if (count === null || count.max === 0) return tupleShape([]);
  if (count.min === count.max && count.max <= EXACT_TUPLE) {
    return tupleShape(Array.from({ length: count.max }, () => shape));
  }
  return join(arrayShape(shape), count.min === 0 ? tupleShape([]) : none);
}

function atMostOne(count: Count | null): Count | null {
  if (count === null) return null;
  if (count.max === 0) return never;
  return count.min >= 1 ? once : maybe;
}

function reaches(count: Count | null): boolean {
  return count !== null && count.max > 0;
}

/** Counts with null for "no result yet": in a product it absorbs (except against none), in a join it is neutral. */
function timesCount(left: Count | null, right: Count | null): Count | null {
  // left runs first: when it surely has no result, right never runs, even one
  // whose result is not known yet. When left's is not known yet, neither is the whole.
  if (left?.max === 0) return never;
  if (left === null) return null;
  // right has no finished run, but a run where left fails finishes with none.
  if (right === null) return left.min === 0 ? never : null;
  return times(left, right);
}

function plusCount(left: Count | null, right: Count | null): Count | null {
  if (left === null) return right;
  if (right === null) return left;
  return plus(left, right);
}

function joinCount(left: Count | null, right: Count | null): Count | null {
  if (left === null) return right;
  if (right === null) return left;
  return either(left, right);
}

function approximated(approximation: Approximation): Term {
  return approximation.opaque ? opaque(approximation.shape) : known(approximation.shape);
}

/** After a few rounds a growing count is taken to grow without bound. */
function widen(previous: Approximation, next: Approximation): Approximation {
  const before = previous.count;
  const after = next.count;
  const count =
    before === null || after === null
      ? (after ?? before)
      : {
          min: Math.min(before.min, after.min),
          max: after.max > before.max ? Infinity : before.max,
        };
  return { shape: join(previous.shape, next.shape), opaque: previous.opaque || next.opaque, count };
}

function sameApproximation(left: Approximation, right: Approximation): boolean {
  return (
    shapeKey(left.shape) === shapeKey(right.shape) &&
    left.opaque === right.opaque &&
    left.count?.min === right.count?.min &&
    left.count?.max === right.count?.max
  );
}

function countPhrase(count: Count): string {
  const bound = (value: number) => (value === Infinity ? "∞" : String(value));
  return count.min === count.max
    ? `gives ${bound(count.min)} ${count.min === 1 ? "result" : "results"}`
    : `gives ${bound(count.min)} to ${bound(count.max)} results`;
}

function valueWithNumber(shape: Shape, number: Number_, frame: number): Term {
  return { kind: "value", shape, opaque: false, number, frame };
}

function sameNumber(left: Number_ | undefined, right: Number_ | undefined): boolean {
  if (left === undefined || right === undefined) return left === right;
  return left.variable === right.variable && left.offset === right.offset;
}

/** An arithmetic result's number, when it is a constant or a symbol plus a constant. */
function arithmeticNumber(
  operator: "+" | "-" | "*",
  left: Number_ | null,
  right: Number_ | null,
): Number_ | null {
  if (left === null || right === null) return null;
  const leftConstant = left.variable === null;
  const rightConstant = right.variable === null;
  switch (operator) {
    case "+":
      if (rightConstant) return { variable: left.variable, offset: left.offset + right.offset };
      if (leftConstant) return { variable: right.variable, offset: right.offset + left.offset };
      return null;
    case "-":
      if (rightConstant) return { variable: left.variable, offset: left.offset - right.offset };
      return null;
    case "*":
      return leftConstant && rightConstant ? constantNumber(left.offset * right.offset) : null;
  }
}

/** A comparison operator as a fact: `a > b` is `b < a`. */
function comparisonFact(
  operator: "<" | "<=" | ">" | ">=",
  left: Number_ | null,
  right: Number_ | null,
): [Number_ | null, "<" | "<=", Number_ | null] {
  switch (operator) {
    case "<":
      return [left, "<", right];
    case "<=":
      return [left, "<=", right];
    case ">":
      return [right, "<", left];
    case ">=":
      return [right, "<=", left];
  }
}

/** Facts as short text over named symbols; a fact about an unnamed one is left out. */
function factTexts(facts: readonly Comparison[], names: ReadonlyMap<number, string>): string[] {
  const side = ({ variable, offset }: Number_): string | null => {
    if (variable === null) return `${offset}`;
    const name = names.get(variable);
    if (name === undefined) return null;
    return offset === 0n
      ? name
      : `${name} ${offset > 0n ? "+" : "-"} ${offset < 0n ? -offset : offset}`;
  };
  const texts: string[] = [];
  for (const { left, relation, right } of facts) {
    // A bound against zero reads better with the constant on the right.
    const [a, b] =
      left.variable === null && right.variable !== null
        ? [
            { variable: right.variable, offset: 0n },
            { variable: null, offset: left.offset - right.offset },
          ]
        : [left, right];
    const flipped = left.variable === null && right.variable !== null;
    const leftText = side(a);
    const rightText = side(b);
    if (leftText === null || rightText === null) continue;
    const symbol = relation === "!=" ? "≠" : relation === "=" ? "=" : flipped ? "≥" : "≤";
    texts.push(`${leftText} ${symbol} ${rightText}`);
  }
  return [...new Set(texts)];
}

/** The symbols the cells of a path hold, which facts are still worth keeping about. */
function liveSymbols(store: Store): Set<number> {
  const live = new Set<number>();
  const visit = (term: Term, depth: number): void => {
    if (depth > TERM_DEPTH) return;
    if (term.kind === "value" && term.number?.variable != null) live.add(term.number.variable);
    if (term.kind === "tuple") for (const item of term.items) visit(item, depth + 1);
  };
  for (const cell of store.values()) if (cell.term !== null) visit(cell.term, 0);
  return live;
}

/** Whether a known callee is a function term declared <iterates>, which `type` rejects. */
function iterates(callee: Callee): boolean {
  return (
    callee.kind === "closure" &&
    callee.closure.lambda.kind === "lambda" &&
    callee.closure.lambda.declared?.effect === "iterates"
  );
}

/**
 * Whether a function of this shape may be declared <iterates>: an unknown
 * function may be, and so may a known lambda that says so.
 */
function mayIterate(shape: Shape): boolean {
  if (shape.kind === "any") return true;
  const { functions } = shape;
  if (functions === null) return false;
  return functions === "unknown" || functions.some(iterates);
}

/** The shape without the known functions declared <iterates>. */
function withoutIterating(shape: Shape): Shape {
  if (shape.kind === "any" || shape.functions === null || shape.functions === "unknown") {
    return shape;
  }
  const kept = shape.functions.filter((callee) => !iterates(callee));
  return { ...shape, functions: kept.length === 0 ? null : kept };
}
