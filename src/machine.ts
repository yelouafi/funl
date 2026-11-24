import {
  checkedBody,
  freeVariables,
  mentionsReferences,
  unreachable,
  validateScope,
} from "./ast.ts";
import { searchesCondition } from "./runtime.ts";
import type { CheckEffect, Expression, Pattern } from "./ast.ts";
import {
  EARLIER_WORK_WAIT,
  executeOperation,
  expressionMayChoose,
  expressionMayUseReferences,
  mayChoose,
  mayUseReferences,
  runsBeforeFork,
} from "./evaluator.ts";
import type {
  Blocker,
  CallChain,
  RoundChain,
  Environment,
  Lambda,
  OperandChain,
  Operation,
  SearchKind,
  SearchRequest,
  SkolemId,
  Transition,
  Value,
  VariableId,
} from "./runtime.ts";
import {
  captureEnvironment,
  cloneStore,
  createStore,
  dereference,
  formatValue,
  freshVariable,
  answerImporter,
  assignFrame,
  captureHeap,
  handOverHeap,
  rebaseHeap,
  resolveValue,
  refName,
  refreshOuterBindings,
} from "./store.ts";
import type { Store } from "./store.ts";
import type { SourceRange } from "./source.ts";
import { codeSnippet, describeAlternative, describeOperation } from "./describe.ts";
import { isBookkeeping } from "./bookkeeping.ts";
import { ARGUMENT, kindText, newWorld, partName, skolemText } from "./world.state.ts";
import type { Question, WorldHolder } from "./world.state.ts";
import { cellItem, forgetItem } from "./world.cells.ts";
import { ask, assume, questionSkolems, questionText } from "./world.ts";
import { CELLS_PER_KIND, allOver, eachInto, eachOver, roundCondition } from "./each.ts";
import { ROUND_CALLS, eachMayChoose, eachMayUseReferences } from "./each.classes.ts";
import { inDoubt } from "./verify.doubt.ts";
import { cellText, sameCell, splitCell, wholeLine } from "./cells.ts";
import { reachesUnknown } from "./declaration.ts";
import {
  assumedInto,
  pendingIn,
  searchTainted,
  verificationsIn,
  verifiedInto,
} from "./verify.worlds.ts";
import type { Verification } from "./verify.worlds.ts";
import type {
  AbandonCause,
  Branch,
  BranchStatus,
  ChoiceStep,
  SearchEntry,
  SearchState,
  StepEvent,
  Task,
  VerifyLimits,
  WorldRequest,
} from "./machine.state.ts";

export type {
  AbandonCause,
  Branch,
  BranchStatus,
  ChoiceStep,
  SearchEntry,
  SearchState,
  StepEvent,
  Task,
  VerifyLimits,
  WorldRequest,
} from "./machine.state.ts";

export const DEFAULT_VERIFY_LIMITS: VerifyLimits = { steps: 20_000, worlds: 64, assumptions: 32 };

export interface Answer {
  readonly branchId: string;
  readonly value: Value;
  readonly text: string;
}

export interface BranchSnapshot {
  readonly id: string;
  readonly choices: readonly ChoiceStep[];
  readonly status: BranchStatus;
  readonly output: string;
  readonly diagnostic: string | null;
  /** For a world of a verification: its path condition, in the order assumed. */
  readonly assumptions?: readonly string[];
  /** For a pruned world: discharged (no argument takes it) or abandoned (no verdict). */
  readonly dropped?: "discharged" | "abandoned";
  /** For a world a callee's declaration discharged: what of it did, "g's declared range". */
  readonly dischargedBy?: string;
  /** Retained independently of the UI's bounded trace. Children inherit the fork event. */
  readonly lastStep: StepEvent | null;
  readonly lastVisibleStep: StepEvent | null;
  readonly searches?: readonly {
    readonly taskId: number;
    readonly kind: SearchKind;
    readonly source: SourceRange | null;
    readonly frame: string | null;
    /** The step, in the enclosing search, at which this search's result replaced its task. */
    readonly decidedAt: number | null;
    readonly snapshot: MachineSnapshot;
  }[];
  /** The branch's heap: each reference and its current value. */
  readonly references: readonly { readonly name: string; readonly value: string }[];
  readonly bindings: readonly {
    readonly id: number;
    readonly name: string;
    readonly binding: string | null;
    readonly aliasOf: number | null;
    readonly frame: string | null;
    readonly outerId?: number;
  }[];
  readonly work: readonly {
    readonly id: number;
    readonly created: number;
    readonly internal: boolean;
    readonly operation: Operation["kind"];
    readonly description: string;
    readonly waiting: Blocker | null;
    readonly source: SourceRange | null;
    readonly frame: string | null;
    /** The for rounds the work belongs to (Task.rounds), innermost first. */
    readonly rounds: readonly number[];
    /** For a for's result: the rounds whose bodies it waits for. */
    readonly owns: readonly number[];
  }[];
}

export interface MachineSnapshot {
  readonly steps: number;
  readonly branches: readonly BranchSnapshot[];
  readonly nextStep:
    | { readonly kind: "attempt"; readonly branchId: string; readonly taskId: number }
    | { readonly kind: "complete" | "stuck"; readonly branchId: string }
    | null;
}

export interface RunResult {
  readonly status: "complete" | "stuck" | "error" | "limited";
  /** Only the ordered prefix before any unresolved branch is published. */
  readonly answers: readonly Answer[];
  readonly events: readonly StepEvent[];
  readonly snapshot: MachineSnapshot;
}

/**
 * The deepest nesting of searches the machine runs, like a call stack's limit.
 * Each f(x) is a check, a search, so recursion through f(x) nests one per
 * call; the machine walks nested searches recursively, and beyond this depth
 * that would overflow the host's stack.
 */
export const MAX_SEARCH_DEPTH = 200;

/** The error of a run that nests searches past the limit: the machine's, not the program's. */
export const DEPTH_LIMIT_MESSAGE = `Searches nest more than ${MAX_SEARCH_DEPTH} deep, the machine's limit: each f(x), all, one, if and for inside another adds one. Use f[x] for deep recursion.`;

function needsAttempt(task: Task, revision: number): boolean {
  return task.waiting?.revision !== revision;
}

/** Public execution API; each nested search owns the same plain state shape. */
export class Machine {
  private readonly state: SearchState;
  private readonly early: Set<Lambda> | null;

  /**
   * With `verify`, the run also verifies each function with a declared count
   * effect where it makes one (docs/verify.md); the program's own
   * steps and answers are those of an ordinary run.
   */
  constructor(expression: Expression, options: { readonly verify?: VerifyLimits } = {}) {
    validateScope(expression);
    this.early = options.verify === undefined ? null : new Set();
    this.state = createSearch({ kind: "all", body: expression }, undefined, new Map(), {
      frame: null,
      calls: null,
      depth: 0,
      limits: options.verify ?? null,
      calledEarly: this.early,
      references: mentionsReferences(expression),
      matching: false,
    });
  }

  /**
   * Verify mode: the declared function terms the run has called while
   * something they capture, directly or through a function they capture,
   * was still unknown. Nothing is proved of such a function (noteEarlyCall).
   */
  calledEarly(): ReadonlySet<Lambda> {
    return this.early ?? new Set();
  }

  /** Every verification the run has started, in the order the tree holds them. */
  verifications(): readonly Verification[] {
    return verificationsIn(this.state);
  }

  /** Perform one observable transition, including at most one inner transition. */
  step(): StepEvent | null {
    // The program's own search is in no world: nothing is in doubt around it.
    return stepSearch(this.state, PROGRAM_CONTEXT);
  }

  /**
   * The event the next step() would produce, computed on a copy of the state.
   * Execution is deterministic, so this is exactly what will happen next; the
   * copy uses the same cloning as forks, so the real state is untouched.
   */
  peek(): StepEvent | null {
    // The copy shares the machine's reference numbering; restore it after.
    const refs = this.state.branches[0]?.store.refs;
    const next = refs?.next;
    // So does it share the set of early calls: a call only peeked at was not made.
    const early = this.early === null ? null : [...this.early];
    try {
      return stepSearch(cloneSearch(this.state), PROGRAM_CONTEXT);
    } finally {
      if (refs && next !== undefined) refs.next = next;
      if (this.early !== null && early !== null) {
        this.early.clear();
        for (const lambda of early) this.early.add(lambda);
      }
    }
  }

  /** The budget is additional steps for this call; a limited machine can resume. */
  run(maxSteps = 10_000): RunResult {
    if (!Number.isSafeInteger(maxSteps) || maxSteps < 0) {
      throw new Error("The step budget must be a non-negative safe integer.");
    }
    const events: StepEvent[] = [];
    for (let count = 0; count < maxSteps; count++) {
      const event = this.step();
      if (event === null) break;
      events.push(event);
    }
    // Alternatives behind a stuck one are never reached: the run is stuck.
    const status =
      nextBranch(this.state) !== undefined
        ? "limited"
        : this.state.branches.some((branch) => branch.status === "error")
          ? "error"
          : this.state.branches.some(
                (branch) => branch.status === "stuck" || branch.status === "running",
              )
            ? "stuck"
            : "complete";
    return { status, answers: this.answers(), events, snapshot: this.snapshot() };
  }

  answers(): readonly Answer[] {
    return searchAnswers(this.state);
  }

  snapshot(): MachineSnapshot {
    return snapshotSearch(this.state);
  }
}

/** Where a search starts: the work that starts it, and the run's verify mode. */
interface SearchContext {
  readonly frame: string | null;
  readonly calls: CallChain | null;
  readonly depth: number;
  readonly limits: VerifyLimits | null;
  readonly calledEarly: Set<Lambda> | null;
  readonly references: boolean;
  /** Whether the work that starts the search runs a verified function's parameter matches. */
  readonly matching: boolean;
}

function createSearch(
  request: SearchRequest,
  outerStore: Store | undefined,
  outerEnvironment: Environment,
  { frame, calls, depth, limits, calledEarly, references, matching }: SearchContext,
): SearchState {
  const expression = request.body;
  const declaredNames =
    request.kind === "if" || request.kind === "for" || request.kind === "verify"
      ? request.declared
      : request.kind === "each"
        ? // A matched for's round has its own input, a local unknown its body matches.
          [request.item, ...(request.input === undefined ? [] : [request.input.item])]
        : [];
  // A verification starts a world of its own; any other search is in its branch's world.
  const world: WorldHolder | null =
    request.kind === "verify"
      ? { current: newWorld(argumentName(request.lambda.parameter)), readsOpen: false }
      : (outerStore?.world ?? null);
  const store = createStore(outerStore?.refs, world);
  if (outerStore) captureHeap(outerStore, store);
  // A search inside a round of a for checked per item kind is in its case.
  store.round = outerStore?.round ?? null;
  const output = freshVariable(store, "$result", frame);
  const names = freeVariables(expression);
  const captures = new Map(
    [...outerEnvironment].filter(([name]) => names.has(name) && !declaredNames.includes(name)),
  );
  const environment = new Map(
    outerStore ? captureEnvironment(outerStore, store, captures) : new Map<string, number>(),
  );
  const declared = new Map(
    declaredNames.map((name) => [name, freshVariable(store, name, frame).id] as const),
  );
  for (const [name, id] of declared) environment.set(name, id);
  // A verification's body runs inside its own function: a call back to it is recursion.
  const root = {
    source: null,
    frame,
    origin: null,
    calls: request.kind === "verify" ? { call: { lambda: request.lambda }, outer: null } : calls,
    rounds: null,
    operands: null,
  };
  const state: SearchState = {
    kind: request.kind,
    declared,
    branches: [],
    steps: 0,
    nextTaskId: 0,
    nextRound: 0,
    successes: 0,
    taken: 0,
    depth,
    limits,
    calledEarly,
    references,
    obligation:
      request.kind === "verify" ? (checkedBody(request.lambda)?.check.body ?? null) : null,
    matching: request.kind === "verify" || matching,
    eachBase: request.kind === "each" ? request.base : null,
    forkedBranch: null,
    each:
      request.kind === "each"
        ? {
            rounds: request.rounds.map((round) => ({
              ...round,
              cell: round.kind === "int" || round.kind === "char" ? wholeLine : null,
              live: true,
            })),
            start: { request, store: cloneStore(store), output, environment, declared, root },
            ended: null,
            taint: false,
          }
        : null,
  };
  if (state.each !== null) {
    state.branches.push(...state.each.rounds.map((_, index) => roundBranch(state, index)));
    return state;
  }
  state.branches.push({
    id: "root",
    choices: [],
    store,
    output,
    work: [
      // The authors' `u ⇝ at`: the parameter is matched against the skolem
      // argument, which stands for every argument at once.
      ...(request.kind === "verify"
        ? [
            createTask(
              state,
              0,
              {
                kind: "unify",
                left: patternValue(request.lambda.parameter, declared),
                right: { kind: "skolem", id: ARGUMENT, offset: 0n },
              },
              root,
            ),
          ]
        : []),
      createTask(
        state,
        0,
        { kind: "evaluate", expression, environment, destination: output },
        root,
      ),
    ],
    revision: 0,
    status: "running",
    diagnostic: null,
    searches: new Map(),
    lastStep: null,
    lastVisibleStep: null,
    settled: true,
    heapAt: 0,
    successAt: null,
    dropped: null,
    abandonedFor: null,
    dischargedBy: null,
    rigidWaits: [],
    tainted: false,
  });
  return state;
}

/**
 * The branch of one round of an each search (src/each.ts), binding the
 * for's variable to the round's item, a skolem of exactly its kind (and,
 * for an integer or a character, lying in its cell), and running the body.
 * Rounds are not alternatives of a choice: each says what the body does
 * on every item of its kind and cell, and runs on its own, as worlds do.
 */
function roundBranch(state: SearchState, index: number): Branch {
  if (state.each === null) throw new Error("A round belongs to an each search.");
  const { rounds, start } = state.each;
  const round = rounds[index];
  const item = start.declared.get(start.request.item);
  if (round === undefined || item === undefined) {
    throw new Error("An each search declares its item, and runs its rounds.");
  }
  const own = cloneStore(start.store);
  // A round starts with no case of its own (Store.round).
  own.round = new Map(start.store.round ?? []);
  const name = partName(start.request.item) ?? "item";
  const where =
    round.cell === null || round.cell === wholeLine ? "" : `, in ${cellText(round.cell)}`;
  return {
    id: `root.${index}`,
    choices: [
      {
        step: 0,
        forkSource: null,
        alternative: index,
        count: rounds.length,
        label: `${name}: ${kindText[round.kind]}${where}`,
        source: null,
        within: null,
      },
    ],
    store: own,
    output: start.output,
    work: [
      createTask(
        state,
        0,
        {
          kind: "unify",
          left: { kind: "variable", id: item },
          right: { kind: "skolem", id: round.item, offset: 0n },
        },
        start.root,
      ),
      createTask(
        state,
        0,
        {
          kind: "evaluate",
          expression: start.request.body,
          environment: start.environment,
          destination: start.output,
        },
        start.root,
      ),
    ],
    revision: 0,
    status: "running",
    diagnostic: null,
    searches: new Map(),
    lastStep: null,
    lastVisibleStep: null,
    settled: true,
    heapAt: 0,
    successAt: null,
    dropped: null,
    abandonedFor: null,
    dischargedBy: null,
    rigidWaits: [],
    tainted: false,
  };
}

/**
 * Proviso 2 of what "proved" claims (docs/verify.md). A verification
 * reads its function's captures as rigid proxies, refreshed as the program
 * binds them: what depends on a capture waits for its value, so a world
 * speaks of the function as the program finally binds its captures. A call
 * the program's own run makes is such a run only if the captures already
 * have those values. Where one is still unknown, the call differs: it may
 * bind the unknown itself, as a world cannot, and differently in each of its
 * alternatives (`g(u: int)<succeeds> := (1, c)` and a caller matching
 * its result against `(1, 2) | (1, 3)`: one result in every world, two in
 * the run that binds c). So a declared function the run calls while it
 * reaches an unknown through what it captures is recorded, and nothing is
 * proved of it (src/verify.ts).
 *
 * Why calls are enough, and no capture needs to be bound when the closure is
 * made (a recursive function is not, nor is the first of two mutually
 * recursive ones). Every run of the function in the program is a call of a
 * closure of it, and each such call is a step here, in a store outside any
 * verification: at top level, in a search, or inlined from another
 * function's body. If at that step the closure reaches no unknown
 * (reachesUnknown: through tuples and through what the functions it
 * captures capture, so a callee's captures count), then all its body can
 * read from outside is known values, which nothing binds again: they are
 * the final ones, those every world saw once refreshed. A caller that
 * reaches the function is recorded for its own call, by the same test.
 * The test is conservative: a call inside a search, where the unknown is
 * rigid and the call could only wait for it, is recorded too.
 */
function noteEarlyCall(
  state: SearchState,
  store: Store,
  operation: Operation,
  transition: Transition,
): void {
  if (state.calledEarly === null || store.world !== null) return;
  if (operation.kind !== "apply" || transition.kind !== "progress") return;
  const callee = dereference(store, operation.callee);
  if (callee.kind !== "closure" || callee.lambda?.declared?.effect === undefined) return;
  if (reachesUnknown(store, callee)) state.calledEarly.add(callee.lambda);
}

/** A parameter pattern as a value over the variables a verify search declared for its names. */
function patternValue(pattern: Pattern, declared: ReadonlyMap<string, VariableId>): Value {
  if (pattern.kind === "tuple") {
    return { kind: "tuple", items: pattern.items.map((item) => patternValue(item, declared)) };
  }
  const id = declared.get(pattern.name);
  if (id === undefined) throw new Error(`A verify declares its parameter ${pattern.name}.`);
  return { kind: "variable", id };
}

/** How a verification names its argument: the parameter `x'` of `(x: int)` is x; unnamed, `argument`. */
function argumentName(pattern: Pattern): string {
  return (pattern.kind === "name" ? partName(pattern.name) : null) ?? "argument";
}

/** Refresh information only from the immediate parent. A stuck branch becomes
 * runnable only when a captured cell actually acquires a binding. */
function refreshSearch(state: SearchState, outerStore: Store): void {
  for (const branch of state.branches) {
    if (isFinished(branch)) continue;
    if (!refreshOuterBindings(outerStore, branch.store)) continue;
    branch.revision++;
    if (branch.status === "stuck") {
      branch.status = "running";
      branch.diagnostic = null;
    }
  }
}

/**
 * Whether a step makes a choice in a run's sense: a fork, or a call taken
 * by declaration (or a call to an unknown type) that decides, standing for
 * a body that may fork.
 */
function choosesInRun(current: Task, transition: Transition): boolean {
  if (transition.kind === "fork") return true;
  if (transition.kind === "blocked") return false;
  const { operation } = current;
  if (operation.kind === "type-call") return true;
  return operation.kind === "opaque" && expressionMayChoose(operation.call.lambda.body);
}

/**
 * Whether a step that goes on is one a run's effect order might have held
 * where verify does not (Branch.tainted): a call taken by declaration that
 * decides while earlier work may use references, where a run's body that
 * may use them waits its turn. Rule D does not see it: the call's own
 * decision is not in doubt of itself, and the earlier work need not be an
 * approximation (`h[0]` beside `g[x]`). A search that starts while an
 * approximation is pending is a step rule D marks.
 */
function firesPastOwnApproximation(
  state: SearchState,
  branch: Branch,
  current: Task,
  transition: Transition,
  effectAllowed: boolean,
): boolean {
  if (!state.references || branch.store.world === null || transition.kind === "blocked") {
    return false;
  }
  const { operation } = current;
  return (
    operation.kind === "opaque" &&
    !effectAllowed &&
    expressionMayUseReferences(operation.call.lambda.body)
  );
}

/**
 * Whether waiting work holds later reference operations back (the effect
 * gate): by its operation, but a for checked per item kind that ended
 * stuck for good by what it left (eachMayUseReferences). One whose answer
 * is doubtful lets work through, and counts as unresolved instead
 * (liveApproximation in src/verify.doubt.ts).
 */
function holdsReferences(branch: Branch, task: Task): boolean {
  const answer = eachMayUseReferences(branch, task);
  return answer === null ? mayUseReferences(branch.store, task.operation) : answer === "yes";
}

/**
 * Whether new work stands at its place for the same computation as the
 * approximation that made it (Task.attempted): a call taken by declaration
 * that becomes another step of it or its range's assume, a call that
 * becomes a late one, an ascription that becomes its skolemised step.
 */
function replacesApproximation(previous: Operation, next: Operation): boolean {
  const approximation = (operation: Operation): boolean =>
    operation.kind === "opaque" ||
    operation.kind === "assume" ||
    operation.kind === "type-call" ||
    (operation.kind === "apply" && operation.late === true);
  const ascription =
    previous.kind === "evaluate" &&
    (previous.expression.kind === "ofType" || previous.expression.kind === "ascription");
  // A call becoming late is held at its place; one taken by declaration
  // emits its matches before its opaque step, which is not reached yet.
  const late = previous.kind === "apply" && next.kind === "apply" && next.late === true;
  return late || ((approximation(previous) || ascription) && approximation(next));
}

/**
 * What a step inside a search reads of the branches around it, up to its
 * world. Outside any verification, PROGRAM_CONTEXT: nothing.
 */
interface StepContext {
  /**
   * Rule D (src/verify.doubt.ts): a branch around this search has one of
   * verify's own approximations reached and unresolved, so whatever
   * changes in this search is in doubt too.
   */
  readonly doubt: boolean;
}

const PROGRAM_CONTEXT: StepContext = { doubt: false };

/** Whether a task runs, or is to start, a verification. */
function isVerification(task: Task): boolean {
  return task.operation.kind === "verify";
}

/** The branch of a search whose last step made a choice in a run's sense, read after the step. */
function forkedIn(search: SearchState): string | null {
  return search.forkedBranch;
}

function roundNumbers(chain: RoundChain | null): number[] {
  return chain === null ? [] : [chain.round, ...roundNumbers(chain.outer)];
}

function innermostMessage(event: StepEvent): string {
  let inner = event;
  while (inner.searchEvent) inner = inner.searchEvent;
  return inner.message;
}

/** Failed, broken and pruned branches never run or change again. */
function isFinished(branch: Branch): boolean {
  return branch.status === "failed" || branch.status === "error" || branch.status === "pruned";
}

/**
 * `world` moves the copies to another world's holder, for a branch copied
 * into a new world; without it they stay in the world they are in.
 */
function cloneSearches(branch: Branch, world: WorldHolder | null = null): Branch["searches"] {
  return new Map(
    [...branch.searches].map(([id, search]) => [
      id,
      {
        request: search.request,
        source: search.source,
        frame: search.frame,
        state: cloneSearch(search.state, world),
        decidedAt: search.decidedAt,
        items: [...search.items],
        inputs: [...search.inputs],
        rounds: [...search.rounds],
        ready: search.ready,
      },
    ]),
  );
}

function cloneSearch(state: SearchState, world: WorldHolder | null = null): SearchState {
  return {
    kind: state.kind,
    declared: state.declared,
    steps: state.steps,
    nextTaskId: state.nextTaskId,
    nextRound: state.nextRound,
    successes: state.successes,
    taken: state.taken,
    depth: state.depth,
    limits: state.limits,
    calledEarly: state.calledEarly,
    references: state.references,
    obligation: state.obligation,
    matching: state.matching,
    eachBase: state.eachBase,
    forkedBranch: state.forkedBranch,
    each:
      state.each === null
        ? null
        : {
            rounds: state.each.rounds.map((round) => ({ ...round })),
            start: { ...state.each.start, store: cloneStore(state.each.start.store, world) },
            ended: state.each.ended,
            taint: state.each.taint,
          },
    branches: state.branches.map((branch) => {
      const holder = ownWorld(state, branch) ?? world;
      return {
        ...branch,
        store: cloneStore(branch.store, holder),
        work: branch.work.map((task) => ({ ...task })),
        searches: cloneSearches(branch, holder),
      };
    }),
  };
}

/**
 * A new holder for a copy of a verify search's branch: each such branch is
 * a world, so a copy must not share what the original goes on to assume.
 * Null for a branch of any other search, which stays in its world.
 */
function ownWorld(state: SearchState, branch: Branch): WorldHolder | null {
  if (state.kind !== "verify" || branch.store.world === null) return null;
  return { current: branch.store.world.current, readsOpen: branch.store.world.readsOpen };
}

function outerBindingInfo(store: Store, id: number): { readonly outerId?: number } {
  const outerId = store.outerVariables.get(id);
  return outerId === undefined ? {} : { outerId };
}

function stepSearch(state: SearchState, context: StepContext): StepEvent | null {
  const branch = nextBranch(state);
  if (branch === undefined) return null;
  const event = stepBranch(state, branch, context);
  if (branch.status === "succeeded" && branch.settled) branch.successAt = ++state.successes;
  return event;
}

/**
 * Alternatives share one heap in turn, as VC's store rules thread it (Appendix
 * F): an alternative runs on the heap of the latest earlier one that
 * succeeded, and a failed alternative's writes are dropped with its branch.
 * Every search but verify's steps only its first unfinished alternative
 * (nextBranch), so the alternatives before the one that steps have finished,
 * and its references need not wait for them. Worlds are not alternatives.
 */
function earlierResolved(state: SearchState, branch: Branch): boolean {
  for (const other of state.branches) {
    if (other === branch) return true;
    if (other.status === "running" || other.status === "stuck") return false;
  }
  return true;
}

/**
 * When its turn comes, a branch takes the heap of the nearest earlier
 * alternative that succeeded in its own turn, if that happened after this
 * branch's heap was set; otherwise the heap it was forked with is current. A
 * branch that succeeded without its turn never touched the heap and would pass
 * on what it received, so it is skipped. Taking the heap once, when needed,
 * keeps a run of successes from recopying the heap of every later branch.
 */
function takeTurn(state: SearchState, branch: Branch): void {
  for (let index = state.branches.indexOf(branch) - 1; index >= 0; index--) {
    const earlier = state.branches[index];
    if (earlier?.status !== "succeeded" || earlier.successAt === null) continue;
    if (earlier.successAt > branch.heapAt) {
      handOverHeap(earlier.store, branch.store);
      rebaseSearches(branch);
    }
    break;
  }
  branch.settled = true;
  branch.heapAt = state.successes;
}

/**
 * Searches a branch started before its fork captured the old heap. Each takes
 * the new one, with its own writes on top: they belong to this branch's copy
 * of the search, so they come after the earlier alternatives' writes.
 */
function rebaseSearches(branch: Branch): void {
  for (const search of branch.searches.values()) {
    if (search.decidedAt !== null) continue;
    for (const child of search.state.branches) {
      if (isFinished(child)) continue;
      rebaseHeap(branch.store, child.store);
      rebaseSearches(child);
    }
  }
}

/**
 * After a for's body, its condition's remaining alternatives continue on the
 * heap the body left. The for steps only its first open alternative, and not
 * between taking a success and this point, so each remaining alternative is
 * an unstepped copy of the computation that led to that success: whatever it
 * wrote is in that success's history, already committed and perhaps changed
 * by the body since, so none of it is kept. Searches it started keep their own
 * writes, which are still pending. The alternatives count as having the heap
 * already, so their turn does not hand them the heap of the success before
 * the body.
 */
function resumeAfterBody(state: SearchState, outerStore: Store): void {
  for (const branch of state.branches.slice(state.taken)) {
    if (isFinished(branch)) continue;
    branch.store.written.clear();
    rebaseHeap(outerStore, branch.store);
    rebaseSearches(branch);
    branch.heapAt = state.successes;
    // Work waiting on the old heap tries again on the new one.
    branch.revision++;
    if (branch.status === "stuck") {
      branch.status = "running";
      branch.diagnostic = null;
    }
  }
}

/**
 * `ending`: a step that ends the branch may go on although a verification
 * here could still step (see `endingHeld`); set once every one is blocked.
 */
function stepBranch(
  state: SearchState,
  branch: Branch,
  context: StepContext,
  ending = false,
): StepEvent {
  const branchIndex = state.branches.indexOf(branch);
  // A branch takes the heap when it first steps after the alternatives
  // before it. Worlds are separate hypothetical calls, not alternatives in
  // turn: none hands its heap on. A program that mentions no reference has
  // no heap to hand on (the purity gate), and no work waits for earlier
  // work's references (effectAllowed below).
  const ownTurn =
    !state.references ||
    state.kind === "verify" ||
    state.kind === "each" ||
    earlierResolved(state, branch);
  if (ownTurn && !branch.settled) takeTurn(state, branch);

  if (branch.work.length === 0) {
    // A result is a change: one reached while work around is in doubt is too (rule D).
    branch.tainted ||= context.doubt;
    branch.status = "succeeded";
    return recordEvent(state, branch, {
      kind: "succeeded",
      operation: null,
      resumed: false,
      message: `Branch succeeds with ${formatValue(branch.store, branch.output)}.`,
    });
  }

  // Inner searches never bind cells of the enclosing branch, and refreshed rigid
  // proxies are synchronized before this point, so only this step's work is reported.
  const unboundBefore = unboundCells(branch.store);
  let choiceAllowed = true;
  // Only actual heap operations wait for the turn; work that merely might use
  // references, such as starting a search, runs as it would without it.
  let effectAllowed = true;
  // Waiting work keeps later choices and reference operations in program order.
  const passWaiting = (task: Task): void => {
    const operation = task.operation;
    choiceAllowed =
      choiceAllowed && !mayChoose(operation, branch.store) && !eachMayChoose(branch, task);
    effectAllowed = effectAllowed && !(state.references && holdsReferences(branch, task));
  };
  // A verification runs once nothing else here can step (deferred), so
  // that what its function captures is bound as far as this branch binds
  // it (proviso 2 of docs/verify.md). Verifications neither choose nor use
  // references, so trying them last moves no gate.
  // Only a run that verifies has verification work.
  const order =
    state.limits !== null && branch.work.some(isVerification)
      ? [...branch.work.entries()].sort(
          ([, left], [, right]) => Number(isVerification(left)) - Number(isVerification(right)),
        )
      : branch.work.entries();
  // A step that would end the branch (a failure, an error) while a
  // verification here can still step waits for it first: the branch binds
  // nothing more, and the verification would not run otherwise.
  let endingHeld = false;
  for (const [index, current] of order) {
    const previousWait = current.waiting;
    if (!needsAttempt(current, branch.revision)) {
      passWaiting(current);
      continue;
    }

    // Reached: the run's real work stands here from now on (Task.attempted).
    current.attempted = true;
    // Rule D (src/verify.doubt.ts): taken before the step, and marked only
    // where it changes something.
    const doubtful =
      branch.store.world !== null && (context.doubt || inDoubt(branch, current, state.references));
    /** Rule D's mark, at a step that changes something. */
    const changes = (): void => {
      branch.tainted ||= doubtful;
    };
    const internal = isBookkeeping(branch.store, current.operation);
    const entry = branch.searches.get(current.id);
    let committed = false;
    let selectsBody = false;
    let decidedSearch: { decidedAt: number | null } | undefined;
    const firstNewCell = branch.store.nextId;
    let transition = executeOperation(branch.store, current.operation, {
      choiceAllowed,
      effectAllowed,
      verify: state.limits === null ? false : (state.limits.only ?? true),
      ...(branch.store.world === null
        ? {}
        : {
            inside: {
              calls: current.calls,
              domainPending: domainPending(branch, index, current.operation),
              matching: state.matching,
              unfoldRecursion: state.limits?.unfoldRecursion === true,
            },
          }),
      unfinishedRound: unfinishedRound(branch, current),
      operandsPending: () => operandsPending(branch, current),
    });
    noteEarlyCall(state, branch.store, current.operation, transition);
    if (choosesInRun(current, transition)) {
      // A choice that fires while some of verify's own approximations in
      // the branch is unresolved: a run's choice gate might have held it,
      // and what it binds may then resolve the approximation (Branch.tainted).
      // Rule D marks the same step once the approximation is reached; this
      // mark, older, counts one not reached yet too, and is kept: a test
      // (review I1's program) reads differently without it and the
      // failure mark below.
      state.forkedBranch = branch.id;
      if (pendingIn(branch, current)) branch.tainted = true;
    }
    if (firesPastOwnApproximation(state, branch, current, transition, effectAllowed)) {
      // A run's effect order might have held this step (Branch.tainted).
      branch.tainted = true;
    }
    if (
      transition.kind === "collect" &&
      (entry === undefined || !entry.ready) &&
      !effectAllowed &&
      mayUseReferences(branch.store, current.operation)
    ) {
      // A search starts from this branch's heap, so it must not start early
      // either, and a for's next alternatives must see its last body's writes.
      transition = {
        kind: "blocked",
        blocker: {
          reason: "effect-order",
          message: `${transition.search.kind} ${EARLIER_WORK_WAIT}`,
          variables: [],
        },
      };
    }
    if (transition.kind === "collect" && !entry && state.depth >= MAX_SEARCH_DEPTH) {
      // Not a failure of the program: the machine cannot go deeper. Inside a
      // verification it is not a broken check either, so it proves nothing.
      const message = DEPTH_LIMIT_MESSAGE;
      transition =
        current.operation.kind === "verify"
          ? // The program is not at fault for what only verifying it would start.
            {
              kind: "progress",
              operations: [],
              message: "Searches nest too deep here to verify this function.",
            }
          : branch.store.world === null
            ? { kind: "error", message }
            : { kind: "unmodelled", message };
    }
    if (transition.kind === "collect" && entry === undefined) {
      // Inside a verification, a for over a tuple of unknown length is
      // checked once per item kind (src/each.ts).
      transition =
        eachOver(branch.store, current.operation, transition, state.references) ??
        allOver(branch.store, current.operation, state.references) ??
        transition;
    } else if (transition.kind === "collect" && entry?.request.kind === "each") {
      transition = { ...transition, search: entry.request };
    }
    if (
      transition.kind === "collect" &&
      entry?.request.kind === "each" &&
      entry.request.chooses &&
      !choiceAllowed
    ) {
      // Its rounds fork where a run's rounds would fork this branch: as a
      // choice, the search waits while earlier work may still choose.
      transition = {
        kind: "blocked",
        blocker: {
          reason: "search",
          variables: [],
          message:
            "for waits as a choice does: its body may choose, and an earlier computation may still introduce a choice.",
        },
      };
    }
    if (transition.kind === "collect") {
      if (!entry) {
        branch.searches.set(current.id, {
          request: transition.search,
          source: current.source,
          frame: current.frame,
          decidedAt: null,
          state: createSearch(transition.search, branch.store, transition.environment, {
            frame: current.frame,
            calls: current.calls,
            depth: state.depth + 1,
            limits: state.limits,
            calledEarly: state.calledEarly,
            references: state.references,
            // The matches end where the function's own check begins.
            matching:
              state.matching &&
              !(transition.search.kind === "check" && transition.search.body === state.obligation),
          }),
          items: [],
          inputs: [],
          rounds: [],
          ready: true,
        });
        changes();
        branch.revision++;
        return recordEvent(state, branch, {
          kind: "progress",
          operation: "evaluate",
          resumed: false,
          message: startMessage(transition.search),
          source: current.source,
          taskId: current.id,
          bodyStart: current.opensBody,
          frame: current.frame,
        });
      }
      const search = entry.state;
      if (!entry.ready) {
        resumeAfterBody(search, branch.store);
        entry.ready = true;
      }
      // Advance only one child transition. A divergent search must remain
      // interruptible, including when nested under several all boundaries.
      refreshSearch(search, branch.store);
      if (search.kind === "verify") enforceLimits(search);
      // A broken search can give no result, so the rest of it is not run.
      search.forkedBranch = null;
      // What this branch has in doubt is in doubt inside the search too,
      // but for a verification, whose worlds start a world of their own.
      // A verification starts a world of its own, with no doubt around it.
      const inner: StepContext = { doubt: search.kind !== "verify" && doubtful };
      const event = brokenBranch(search) === undefined ? stepSearch(search, inner) : null;
      const forked = entry.request.kind === "each" ? forkedIn(search) : null;
      if (forked !== null) {
        // A round's choice, or one of a for of its own, is a choice of the
        // for's own branch in a run: the for's enclosing search hears of
        // it (SearchState.forkedBranch). Where work around the for is in
        // doubt, the round's step was marked by rule D (`inner.doubt`), and
        // the for passes that on unless no item lies in its cell
        // (EachState.taint).
        state.forkedBranch = branch.id;
      }
      if (event) {
        current.waiting = null;
        branch.revision++;
        return requestOfWorld(state, branch, event.world, changes, {
          kind: "search",
          operation: current.operation.kind,
          resumed: previousWait !== null || event.resumed,
          // Name only this search and the innermost step: deep recursion
          // through f(x) nests a check per call, and a prefix per level
          // would grow each message with the depth.
          message: `${search.kind} · ${event.branchId}: ${innermostMessage(event)}`,
          source: event.source,
          taskId: current.id,
          bodyStart: current.opensBody,
          frame: current.frame,
          internal: event.internal,
          searchEvent: event,
          searchKind: search.kind,
        });
      }
      const request = transition.search;
      const { environment, destination } = transition;
      const broken = brokenBranch(search);
      if (broken !== undefined && request.kind === "assume") {
        // Whether the callee's real result would break the check is not known.
        transition = {
          kind: "unmodelled",
          message: `Verify does not model a declared range that breaks a check on an unknown result (${broken.diagnostic ?? "an error"}).`,
        };
      } else if (broken !== undefined) {
        // The innermost error says what broke; the searches around it pass it on.
        transition = {
          kind: "error",
          message: broken.diagnostic ?? "An inner branch has an error.",
        };
      } else {
        switch (request.kind) {
          case "if":
            transition = decideInto(search, branch.store, request, environment, destination);
            break;
          case "for":
            transition = iterateInto(entry, branch.store, request, destination, {
              environment,
              frame: current.frame,
              expression: forExpression(current.operation),
              round: state.nextRound++,
            });
            if (
              transition.kind === "progress" &&
              search.branches.slice(0, search.taken).some((consumed) => consumed.tainted)
            ) {
              // A delivered success hands this branch what led to it: the
              // success and the alternatives that failed before it. Its
              // body may fail at once, and the for never asks again, so
              // this cannot wait for the search to end (Branch.tainted).
              branch.tainted = true;
            }
            break;
          case "one":
            transition = commitInto(search, branch.store, destination);
            break;
          case "all":
            transition = collectInto(search, branch.store, destination);
            break;
          case "check":
            transition = checkInto(
              search,
              branch.store,
              request,
              destination,
              state.kind === "verify" && request.body === state.obligation,
            );
            break;
          case "verify":
            transition = verifiedInto(search);
            break;
          case "assume":
            transition = assumedInto(search, branch.store, request, destination);
            break;
          case "each":
            transition = eachInto(search, branch.store, request, destination);
            break;
          default:
            unreachable(request);
        }
      }
      // A search that ends (gives its result, fails, or discharges) on a
      // branch that ended with one of verify's own approximations unresolved
      // passes that on (Branch.tainted). One that waits passes nothing yet:
      // its task is unresolved work itself (pendingIn); nor does a for's
      // condition giving one success of several, whose other alternatives
      // may still resolve. A for checked per item kind says which of its
      // rounds count (EachState.taint: none of a cell no item lies in).
      const ends =
        transition.kind === "failure" ||
        transition.kind === "discharge" ||
        transition.kind === "error" ||
        (transition.kind === "progress" &&
          !transition.operations.some((operation) => operation.kind === "for-next"));
      if (
        request.kind !== "verify" &&
        ends &&
        (request.kind === "each" ? search.each?.taint === true : searchTainted(search))
      ) {
        branch.tainted = true;
      }
      if (
        transition.kind === "error" &&
        state.kind === "verify" &&
        request.kind === "check" &&
        request.body === state.obligation &&
        branch.work.some((other) => other !== current)
      ) {
        // The function's own check has ended, with a wrong count or a broken
        // check inside, while a parameter's match is not done. Whether this
        // is a call is the match's to say, and the program may still bind
        // what the match waits on (a type defined after the function): so
        // the error waits for the matches. Where they never finish, the
        // world stays stuck in them, and only results that wait on them
        // are read from it (heldEnding in src/verify.ts).
        transition = {
          kind: "blocked",
          blocker: {
            reason: "search",
            variables: [],
            message: "The check has ended, and waits for the parameter's matches.",
          },
        };
      }
      // A for is decided once its condition has no more successes to give.
      if (
        transition.kind === "progress" &&
        !transition.operations.some((operation) => operation.kind === "for-next")
      ) {
        decidedSearch = entry;
      }
      committed =
        request.kind !== "all" &&
        request.kind !== "check" &&
        request.kind !== "verify" &&
        request.kind !== "assume" &&
        transition.kind === "progress";
      selectsBody = committed && searchesCondition(request.kind);
    }
    assignFrame(branch.store, firstNewCell, current.frame);
    if (
      transition.kind === "assume" ||
      transition.kind === "unmodelled" ||
      transition.kind === "discharge"
    ) {
      // The task is left as it was: it runs again once its world has split.
      const request: WorldRequest =
        transition.kind === "assume"
          ? { kind: "assume", question: transition.question }
          : transition.kind === "unmodelled"
            ? { kind: "abandon", reason: transition.message }
            : {
                kind: "discharge",
                reason: transition.message,
                ...(transition.declaration === undefined
                  ? {}
                  : { declaration: transition.declaration }),
              };
      return requestOfWorld(state, branch, request, changes, {
        kind: "assume",
        operation: current.operation.kind,
        resumed: previousWait !== null,
        message: requestMessage(branch, request),
        source: current.source,
        taskId: current.id,
        bodyStart: current.opensBody,
        frame: current.frame,
      });
    }
    if (transition.kind === "blocked") {
      current.waiting = { revision: branch.revision, blocker: transition.blocker };
      if (transition.blocker.reason === "rigid") {
        // Kept past the wait: a branch that goes on to fail or break a check
        // did so with this binding held back (Branch.rigidWaits).
        branch.rigidWaits = [...new Set([...branch.rigidWaits, ...transition.blocker.variables])];
      }
      if (previousWait === null) {
        return recordEvent(state, branch, {
          kind: "suspend",
          operation: current.operation.kind,
          resumed: false,
          message: transition.blocker.message,
          source: current.source,
          taskId: current.id,
          bodyStart: current.opensBody,
          frame: current.frame,
        });
      }
      passWaiting(current);
      continue;
    }

    if (
      (transition.kind === "failure" || transition.kind === "error") &&
      !ending &&
      state.limits !== null &&
      branch.store.world === null &&
      !isVerification(current) &&
      branch.work.some(isVerification)
    ) {
      // Ends the branch: the verifications here run first (`order`).
      endingHeld = true;
      continue;
    }

    if (transition.kind === "failure") {
      // Failing while some of verify's own approximations is reached and
      // unresolved says nothing: in a run that work goes on, and the
      // failure may never come (rule D, WorldOutcome.unresolved).
      changes();
      branch.status = "failed";
      branch.diagnostic = transition.message;
      return recordEvent(state, branch, {
        kind: "failed",
        operation: current.operation.kind,
        resumed: previousWait !== null,
        message: transition.message,
        source: current.source,
        taskId: current.id,
        bodyStart: current.opensBody,
        frame: current.frame,
      });
    }

    if (transition.kind === "error") {
      changes();
      branch.status = "error";
      branch.diagnostic = transition.message;
      return recordEvent(state, branch, {
        kind: "error",
        operation: current.operation.kind,
        resumed: previousWait !== null,
        message: transition.message,
        source: current.source,
        taskId: current.id,
        bodyStart: current.opensBody,
        frame: current.frame,
      });
    }

    if (transition.kind === "fork") {
      const doomed = failureAhead(branch, index, transition.alternatives);
      if (doomed) {
        changes();
        branch.status = "failed";
        branch.diagnostic = doomed.message;
        return recordEvent(state, branch, {
          kind: "failed",
          operation: current.operation.kind,
          resumed: previousWait !== null,
          message: `Fork skipped: a later check fails in every alternative. ${doomed.message}`,
          source: doomed.source,
          taskId: current.id,
          bodyStart: current.opensBody,
          frame: current.frame,
        });
      }
      // Before the copies are made: each alternative keeps the mark.
      changes();
      const event = recordEvent(state, branch, {
        kind: "fork",
        operation: current.operation.kind,
        resumed: previousWait !== null,
        message: `Fork into ${transition.alternatives
          .map((alternative) => describeAlternative(branch.store, alternative).label)
          .join(" | ")}.`,
        source: current.source,
        taskId: current.id,
        bodyStart: current.opensBody,
        frame: current.frame,
      });
      const children = transition.alternatives.map((alternative, position): Branch => {
        // A choice in a parameter's match makes each alternative a world of its own.
        const world = ownWorld(state, branch);
        return {
          id: `${branch.id}.${position}`,
          choices: [
            ...branch.choices,
            {
              step: event.step,
              forkSource: current.source,
              alternative: position,
              count: transition.alternatives.length,
              within: current.origin,
              ...describeAlternative(branch.store, alternative),
            },
          ],
          store: cloneStore(branch.store, world),
          searches: cloneSearches(branch, world),
          output: branch.output,
          work: [
            ...branch.work.slice(0, index).map((pending) => ({ ...pending })),
            // The fork event is already recorded, so it carries the current step number.
            ...alternative.map((operation) =>
              createTask(state, event.step, operation, { ...current, origin: event.step }),
            ),
            ...branch.work.slice(index + 1).map((pending) => ({ ...pending })),
          ],
          // Every child must reconsider inherited suspension, including choice barriers.
          revision: branch.revision + 1,
          status: "running",
          diagnostic: null,
          lastStep: event,
          lastVisibleStep: event,
          // Only the first alternative may already have the heap's turn.
          settled: state.kind === "verify" || (position === 0 && branch.settled),
          heapAt: branch.heapAt,
          successAt: null,
          dropped: null,
          abandonedFor: null,
          dischargedBy: null,
          rigidWaits: branch.rigidWaits,
          tainted: branch.tainted,
        };
      });
      state.branches.splice(branchIndex, 1, ...children);
      return event;
    }

    changes();
    branch.work.splice(
      index,
      1,
      // Recorded just below, as the next step.
      ...transition.operations.map((operation) => {
        const task = createTask(
          state,
          state.steps + 1,
          operation,
          current,
          selectsBody && operation.kind === "evaluate",
        );
        // A for's continuation is the same for, still running its search,
        // and reached as it was.
        if (operation.kind === "for-next") return { ...task, id: current.id, attempted: true };
        // So is an approximation that becomes another at its place.
        return replacesApproximation(current.operation, operation)
          ? { ...task, attempted: true }
          : task;
      }),
    );
    branch.revision++;
    const event = recordEvent(state, branch, {
      kind: committed ? "commit" : "progress",
      operation: current.operation.kind,
      resumed: previousWait !== null,
      message: transition.message,
      source: current.source,
      taskId: current.id,
      bodyStart: current.opensBody,
      frame: current.frame,
      internal,
      unboundBefore,
    });
    if (decidedSearch) decidedSearch.decidedAt = event.step;
    return event;
  }

  // Every verification here is blocked: the step that ends the branch goes on.
  if (endingHeld) return stepBranch(state, branch, context, true);

  // A verification is hypothetical, and holds nothing of the program back:
  // one that cannot end, a world of it waiting on what the program never
  // supplies, leaves its branch as an ordinary run would.
  if (branch.work.every((task) => task.operation.kind === "verify")) {
    branch.tainted ||= context.doubt;
    branch.status = "succeeded";
    return recordEvent(state, branch, {
      kind: "succeeded",
      operation: null,
      resumed: false,
      message: `Branch succeeds with ${formatValue(branch.store, branch.output)}.`,
    });
  }
  branch.status = "stuck";
  const broken = brokenCheckIn(branch);
  branch.diagnostic =
    broken === null
      ? "No runnable work remains; required computations are still blocked."
      : `No runnable work remains: ${broken}`;
  return recordEvent(state, branch, {
    kind: "stuck",
    operation: null,
    resumed: false,
    message: branch.diagnostic,
  });
}

/**
 * The first check under a stuck branch whose count is wrong, by its
 * message: a broken check is stuck for good, and is the reason worth naming
 * in the branch's own (searches that wait on it are blocked only because of it).
 */
function brokenCheckIn(branch: Branch): string | null {
  for (const task of branch.work) {
    const blocker = task.waiting?.blocker;
    if (blocker === undefined) continue;
    if (blocker.reason === "broken") return blocker.message;
    const entry = branch.searches.get(task.id);
    if (blocker.reason !== "search" || entry === undefined) continue;
    for (const inner of entry.state.branches) {
      if (inner.status !== "stuck") continue;
      const found = brokenCheckIn(inner);
      if (found !== null) return found;
    }
  }
  return null;
}

/**
 * Record a step that may ask something of its world. The request rides on
 * the event through the searches around the step; the branch of a verify
 * search is the world, and acts on it.
 */
function requestOfWorld(
  state: SearchState,
  branch: Branch,
  asked: WorldRequest | undefined,
  /** Marks a step that changes something (rule D): a discharge does. */
  changes: () => void,
  details: EventDetails,
): StepEvent {
  if (asked?.kind === "assume" && state.each !== null) {
    // A comparison of a round's item with a constant splits the round's
    // cell in two (src/each.ts).
    const condition = roundCondition(state, branch, asked.question);
    if (condition !== null) {
      const refined = refineRound(state, condition.round, condition.condition);
      if (refined === null) {
        const event = recordEvent(state, branch, {
          ...details,
          message: `Whether ${questionText(branch.store.world?.current ?? newWorld("item"), asked.question, true)} splits the round in two cells, each run again on an item that lies in it.`,
        });
        return event;
      }
      asked = { kind: "abandon", reason: refined };
    }
  }
  if (asked?.kind === "assume" && isRoundCase(state, branch, asked.question)) {
    // Whether a call taken by declaration in a round returns is a case of
    // the round, not a question for the world: the round is split, up to
    // a number of calls per round (each doubles its cases).
    if (roundCalls(state, branch.choices[0]?.alternative).size < ROUND_CALLS) {
      const event = recordEvent(state, branch, details);
      splitRound(state, branch, event, asked.question);
      return event;
    }
    asked = {
      kind: "abandon",
      reason: `Verify does not model this for over a tuple of unknown length: a round of it takes more than ${ROUND_CALLS} calls that may fail by their declaration, each of which doubles its cases.`,
    };
  }
  const request = asked === undefined ? undefined : roundRequest(state, branch, asked);
  if (request?.kind === "discharge") {
    // A discharge says the world stands for no run: not where it rests on
    // verify's own approximation, here or in the search that asks it.
    // Work beside the step that asks counts, as does the search whose
    // ending it is (an assume search's branches decide its range). Asked
    // from a branch of a search below, that branch has said so of its own
    // (Branch.tainted), and the search's other alternatives are other runs.
    const current = branch.work.find((task) => task.id === details.taskId);
    const entry = current === undefined ? undefined : branch.searches.get(current.id);
    const asking = details.searchEvent?.branchId;
    const below =
      entry === undefined || entry.request.kind === "verify"
        ? false
        : asking !== undefined
          ? entry.state.branches.some((child) => child.id === asking && child.tainted)
          : entry.request.kind === "each"
            ? entry.state.each?.taint === true
            : searchTainted(entry.state);
    branch.tainted ||= pendingIn(branch, current) || below;
    changes();
  }
  const event = recordEvent(state, branch, request ? { ...details, world: request } : details);
  if (request !== undefined && state.kind === "verify") actOnRequest(state, branch, event, request);
  return event;
}

/**
 * Split a round of an each search in two cells by a condition on its item
 * (src/cells.ts): the round is no longer run, its branches are dropped and
 * its item forgotten by the solver, and a round starts for each part that
 * holds an integer, on a fresh item lying in it, so that the condition is
 * settled where the body reaches it again (a round's body is deterministic:
 * docs/verify.md). Null once done; why not, where a kind would have more
 * than CELLS_PER_KIND cells.
 */
function refineRound(
  state: SearchState,
  index: number,
  condition: Parameters<typeof splitCell>[1],
): string | null {
  const each = state.each;
  const round = each?.rounds[index];
  const holder = each?.start.store.world;
  if (
    each === null ||
    round === undefined ||
    round.cell === null ||
    holder === undefined ||
    holder === null
  ) {
    throw new Error("Only a round on the line is split in cells.");
  }
  const parts = splitCell(round.cell, condition).filter((cell) => cell !== null);
  // A backstop, not a live path: a condition at a fixed distance is settled
  // by the cells' facts, so it never leaves the cell as it was. If one did,
  // the round would ask again without end.
  if (parts.length === 1 && parts[0] !== undefined && sameCell(parts[0], round.cell)) {
    return "Verify does not model this for over a tuple of unknown length: a condition on its item does not split its cell.";
  }
  const cells = each.rounds.filter((other) => other.live && other.kind === round.kind).length;
  if (cells - 1 + parts.length > CELLS_PER_KIND) {
    return `Verify does not model this for over a tuple of unknown length: its body splits the ${kindText[round.kind].replace(/^an? /, "")} items in more than ${CELLS_PER_KIND} cells.`;
  }
  round.live = false;
  for (let at = state.branches.length - 1; at >= 0; at--) {
    if (state.branches[at]?.choices[0]?.alternative === index) state.branches.splice(at, 1);
  }
  let world = forgetItem(holder.current, round.item);
  for (const cell of parts) {
    const made = cellItem(world, skolemText(world, round.item, 0n), round.kind, cell);
    if (made === "unsat") continue;
    world = made[0];
    each.rounds.push({ kind: round.kind, item: made[1], cell, live: true });
    state.branches.push(roundBranch(state, each.rounds.length - 1));
  }
  holder.current = world;
  return null;
}

/**
 * Whether a question from a round of an each search is whether a call its
 * round took by its <decides> declaration returns (World.roundResults).
 */
function isRoundCase(state: SearchState, branch: Branch, question: Question): boolean {
  const holder = branch.store.world;
  return (
    state.kind === "each" &&
    holder !== null &&
    question.kind === "returns" &&
    holder.current.roundResults.has(question.skolem)
  );
}

/** The calls a round of an each search has split its cases on (Store.round), by result. */
export function roundCalls(state: SearchState, round: number | undefined): Set<SkolemId> {
  const calls = new Set<SkolemId>();
  for (const branch of state.branches) {
    if (branch.choices[0]?.alternative !== round) continue;
    for (const id of (branch.store.round ?? new Map<SkolemId, boolean>()).keys()) calls.add(id);
  }
  return calls;
}

/**
 * Split the branch that asked whether a call it took by its <decides>
 * declaration returns: it, and every search in it, is copied once per
 * answer, the answer kept in its stores (Store.round). The copies are cases
 * of the round, not alternatives of a choice, nor worlds: the world is
 * shared, and each case says what the body does on the items where the
 * call goes that way. Only the asking branch is split: its sibling
 * alternatives have made no call yet, or their own (src/each.classes.ts
 * classes the round over every assignment of answers to its calls).
 */
function splitRound(
  state: SearchState,
  asking: Branch,
  event: StepEvent,
  question: Question,
): void {
  if (question.kind !== "returns") throw new Error("A round splits on whether a call returns.");
  const holder = asking.store.world;
  if (holder === null) throw new Error("A round belongs to a verification.");
  const copies = [true, false].map((answer, position): Branch => {
    const copy: Branch = {
      ...asking,
      id: `${asking.id}.${position}`,
      choices: [
        ...asking.choices,
        {
          step: event.step,
          forkSource: event.source,
          alternative: position,
          count: 2,
          label: questionText(holder.current, question, answer),
          source: event.source,
          within: null,
          roundCase: true,
        },
      ],
      store: cloneStore(asking.store),
      searches: cloneSearches(asking),
      work: asking.work.map((pending) => ({ ...pending })),
      revision: asking.revision + 1,
      status: "running",
      diagnostic: null,
    };
    takeCase(copy, question.skolem, answer);
    return copy;
  });
  state.branches.splice(state.branches.indexOf(asking), 1, ...copies);
}

/** A branch, and every search in it, in the case where the call with this result went so. */
function takeCase(branch: Branch, result: SkolemId, answer: boolean): void {
  branch.store.round = new Map(branch.store.round ?? []).set(result, answer);
  for (const search of branch.searches.values()) {
    for (const inner of search.state.branches) takeCase(inner, result, answer);
  }
}

/**
 * A request from a round of an each search, as it leaves the search
 * (src/each.ts). The round speaks for every item of its kind only if it
 * asks nothing more of its item: a question about a skolem the search made
 * (its item, or what was computed from it) abandons the world. A question
 * about the world outside goes up and splits it, copying the search. A
 * discharge is abandoned too: a round's item may be of a kind no item
 * has, so its contradiction need not be the world's.
 */
function roundRequest(state: SearchState, branch: Branch, request: WorldRequest): WorldRequest {
  const base = state.eachBase;
  if (base === null) return request;
  const holder = branch.store.world;
  if (
    request.kind === "assume" &&
    holder !== null &&
    questionSkolems(request.question).some((id) => id >= base)
  ) {
    const asked = questionText(holder.current, request.question, true);
    return {
      kind: "abandon",
      reason: `Verify does not model this for over a tuple of unknown length: its body asks about a value made inside the for (${asked}).`,
    };
  }
  if (request.kind === "discharge") {
    return {
      kind: "abandon",
      reason: `Verify does not model this for over a tuple of unknown length: its body finds a world that cannot be (${request.reason}).`,
    };
  }
  return request;
}

/**
 * For a for-result: the first of its rounds, numbered from 1, that some other
 * work of the branch belongs to, so that round's body is not a value yet.
 * Null for any other work, or when every body is done.
 */
function unfinishedRound(branch: Branch, current: Task): number | null {
  if (current.operation.kind !== "for-result") return null;
  const pending = new Set<number>();
  for (const task of branch.work) {
    if (task === current) continue;
    for (let link = task.rounds; link !== null; link = link.outer) pending.add(link.round);
  }
  const index = current.operation.rounds.findIndex((round) => pending.has(round));
  return index === -1 ? null : index + 1;
}

/**
 * For an operator with operand steps (arithmetic.waits): whether other work
 * of the branch still belongs to one of them, so that, in Essential Verse,
 * its argument still holds a statement and is not yet a value.
 */
function operandsPending(branch: Branch, current: Task): boolean {
  const operation = current.operation;
  if (operation.kind !== "arithmetic" && operation.kind !== "compare") return false;
  const waits = operation.waits;
  if (waits === undefined || waits.length === 0) return false;
  return branch.work.some((task) => {
    if (task === current) return false;
    for (let link = task.operands; link !== null; link = link.outer) {
      if (waits.includes(link.operand)) return true;
    }
    return false;
  });
}

function domainPending(branch: Branch, index: number, operation: Operation): boolean {
  if (operation.kind !== "opaque") return false;
  return branch.work.slice(0, index).some((task) => {
    for (let link = task.calls; link !== null; link = link.outer) {
      if (link.call === operation.call) return true;
    }
    return false;
  });
}

function requestMessage(branch: Branch, request: WorldRequest): string {
  if (request.kind !== "assume") return request.reason;
  const world = branch.store.world;
  if (world === null) throw new Error("Only a step inside a verification asks its world.");
  const question = request.question;
  if (
    branch.store.round !== null &&
    question.kind === "returns" &&
    world.current.roundResults.has(question.skolem)
  ) {
    return `Whether ${questionText(world.current, question, true)} is a case of the round: it splits in two, the call returning in one and failing in the other.`;
  }
  if (branch.store.round !== null) {
    // Inside a round of a for checked per item kind, the round's search
    // decides what the question becomes: a split of its cell, of the world,
    // or a world given up (src/each.ts).
    return `No assumption settles whether ${questionText(world.current, question, true)}: it goes up to the round of the for, which splits its cell, passes it to the world, or gives up.`;
  }
  return `No assumption settles whether ${questionText(world.current, question, true)}: the verification splits on it.`;
}

/**
 * The authors' verify rules for a primitive on a skolem (reduceVerifyOpGV,
 * reduceVarEq), which float out to the enclosing `verify`: the world is
 * replaced by two copies of itself, one assuming the question and one its
 * negation, each with all of the world's state: its store, its work and the
 * searches it runs. Splitting inside the search that asked would be wrong:
 * `if (x > 0)` would then see an alternative succeed, and always take then.
 * The step that asked runs again in each copy, where the answer is known.
 */
function actOnRequest(
  state: SearchState,
  branch: Branch,
  event: StepEvent,
  request: WorldRequest,
): void {
  const holder = branch.store.world;
  const limits = state.limits;
  if (holder === null || limits === null) throw new Error("A world belongs to a verification.");
  if (request.kind === "abandon") {
    abandon(branch, request.reason, "unmodelled");
    return;
  }
  if (request.kind === "discharge") {
    pruneBranch(branch, `Discharged: ${request.reason}`);
    branch.dropped = "discharged";
    branch.dischargedBy = request.declaration ?? null;
    return;
  }
  const world = holder.current;
  if (world.assumed.length >= limits.assumptions) {
    abandon(branch, `Budget: more than ${limits.assumptions} assumptions on one path.`, "budget");
    return;
  }
  if (state.branches.length >= limits.worlds) {
    abandon(branch, `Budget: more than ${limits.worlds} worlds in one verification.`, "budget");
    return;
  }
  const { question } = request;
  const children = [true, false].map((answer, position): Branch => {
    const label = questionText(world, question, answer);
    const assumed = assume(world, question, answer);
    const next: WorldHolder = {
      current: assumed === "unsat" ? world : assumed,
      readsOpen: holder.readsOpen,
    };
    const child: Branch = {
      id: `${branch.id}.${position}`,
      choices: [
        ...branch.choices,
        {
          step: event.step,
          forkSource: event.source,
          alternative: position,
          count: 2,
          label,
          source: event.source,
          within: null,
          assumption: true,
        },
      ],
      store: cloneStore(branch.store, next),
      searches: cloneSearches(branch, next),
      output: branch.output,
      work: branch.work.map((pending) => ({ ...pending })),
      revision: branch.revision + 1,
      status: "running",
      diagnostic: null,
      lastStep: event,
      lastVisibleStep: event,
      settled: true,
      heapAt: branch.heapAt,
      successAt: null,
      dropped: null,
      abandonedFor: null,
      dischargedBy: null,
      rigidWaits: branch.rigidWaits,
      tainted: branch.tainted,
    };
    if (assumed === "unsat") {
      // The authors' VUnsat: no argument takes this copy. Asking first leaves
      // this to what only assuming finds: the solver draws less from
      // disequalities when asked (`x ≠ y`, `y ≠ z` over 0..1 leave `x < z`
      // open) than when the comparison is added and its bounds sharpen them.
      pruneBranch(child, `Discharged: ${label} contradicts the assumptions.`);
      child.dropped = "discharged";
    } else if (assumed.lost !== null && world.lost === null) {
      // A fact the world needed for itself was past what the solver holds
      // (World.lost): the copy would run on knowing less than it assumes.
      abandon(child, assumed.lost, "unmodelled");
    } else if (ask(assumed, question) === "unknown") {
      // The solver kept nothing of the assumption (it holds a bounded number
      // of skolems), so the copy would ask again without end.
      abandon(child, `The solver cannot hold the assumption ${label}.`, "unmodelled");
    }
    return child;
  });
  state.branches.splice(state.branches.indexOf(branch), 1, ...children);
}

/** Give up on a world: its verification's verdict is unknown, whatever the others find. */
function abandon(branch: Branch, reason: string, cause: AbandonCause): void {
  pruneBranch(branch, reason);
  branch.dropped = "abandoned";
  branch.abandonedFor = cause;
}

/** Past its step budget a verification abandons the worlds it has not finished. */
function enforceLimits(search: SearchState): void {
  if (search.limits === null || search.steps < search.limits.steps) return;
  for (const world of search.branches) {
    if (world.status !== "running" && world.status !== "stuck") continue;
    abandon(world, `Budget: more than ${search.limits.steps} steps in one verification.`, "budget");
  }
}

/**
 * Before a fork, try the later work that cannot fork, call a function or start
 * a search on a scratch copy of the store. The fork would copy that work into
 * every alternative, and alternatives only add bindings, so if it fails here
 * it fails in each of them: the branch can fail now instead of exploring them.
 * One binding an alternative may add changes that: it may make a local
 * unknown an alias of a rigid outer one, and work that binds the local here
 * waits there (`v := (x | x); v = 1; v = 2` inside a search over an unknown
 * x is stuck, as in Verse, not failed); so may work the check does not run
 * (a call, a search, a later choice, work that waits). So where those reach a
 * rigid unknown, the check stops at the first later step that binds an
 * unknown they reach (aliasable), and concludes nothing from there on.
 * Without this, `w = append(a, b)` keeps unfolding the recursive call before
 * reaching the check that rejects a list longer than w. The copy is discarded
 * either way, so a passing check leaves the order of work exactly as it was.
 */
function failureAhead(
  branch: Branch,
  forkIndex: number,
  alternatives: readonly (readonly Operation[])[],
): { readonly message: string; readonly source: SourceRange | null } | null {
  // On a world of its own too: arithmetic on skolems may name a new one.
  const outer = branch.store.world;
  const holder = outer === null ? null : { current: outer.current, readsOpen: false };
  const found = failureAheadOn(branch, cloneStore(branch.store, holder), forkIndex, alternatives);
  // What the check read decides the step as much as the step's own reads.
  if (outer !== null && holder?.readsOpen === true) outer.readsOpen = true;
  return found;
}

/** failureAhead on a scratch copy of the branch's store. */
function failureAheadOn(
  branch: Branch,
  store: Store,
  forkIndex: number,
  alternatives: readonly (readonly Operation[])[],
): { readonly message: string; readonly source: SourceRange | null } | null {
  const scratch = store;
  type Item = {
    readonly operation: Operation;
    readonly source: SourceRange | null;
    readonly operands: OperandChain | null;
  };
  // A call whose callee is still unknown is kept: later work here may reveal a type.
  const unknownCallee = (operation: Operation): boolean =>
    operation.kind === "apply" && dereference(scratch, operation.callee).kind === "variable";
  // Work this check leaves alone (a call, a search, a choice), found as it goes.
  const unrunFound: Operation[] = [];
  // The operand steps that work belongs to.
  const dropped: OperandChain[] = [];
  const ahead = (
    operation: Operation,
    source: SourceRange | null,
    parent: OperandChain | null,
  ): Item[] => {
    const kept = runsBeforeFork(scratch, operation) || unknownCallee(operation);
    if (!kept || !runsBeforeFork(scratch, operation)) unrunFound.push(operation);
    const operands =
      operation.kind === "evaluate" && operation.operand !== undefined
        ? { operand: operation.operand, outer: parent }
        : parent;
    // Work left alone here stays unfinished: an operator it belongs to waits.
    if (!kept && operands !== null) dropped.push(operands);
    return kept
      ? [
          {
            operation,
            source:
              operation.kind === "evaluate" ? (operation.expression.source ?? source) : source,
            // As createTask: work that starts an operand step carries it.
            operands,
          },
        ]
      : [];
  };
  const pending = branch.work
    .slice(forkIndex + 1)
    .flatMap((task) => ahead(task.operation, task.source, task.operands));
  // An operator waits for its operand steps here too (operandsPending). The
  // branch's own work counts whole, the fork and its alternatives included,
  // even where a copy of it has run here: that only makes the check
  // conclude less.
  const carries = (chain: OperandChain | null, waits: readonly VariableId[]): boolean => {
    for (let link = chain; link !== null; link = link.outer) {
      if (waits.includes(link.operand)) return true;
    }
    return false;
  };
  const operandsPendingAhead = (current: Item): boolean => {
    const operation = current.operation;
    if (operation.kind !== "arithmetic" && operation.kind !== "compare") return false;
    const waits = operation.waits;
    if (waits === undefined || waits.length === 0) return false;
    return (
      branch.work.some((task) => carries(task.operands, waits)) ||
      dropped.some((chain) => carries(chain, waits)) ||
      pending.some((item) => item !== current && carries(item.operands, waits))
    );
  };
  // The unknowns that may become an alias of a rigid one, where one is
  // reached: what the alternatives reach, and what the branch's other work
  // reaches that this check does not run (a call, a search, a later choice,
  // work waiting before the fork), which may alias them as well.
  const unrun = branch.work.flatMap((task, position) =>
    position !== forkIndex && (task.waiting !== null || !runsBeforeFork(store, task.operation))
      ? [task.operation]
      : [],
  );
  let reached = unrunFound.length;
  let unknownsBefore = aliasable(store, [...alternatives, unrun, unrunFound]);
  // Leftmost first, as the scheduler does; blocked work is retried after progress.
  let progressed = true;
  while (progressed) {
    progressed = false;
    for (const [position, item] of pending.entries()) {
      // Until its callee is known to be a type, a kept call waits like blocked work.
      if (!runsBeforeFork(scratch, item.operation)) continue;
      // Work found not to be run since may alias what it reaches: reach it too.
      if (unrunFound.length > reached) {
        reached = unrunFound.length;
        unknownsBefore = aliasable(scratch, [...alternatives, unrun, unrunFound]);
      }
      const transition = executeOperation(scratch, item.operation, {
        choiceAllowed: false,
        effectAllowed: false,
        operandsPending: () => operandsPendingAhead(item),
      });
      // With a rigid unknown around, a step that bound an unknown ends the
      // check without a conclusion: what follows rests on that binding.
      if (unknownsBefore.some((id) => scratch.cells.get(id)?.binding !== null)) return null;
      if (transition.kind === "failure")
        return { message: transition.message, source: item.source };
      // A question for the world is no conclusion: the work stays, like blocked work.
      if (
        transition.kind === "blocked" ||
        transition.kind === "assume" ||
        transition.kind === "unmodelled" ||
        transition.kind === "discharge"
      ) {
        // Work that waits here may still alias what it reaches once it runs.
        if (!unrunFound.includes(item.operation)) unrunFound.push(item.operation);
        continue;
      }
      const next =
        transition.kind === "progress"
          ? transition.operations.flatMap((operation) =>
              ahead(operation, item.source, item.operands),
            )
          : [];
      pending.splice(position, 1, ...next);
      progressed = true;
      break;
    }
  }
  return null;
}

/**
 * The unknowns a fork's alternatives may bind to a rigid outer unknown: the
 * unknowns they reach (through their environments, destinations and
 * operands, and through the values and captures those hold), where a rigid
 * one is among them; none otherwise. Work the alternatives cannot reach may
 * still be bound by a call they make, but only to what that call reaches,
 * which they reach too.
 */
function aliasable(store: Store, alternatives: readonly (readonly Operation[])[]): number[] {
  // No rigid unknown at all, nothing to alias to: the common case, decided at once.
  if (![...store.outerVariables.keys()].some((id) => store.cells.get(id)?.binding === null)) {
    return [];
  }
  const seen = new Set<number>();
  const readRefs = new Set<number>();
  const pending: Value[] = [];
  const environment = (names: Environment): void => {
    for (const id of names.values()) pending.push({ kind: "variable", id });
  };
  const visit = (operation: Operation): void => {
    switch (operation.kind) {
      case "evaluate":
        environment(operation.environment);
        pending.push(operation.destination);
        break;
      case "unify":
        pending.push(operation.left, operation.right);
        break;
      case "arithmetic":
      case "compare":
        pending.push(operation.left, operation.right, operation.destination);
        break;
      case "apply":
        pending.push(operation.callee, operation.argument, operation.destination);
        break;
      case "choose":
        for (const alternative of operation.alternatives) alternative.forEach(visit);
        break;
      case "verify":
        environment(operation.environment);
        break;
      case "opaque":
        environment(operation.environment);
        pending.push(operation.argument, operation.destination);
        break;
      case "type-call":
        pending.push(operation.argument, operation.destination);
        break;
      default:
        // Anything else may reach anything: every unknown counts.
        for (const id of store.cells.keys()) pending.push({ kind: "variable", id });
    }
  };
  for (const alternative of alternatives) alternative.forEach(visit);
  while (pending.length > 0) {
    const value = pending.pop();
    if (value === undefined) break;
    switch (value.kind) {
      case "variable": {
        if (seen.has(value.id)) break;
        seen.add(value.id);
        const binding = store.cells.get(value.id)?.binding;
        if (binding !== null && binding !== undefined) pending.push(binding);
        break;
      }
      case "tuple":
        pending.push(...value.items);
        break;
      case "closure":
        environment(value.environment);
        break;
      case "ref": {
        // What a reference holds is reached by reading it.
        const held = store.heap.get(value.id);
        if (held !== undefined && !readRefs.has(value.id)) {
          readRefs.add(value.id);
          pending.push(held);
        }
        break;
      }
      default:
        break;
    }
  }
  const unknowns = [...seen].filter((id) => store.cells.get(id)?.binding === null);
  return unknowns.some((id) => store.outerVariables.has(id)) ? unknowns : [];
}

function searchAnswers(state: SearchState): readonly Answer[] {
  const answers: Answer[] = [];
  for (const branch of state.branches) {
    // An error, like an unresolved branch, ends the answers known so far.
    if (branch.status === "running" || branch.status === "stuck" || branch.status === "error")
      break;
    if (branch.status === "succeeded") {
      answers.push({
        branchId: branch.id,
        value: resolveValue(branch.store, branch.output),
        text: formatValue(branch.store, branch.output),
      });
    }
  }
  return answers;
}

function snapshotSearch(state: SearchState): MachineSnapshot {
  return {
    steps: state.steps,
    nextStep: nextStep(state),
    branches: state.branches.map((branch) => ({
      id: branch.id,
      choices: branch.choices,
      status: branch.status,
      output: formatValue(branch.store, branch.output),
      diagnostic: branch.diagnostic,
      ...(state.kind === "verify" && branch.store.world !== null
        ? { assumptions: branch.store.world.current.assumed }
        : {}),
      ...(branch.dropped === null ? {} : { dropped: branch.dropped }),
      ...(branch.dischargedBy === null ? {} : { dischargedBy: branch.dischargedBy }),
      lastStep: branch.lastStep,
      lastVisibleStep: branch.lastVisibleStep,
      ...(branch.searches.size === 0
        ? {}
        : {
            searches: [...branch.searches].map(([taskId, search]) => ({
              taskId,
              kind: search.state.kind,
              source: search.source,
              frame: search.frame,
              decidedAt: search.decidedAt,
              snapshot: snapshotSearch(search.state),
            })),
          }),
      references: [...branch.store.heap].map(([id, value]) => ({
        name: refName(id),
        value: formatValue(branch.store, value),
      })),
      bindings: [...branch.store.cells].map(([id, cell]) => ({
        id,
        name: cell.name,
        binding: cell.binding === null ? null : formatValue(branch.store, cell.binding),
        aliasOf: cell.binding?.kind === "variable" ? cell.binding.id : null,
        frame: cell.frame,
        ...outerBindingInfo(branch.store, id),
      })),
      work: branch.work.map((pending) => ({
        id: pending.id,
        created: pending.created,
        internal: isBookkeeping(branch.store, pending.operation),
        operation: pending.operation.kind,
        description: describeOperation(branch.store, pending.operation),
        waiting: pending.waiting?.blocker ?? null,
        source: pending.source,
        frame: pending.frame,
        rounds: roundNumbers(pending.rounds),
        owns: pending.operation.kind === "for-result" ? pending.operation.rounds : [],
      })),
    })),
  };
}

/** one cannot pass an unresolved earlier alternative. In particular, waiting
 * must yield to the enclosing computation, not run a possibly divergent fallback. */
function nextBranch(state: SearchState): Branch | undefined {
  // Worlds are not alternatives: each runs on its own. Nor are the rounds of an each.
  if (state.kind === "verify" || state.kind === "assume" || state.kind === "each") {
    return state.branches.find((branch) => branch.status === "running");
  }
  // Essential Verse's iter ALL reduces only its first unresolved
  // alternative: while it is blocked, later ones wait. So does the
  // machine's own search, the program's all.
  if (state.kind === "all" || state.kind === "check") {
    const first = firstUnresolved(state);
    return first?.status === "running" ? first : undefined;
  }
  // A for looks for one success at a time, like one, and its body runs before
  // the alternatives after that success start.
  const first = firstOpen(state);
  return first?.status === "running" ? first : undefined;
}

/**
 * The inner branch whose error the search must stop with, if any. all and
 * check reach an error once every alternative before it is resolved; one,
 * if and for only when every alternative before it has failed.
 */
function brokenBranch(state: SearchState): Branch | undefined {
  // A world with an error is a finding of the verification; the others still run.
  // A round's error is read once every round has ended (eachInto).
  if (state.kind === "verify" || state.kind === "each") return undefined;
  if (state.kind === "assume") return state.branches.find((branch) => branch.status === "error");
  const first =
    state.kind === "all" || state.kind === "check" ? firstUnresolved(state) : firstOpen(state);
  return first?.status === "error" ? first : undefined;
}

/**
 * all's and check's first alternative that has not succeeded, failed or
 * been pruned: the one their search reduces (head-first, as iter ALL).
 */
function firstUnresolved(state: SearchState): Branch | undefined {
  return state.branches.find(
    (branch) =>
      branch.status !== "succeeded" && branch.status !== "failed" && branch.status !== "pruned",
  );
}

/** Retain discarded work for inspection, but never schedule or refresh it again. */
function pruneBranch(branch: Branch, reason: string): void {
  branch.status = "pruned";
  branch.diagnostic = reason;
  for (const search of branch.searches.values()) {
    for (const child of search.state.branches) {
      if (child.status === "running" || child.status === "stuck") pruneBranch(child, reason);
    }
  }
}

/**
 * The first alternative that has not failed or been pruned: the one that
 * decides. For a for, the first after the successes it has taken.
 */
function firstOpen(state: SearchState): Branch | undefined {
  return state.branches
    .slice(state.taken)
    .find((branch) => branch.status !== "failed" && branch.status !== "pruned");
}

function startMessage(request: SearchRequest): string {
  switch (request.kind) {
    case "all":
    case "one":
      return `Start search ${codeSnippet(request)}.`;
    case "check":
      return `${codeSnippet(request)}: collect the results of ${codeSnippet(request.body)}, which must ${checkNeeds(request.effect)}.`;
    case "verify":
      return `Verify ${codeSnippet(request.lambda)} on an unknown argument.`;
    case "assume":
      return `Assume the declared range of the unknown result: ${codeSnippet(request.body)}.`;
    case "each": {
      const kinds = request.rounds.map((round) => kindText[round.kind]).join(", ");
      return `for over ${request.shown}, a tuple of unknown length: run ${codeSnippet(request.body)} once on an item of each kind (${kinds}).`;
    }
    case "if":
    case "for": {
      const declared =
        request.declared.length > 0 ? `, declaring ${request.declared.join(", ")}` : "";
      const condition = `the condition ${codeSnippet(request.body)}`;
      return request.kind === "if"
        ? `if: check ${condition}${declared}.`
        : `for: search ${condition} one success at a time${declared}.`;
    }
    default:
      return unreachable(request);
  }
}

/** A committed alternative's allocations and writes become the enclosing branch's. */
function keptWrites(winner: Branch): string {
  return winner.store.written.size > 0 ? ", keeping its writes" : "";
}

/** Name discarded alternatives by their code: `; prunes 3` or `; prunes 2, 3`. */
function prunedLabels(discarded: readonly Branch[]): string {
  if (discarded.length === 0) return "";
  const labels = discarded.map((branch) => branch.choices.at(-1)?.label ?? branch.id);
  return `; prunes ${labels.join(", ")}`;
}

function commitInto(
  state: SearchState,
  store: Store,
  destination: Value,
): Extract<Transition, { kind: "progress" | "blocked" | "failure" }> {
  const winner = firstOpen(state);
  if (winner === undefined)
    return { kind: "failure", message: "one failed: no alternative succeeded." };
  if (winner.status !== "succeeded") {
    return {
      kind: "blocked",
      blocker: {
        reason: "search",
        variables: [],
        message: "one waits: an earlier alternative is unresolved.",
      },
    };
  }
  const discarded = state.branches.slice(state.branches.indexOf(winner) + 1);
  for (const branch of discarded) {
    pruneBranch(branch, "Discarded after one committed to an earlier result.");
  }
  const importer = answerImporter(winner.store, store);
  const value = importer.importValue(winner.output);
  if (winner.store.written.size > 0) importer.commitHeap();
  return {
    kind: "progress",
    message: `one commits to ${formatValue(winner.store, winner.output)}${keptWrites(winner)}${prunedLabels(discarded)}.`,
    operations: [{ kind: "unify", left: destination, right: value }],
  };
}

/**
 * An if commits like one, but to a body rather than a value. The condition's
 * first success selects then, with the variables it declared copied out of that
 * alternative; a condition with no success selects else. Either way the chosen
 * body runs in this branch, so its own choices and failures are not undone by
 * the if: a failing then body does not fall back to else.
 */
function decideInto(
  state: SearchState,
  store: Store,
  request: Extract<SearchRequest, { kind: "if" }>,
  environment: Environment,
  destination: Value,
): Extract<Transition, { kind: "progress" | "blocked" }> {
  const winner = firstOpen(state);
  if (winner === undefined) {
    const undone = state.branches.some((branch) => branch.store.written.size > 0)
      ? "; its writes are undone"
      : "";
    return {
      kind: "progress",
      message: `Condition fails${undone}, so if runs else: ${codeSnippet(request.elseBody)}.`,
      operations: [{ kind: "evaluate", expression: request.elseBody, environment, destination }],
    };
  }
  if (winner.status !== "succeeded") {
    return {
      kind: "blocked",
      blocker: {
        reason: "search",
        variables: [],
        message: "if waits: its condition is unresolved.",
      },
    };
  }
  for (const branch of state.branches.slice(state.branches.indexOf(winner) + 1)) {
    pruneBranch(branch, "Discarded after the condition held on an earlier alternative.");
  }
  const thenEnvironment = new Map(environment);
  const values: string[] = [];
  // One importer for all condition variables keeps the sharing between them.
  const importer = answerImporter(winner.store, store);
  for (const [name, innerId] of state.declared) {
    const variable = importer.importNamed(innerId, name);
    thenEnvironment.set(name, variable.id);
    values.push(`${name} = ${formatValue(store, variable)}`);
  }
  if (winner.store.written.size > 0) importer.commitHeap();
  const holds = values.length > 0 ? `holds with ${values.join(", ")}` : "holds";
  return {
    kind: "progress",
    message: `Condition ${holds}${keptWrites(winner)}, so if runs then: ${codeSnippet(request.thenBody)}.`,
    operations: [
      {
        kind: "evaluate",
        expression: request.thenBody,
        environment: thenEnvironment,
        destination,
      },
    ],
  };
}

/** The for expression a for task or its continuation runs. */
function forExpression(operation: Operation): Extract<Expression, { readonly kind: "for" }> {
  if (operation.kind === "for-next") return operation.expression;
  if (operation.kind === "evaluate" && operation.expression.kind === "for") {
    return operation.expression;
  }
  throw new Error(`A for search belongs to a for, not ${operation.kind} work.`);
}

/**
 * for(∃x. d) do e follows VC's desugaring through split (Appendix F): the
 * condition is searched until its next success; that success's variables and
 * writes pass to this branch, where its body runs into the next item; and only
 * then does a continuation look for the success after it. So the body's writes
 * are visible to the rest of the condition, and failed alternatives' writes are
 * lost. When no success remains, the items so far are the result.
 * Each body is evaluated, as VC's map does, rather than flattened: a body with
 * several results forks this branch (one tuple per combination), each fork
 * continuing the condition on its own heap, and a failing body fails the for.
 */
function iterateInto(
  entry: SearchEntry,
  store: Store,
  request: Extract<SearchRequest, { kind: "for" }>,
  destination: Value,
  context: {
    readonly environment: Environment;
    readonly frame: string | null;
    readonly expression: Extract<Expression, { readonly kind: "for" }>;
    /** The number the next round's work carries, if this step starts one. */
    readonly round: number;
  },
): Extract<Transition, { kind: "progress" | "blocked" }> {
  const state = entry.state;
  const next = firstOpen(state);
  const input = request.input;
  if (next === undefined) {
    const items = entry.items;
    const gives =
      items.length === 0
        ? "gives ()"
        : `gives its ${items.length === 1 ? "item" : `${items.length} items`}`;
    // MFor's x side: the argument is the tuple of the rounds' items, which
    // exists only now that the condition is done.
    const matched =
      input === undefined
        ? ""
        : ` matches ${formatValue(store, input.argument)} with ${formatValue(store, { kind: "tuple", items: entry.inputs })} and`;
    return {
      kind: "progress",
      message:
        items.length === 0
          ? `Condition never holds, so for${matched} ${gives}.`
          : `Condition has no more successes, so for${matched} ${gives}.`,
      operations: [
        ...(input === undefined
          ? []
          : [
              {
                kind: "unify" as const,
                left: input.argument,
                right: { kind: "tuple" as const, items: entry.inputs },
              },
            ]),
        // The y side: the tuple of the bodies, once each is a value.
        { kind: "for-result", rounds: entry.rounds, items, destination },
      ],
    };
  }
  if (next.status !== "succeeded") {
    return {
      kind: "blocked",
      blocker: {
        reason: "search",
        variables: [],
        message: "for waits: its next condition alternative is unresolved.",
      },
    };
  }
  state.taken = state.branches.indexOf(next) + 1;
  // One round per success: its variables, item and body work carry its label.
  const round = `for #${entry.items.length + 1}`;
  const frame = context.frame === null ? round : `${context.frame} › ${round}`;
  // Each success has its own variables, so each gets its own importer.
  const importer = answerImporter(next.store, store, frame);
  const bodyEnvironment = new Map(context.environment);
  const values: string[] = [];
  for (const [name, innerId] of state.declared) {
    const variable = importer.importNamed(innerId, name);
    bodyEnvironment.set(name, variable.id);
    values.push(`${name} = ${formatValue(store, variable)}`);
  }
  // As VC's st-split: the success's heap becomes this branch's, before its body.
  if (next.store.written.size > 0) importer.commitHeap();
  if (input !== undefined) {
    // MFor's round: a new unknown for the argument's next item, which the body matches.
    const unknown = freshVariable(store, `$in${entry.inputs.length + 1}`, frame);
    bodyEnvironment.set(input.item, unknown.id);
    entry.inputs.push(unknown);
  }
  const item = freshVariable(store, `$item${entry.items.length + 1}`, frame);
  entry.items.push(item);
  entry.rounds.push(context.round);
  entry.ready = false;
  const holds = values.length > 0 ? `holds with ${values.join(", ")}` : "holds";
  return {
    kind: "progress",
    message: `Condition ${holds}${keptWrites(next)}, so for runs ${codeSnippet(request.each)} as ${round}, then looks for the next success.`,
    operations: [
      {
        kind: "evaluate",
        expression: request.each,
        environment: bodyEnvironment,
        destination: item,
        frame,
        round: context.round,
      },
      {
        kind: "for-next",
        expression: context.expression,
        environment: context.environment,
        destination,
        ...(input === undefined ? {} : { input }),
      },
    ],
  };
}

function collectInto(
  state: SearchState,
  store: Store,
  destination: Value,
): Extract<Transition, { kind: "progress" | "blocked" }> {
  if (state.branches.some((branch) => branch.status === "stuck")) {
    return {
      kind: "blocked",
      blocker: {
        reason: "search",
        variables: [],
        message: "all waits: an inner branch is blocked, so its results are not complete yet.",
      },
    };
  }
  const successes = state.branches.filter((branch) => branch.status === "succeeded");
  // The last success that had its turn: later ones never touched the heap.
  const last = [...successes].reverse().find((branch) => branch.settled);
  let kept = "";
  const items = successes.map((branch) => {
    const importer = answerImporter(branch.store, store);
    const item = importer.importValue(branch.output);
    // As VC's st-split: the last success's heap, which every earlier success
    // handed on to, replaces this branch's. Failed alternatives' writes are gone.
    if (branch === last && branch.store.written.size > 0) {
      importer.commitHeap();
      kept = ", keeping their writes";
    }
    return item;
  });
  return {
    kind: "progress",
    message: `Collect ${items.length} results into one tuple${kept}.`,
    operations: [{ kind: "unify", left: destination, right: { kind: "tuple", items } }],
  };
}

/** What check<effect> requires of its body's results. */
function checkNeeds(effect: CheckEffect): string {
  switch (effect) {
    case "succeeds":
      return "be exactly one";
    case "decides":
      return "be at most one";
    case "fails":
      return "be none";
    case "iterates":
      return "be any number";
    default:
      return unreachable(effect);
  }
}

function countAllowed(effect: CheckEffect, count: number): boolean {
  switch (effect) {
    case "succeeds":
      return count === 1;
    case "decides":
      return count <= 1;
    case "fails":
      return count === 0;
    case "iterates":
      return true;
    default:
      return unreachable(effect);
  }
}

/**
 * Essential Verse's check<fx>{e}: e's results are collected as all collects
 * them, and the count must suit fx. No result is a failure (allowed by
 * decides, fails and iterates); one result is the check's value, with its
 * writes. Any other count leaves the check stuck, as the authors' rewriter
 * does: it has no rule for it. The check waits for good (a `broken`
 * blocker), and the rest of its branch runs on, so a later failure still
 * fails the branch. Several results suit only <iterates>, which only a
 * verification's own check has (severalResults).
 *
 * A verification's own check is the exception: its count is what the
 * verification reads (worldOutcome in src/verify.worlds.ts), so a wrong
 * count ends its world, as an error, and is never a run's.
 */
function checkInto(
  state: SearchState,
  store: Store,
  request: Extract<SearchRequest, { kind: "check" }>,
  destination: Value,
  obligation: boolean,
): Extract<Transition, { kind: "progress" | "blocked" | "failure" | "error" }> {
  if (state.branches.some((branch) => branch.status === "stuck")) {
    return {
      kind: "blocked",
      blocker: {
        reason: "search",
        variables: [],
        message: "check waits: an inner branch is blocked, so its results are not complete yet.",
      },
    };
  }
  const successes = state.branches.filter((branch) => branch.status === "succeeded");
  const count = successes.length;
  const checked = codeSnippet(request);
  if (!countAllowed(request.effect, count)) {
    const results = successes.map((branch) => formatValue(branch.store, branch.output));
    const gave =
      count === 0
        ? "no result"
        : `${count} ${count === 1 ? "result" : "results"} (${results.join(", ")})`;
    const message = `${checked} gave ${gave}, but its results must ${checkNeeds(request.effect)}`;
    if (obligation) return { kind: "error", message: `${message}.` };
    return {
      kind: "blocked",
      blocker: { reason: "broken", variables: [], message: `${message}: the check is stuck.` },
    };
  }
  const [winner] = successes;
  if (winner === undefined) {
    return { kind: "failure", message: `${checked} has no result, so it fails.` };
  }
  if (successes.length > 1) {
    return severalResults(winner, successes, store, { checked, destination, obligation });
  }
  const importer = answerImporter(winner.store, store);
  const value = importer.importValue(winner.output);
  if (winner.store.written.size > 0) importer.commitHeap();
  return {
    kind: "progress",
    message: `${checked} gives its one result, ${formatValue(winner.store, winner.output)}${keptWrites(winner)}.`,
    operations: [{ kind: "unify", left: destination, right: value }],
  };
}

/**
 * A `check<iterates>` node with several results. The parser writes
 * `check<iterates>{e}` as e's block, so the only such node is a
 * verification's own check around an <iterates> body (checkedBody): it is
 * the end of its world, which has counted the results already, so it gives
 * the first and stops there. A hand-built one anywhere else would turn e's
 * results into one, which is not what the check means.
 */
function severalResults(
  first: Branch,
  successes: readonly Branch[],
  store: Store,
  {
    checked,
    destination,
    obligation,
  }: { readonly checked: string; readonly destination: Value; readonly obligation: boolean },
): Extract<Transition, { kind: "progress" | "error" }> {
  if (!obligation) {
    return {
      kind: "error",
      message: `${checked} is not run as a search: write its body, as check<iterates>{e} is e.`,
    };
  }
  const values = successes.map((branch) => formatValue(branch.store, branch.output)).join(", ");
  return {
    kind: "progress",
    message: `${checked} gives ${successes.length} results (${values}), as <iterates> allows.`,
    operations: [
      {
        kind: "unify",
        left: destination,
        right: answerImporter(first.store, store).importValue(first.output),
      },
    ],
  };
}

function createTask(
  state: SearchState,
  created: number,
  operation: Operation,
  parent: Pick<Task, "source" | "frame" | "origin" | "calls" | "rounds" | "operands">,
  opensBody = false,
): Task {
  // New work receives a new identity even if it shares a source range with its parent.
  // Copied pending work keeps its identity, qualified by the containing branch's ID.
  const source =
    operation.kind === "evaluate" ? (operation.expression.source ?? null) : parent.source;
  // A function body starts a new frame; any other work stays in its parent's.
  const frame = operation.kind === "evaluate" && operation.frame ? operation.frame : parent.frame;
  return {
    id: state.nextTaskId++,
    created,
    operation,
    source,
    frame,
    origin: parent.origin,
    // Work that starts inside a call stays inside it, with all it becomes.
    calls:
      operation.kind === "evaluate" && operation.call !== undefined
        ? { call: operation.call, outer: parent.calls }
        : parent.calls,
    // So does work that starts a round of a for's body (see for-result).
    rounds:
      operation.kind === "evaluate" && operation.round !== undefined
        ? { round: operation.round, outer: parent.rounds }
        : parent.rounds,
    // And work that starts an operand step (see operandsPending).
    operands:
      operation.kind === "evaluate" && operation.operand !== undefined
        ? { operand: operation.operand, outer: parent.operands }
        : parent.operands,
    opensBody,
    waiting: null,
    attempted: false,
  };
}

function nextStep(state: SearchState): MachineSnapshot["nextStep"] {
  const branch = nextBranch(state);
  if (!branch) return null;
  if (branch.work.length === 0) return { kind: "complete", branchId: branch.id };
  // Inspect only: do not execute work to predict whether an attempt will succeed.
  const candidate = branch.work.find((pending) => needsAttempt(pending, branch.revision));
  return candidate
    ? { kind: "attempt", branchId: branch.id, taskId: candidate.id }
    : { kind: "stuck", branchId: branch.id };
}

interface EventDetails {
  readonly kind: StepEvent["kind"];
  readonly operation: StepEvent["operation"];
  readonly resumed: boolean;
  readonly message: string;
  readonly source?: SourceRange | null;
  readonly taskId?: number | null;
  readonly internal?: boolean;
  readonly searchEvent?: StepEvent;
  readonly searchKind?: SearchKind;
  readonly bodyStart?: boolean;
  readonly frame?: string | null;
  /** Unbound cells before the step; any of them now bound is reported. */
  readonly unboundBefore?: ReadonlySet<number>;
  readonly world?: WorldRequest;
}

function recordEvent(state: SearchState, branch: Branch, details: EventDetails): StepEvent {
  state.steps++;
  const internal = details.internal ?? false;
  const event = {
    step: state.steps,
    branchId: branch.id,
    kind: details.kind,
    operation: details.operation,
    resumed: details.resumed,
    // Truncated code at the end of a message already ends in an ellipsis.
    message: details.message.replace(/…\.$/, "…"),
    source: details.source ?? null,
    taskId: details.taskId ?? null,
    internal,
    bound: newlyBound(branch.store, details.unboundBefore),
    changed: changedCells(branch.store, details.unboundBefore),
    // Fork children inherit the parent's fork event as their last step.
    branchStart: branch.lastStep === null || branch.lastStep.branchId !== branch.id,
    bodyStart: details.bodyStart ?? false,
    frame: details.frame ?? null,
    ...(details.searchEvent ? { searchEvent: details.searchEvent } : {}),
    ...(details.searchKind ? { searchKind: details.searchKind } : {}),
    ...(details.world ? { world: details.world } : {}),
  };
  branch.lastStep = event;
  if (!internal) branch.lastVisibleStep = event;
  return event;
}

function unboundCells(store: Store): ReadonlySet<number> {
  return new Set([...store.cells].flatMap(([id, cell]) => (cell.binding === null ? [id] : [])));
}

/**
 * The cells whose value, read through the store, changed in this step. Bindings
 * are write-once, so a cell changes only when it was bound in this step or its
 * value reaches such a cell through aliases and tuple parts. Only steps that
 * bind something are walked, each cell once.
 */
function changedCells(
  store: Store,
  unboundBefore: ReadonlySet<number> | undefined,
): StepEvent["changed"] {
  if (unboundBefore === undefined) return [];
  const boundNow = new Set(
    [...unboundBefore].filter((id) => (store.cells.get(id)?.binding ?? null) !== null),
  );
  if (boundNow.size === 0) return [];
  // Per cell: whether its value reaches a cell bound in this step, and the
  // unbound cell it reads as when it is a chain of aliases (null otherwise).
  // Memoized, so a step is linear in the cells and tuple items it walks.
  interface Reach {
    readonly changed: boolean;
    readonly unknown: VariableId | null;
  }
  const reaches = new Map<VariableId, Reach>();
  const cellReach = (id: VariableId): Reach => {
    const known = reaches.get(id);
    if (known !== undefined) return known;
    // A placeholder in case of a cycle; only closures close one, and the walk
    // stops at closures, so it is never read.
    reaches.set(id, { changed: false, unknown: null });
    const binding = store.cells.get(id)?.binding ?? null;
    const reach: Reach =
      binding === null
        ? { changed: false, unknown: id }
        : binding.kind === "variable"
          ? cellReach(binding.id)
          : { changed: valueChanged(binding), unknown: null };
    const result = boundNow.has(id) ? { changed: true, unknown: reach.unknown } : reach;
    reaches.set(id, result);
    return result;
  };
  const valueChanged = (value: Value): boolean => {
    switch (value.kind) {
      case "variable":
        return cellReach(value.id).changed;
      case "tuple":
        return value.items.some(valueChanged);
      case "integer":
      case "char":
      case "closure":
      case "builtin":
      case "ref":
      case "skolem":
        return false;
      default:
        return unreachable(value);
    }
  };
  const changed: { id: number; name: string; unknownAs: string | null }[] = [];
  for (const [id, cell] of store.cells) {
    const binding = cell.binding;
    if (binding === null) continue;
    // A cell bound before this step to a leaf (an integer, a closure, …) can't change.
    if (binding.kind !== "variable" && binding.kind !== "tuple" && !boundNow.has(id)) continue;
    const reach = cellReach(id);
    if (!reach.changed) continue;
    const unknownAs =
      reach.unknown === null ? null : (store.cells.get(reach.unknown)?.name ?? null);
    changed.push({ id, name: cell.name, unknownAs });
  }
  return changed;
}

function newlyBound(
  store: Store,
  unboundBefore: ReadonlySet<number> | undefined,
): StepEvent["bound"] {
  if (unboundBefore === undefined) return [];
  return [...unboundBefore].flatMap((id) => {
    const cell = store.cells.get(id);
    return cell && cell.binding !== null ? [{ id, name: cell.name }] : [];
  });
}
