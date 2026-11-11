import { checkedBody, freeVariables, unreachable, validateScope } from "./ast.ts";
import { searchesCondition } from "./runtime.ts";
import type { CheckEffect, Expression, Pattern } from "./ast.ts";
import {
  EARLIER_WORK_WAIT,
  executeOperation,
  mayChoose,
  mayUseReferences,
  reachesUnknown,
  runsBeforeFork,
} from "./evaluator.ts";
import type {
  Blocker,
  CallChain,
  Environment,
  Lambda,
  Operation,
  SearchKind,
  SearchRequest,
  Transition,
  Value,
  Variable,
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
import {
  ARGUMENT,
  ask,
  assume,
  newWorld,
  questionText,
  trustsOpenResult,
  witness,
} from "./world.ts";
import type { Kind, Question, World, WorldHolder } from "./world.ts";

/** An error, such as a broken check, stops a branch without being a failure. */
type BranchStatus = "running" | "succeeded" | "failed" | "stuck" | "error" | "pruned";

interface Task {
  readonly id: number;
  /** The step (in this search's numbering) whose transition created the task; 0 initially. */
  readonly created: number;
  readonly operation: Operation;
  readonly source: SourceRange | null;
  /** The body an if selected; its first transition pauses a step, like an alternative's start. */
  readonly opensBody: boolean;
  /** The function call this work belongs to, like `fact(2)`; null outside any call. */
  readonly frame: string | null;
  /** The fork (by step) whose alternative this work descends from; null before any fork. */
  readonly origin: number | null;
  /** Inside a verification: the calls this work runs inside, innermost first. */
  readonly calls: CallChain | null;
  waiting: { readonly revision: number; readonly blocker: Blocker } | null;
}

/** One fork on the path from the search root to a branch. */
export interface ChoiceStep {
  /** The step that forked; together with depth it identifies the tree node. */
  readonly step: number;
  /** Source of the forking choice or lookup. */
  readonly forkSource: SourceRange | null;
  readonly alternative: number;
  readonly count: number;
  /** Source-like text for the alternative this branch took. */
  readonly label: string;
  readonly source: SourceRange | null;
  /**
   * The fork (by step) whose alternative produced the forking work, as in
   * `a | (b | c)` or a generator's recursive call; null for work that was
   * already pending, such as a later expression or a for's next body.
   */
  readonly within: number | null;
  /** Set on a world's split: the copies differ by an assumption, not by a choice the program made. */
  readonly assumption?: true;
}

interface Branch {
  readonly id: string;
  /** Forks from the search root to this branch, outermost first. */
  readonly choices: readonly ChoiceStep[];
  readonly store: Store;
  readonly output: Variable;
  readonly work: Task[];
  /** Keyed by the id of the task that started the search. */
  readonly searches: Map<number, SearchEntry>;
  revision: number;
  status: BranchStatus;
  diagnostic: string | null;
  lastStep: StepEvent | null;
  lastVisibleStep: StepEvent | null;
  /** The branch has had its turn with the heap, so its heap is final. */
  settled: boolean;
  /** The search's success count when this branch's heap was last set. */
  heapAt: number;
  /** The success count this branch's success made, if it succeeded in its turn. */
  successAt: number | null;
  /**
   * Why a world of a verification was dropped, on a pruned branch of a verify
   * search: its assumptions cannot hold together (the authors' VUnsat), or
   * verify gave up on it (a budget, or something it does not model).
   */
  dropped: "discharged" | "abandoned" | null;
}

/**
 * What a step inside a verification asks of its world: to split on a
 * question no assumption settles, or to be abandoned. The step itself changes
 * nothing; the request travels up to the world's branch, which acts on it.
 */
export type WorldRequest =
  | { readonly kind: "assume"; readonly question: Question }
  | { readonly kind: "abandon"; readonly reason: string }
  /** The world cannot be: what it assumes rules out every run. */
  | { readonly kind: "discharge"; readonly reason: string };

/**
 * What the analysis proved of a function term's results, for a recursive
 * call verify does not unfold: the kinds they have on any ground argument of
 * the domain, or null when it proved nothing.
 */
export type Summaries = (lambda: Lambda) => ReadonlySet<Kind> | null;

/** Verify mode's budgets, per verification; running out abandons the worlds still open. */
export interface VerifyLimits {
  /** Machine steps inside one verification. */
  readonly steps: number;
  /** Worlds one verification may hold, finished ones included. */
  readonly worlds: number;
  /** Assumptions on one world's path. */
  readonly assumptions: number;
}

export const DEFAULT_VERIFY_LIMITS: VerifyLimits = { steps: 20_000, worlds: 64, assumptions: 32 };

export interface StepEvent {
  readonly step: number;
  readonly branchId: string;
  readonly kind:
    | "commit"
    | "progress"
    | "suspend"
    | "fork"
    | "succeeded"
    | "failed"
    | "stuck"
    | "error"
    | "search"
    /** A step that needs its world to split or be abandoned; see `world`. */
    | "assume";
  /** The request this step, or the innermost step it wraps, makes of its world. */
  readonly world?: WorldRequest;
  /** A child transition belongs to its local branch, not the enclosing branch. */
  readonly searchEvent?: StepEvent;
  readonly searchKind?: SearchKind;
  readonly operation: Operation["kind"] | null;
  readonly resumed: boolean;
  readonly message: string;
  /** Origin of the executed task; branch-wide completion/stuck events have none. */
  readonly source: SourceRange | null;
  /** Identity of the attempted task; null for branch-wide transitions. */
  readonly taskId: number | null;
  readonly internal: boolean;
  /** Variables of this branch's store that acquired a binding during this step. */
  readonly bound: readonly { readonly id: number; readonly name: string }[];
  /** The branch's own first transition: the root's first step or an alternative starting. */
  readonly branchStart: boolean;
  /** The first transition of the body an if selected, so it can be seen pending first. */
  readonly bodyStart: boolean;
  /** The function call the executed task belongs to, like `fact(2)`; null outside calls. */
  readonly frame: string | null;
}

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

interface SearchEntry {
  /** What the search runs, to tell a verification's own check from others. */
  readonly request: SearchRequest;
  readonly source: SourceRange | null;
  /** The call whose work started the search, so nested searches can say which call they serve. */
  readonly frame: string | null;
  readonly state: SearchState;
  /** The step at which the search's result replaced its task; null until then. */
  decidedAt: number | null;
  /** A for's items so far, one per success taken, in this branch's store. */
  readonly items: Variable[];
  /**
   * Whether the remaining condition alternatives run on this branch's current
   * heap. Taking a success clears it: they must first see its body's writes.
   */
  ready: boolean;
}

interface SearchState {
  readonly kind: SearchKind;
  /** An if's condition variables, created in the root store; forks keep their ids. */
  readonly declared: ReadonlyMap<string, VariableId>;
  readonly branches: Branch[];
  steps: number;
  nextTaskId: number;
  /** Successes so far that had their turn with the heap, to order handoffs. */
  successes: number;
  /** A for's alternatives before this index are done: failed, or taken by the for. */
  taken: number;
  /** How many searches enclose this one; the program's own search is 0. */
  readonly depth: number;
  /** Verify mode's budgets; null in an ordinary run, where nothing is verified. */
  readonly limits: VerifyLimits | null;
  /** Verify mode: the analysis's summaries of recursive functions, when it was run. */
  readonly summaries: Summaries | null;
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

  /**
   * With `verify`, the run also verifies each function with a declared count
   * effect where it makes one (docs/verify-machine.md); the program's own
   * steps and answers are those of an ordinary run.
   */
  constructor(
    expression: Expression,
    options: { readonly verify?: VerifyLimits; readonly summaries?: Summaries } = {},
  ) {
    validateScope(expression);
    this.state = createSearch({ kind: "all", body: expression }, undefined, new Map(), {
      frame: null,
      calls: null,
      depth: 0,
      limits: options.verify ?? null,
      summaries: options.summaries ?? null,
    });
  }

  /** Every verification the run has started, in the order the tree holds them. */
  verifications(): readonly Verification[] {
    return verificationsIn(this.state);
  }

  /** Perform one observable transition, including at most one inner transition. */
  step(): StepEvent | null {
    return stepSearch(this.state);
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
    try {
      return stepSearch(cloneSearch(this.state));
    } finally {
      if (refs && next !== undefined) refs.next = next;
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
    const status = this.state.branches.some((branch) => branch.status === "running")
      ? "limited"
      : this.state.branches.some((branch) => branch.status === "error")
        ? "error"
        : this.state.branches.some((branch) => branch.status === "stuck")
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
  readonly summaries: Summaries | null;
}

function createSearch(
  request: SearchRequest,
  outerStore: Store | undefined,
  outerEnvironment: Environment,
  { frame, calls, depth, limits, summaries }: SearchContext,
): SearchState {
  const expression = request.body;
  const declaredNames =
    request.kind === "if" || request.kind === "for" || request.kind === "verify"
      ? request.declared
      : [];
  // A verification starts a world of its own; any other search is in its branch's world.
  const world: WorldHolder | null =
    request.kind === "verify"
      ? { current: newWorld(argumentName(request.lambda.parameter)) }
      : (outerStore?.world ?? null);
  const store = createStore(outerStore?.refs, world);
  if (outerStore) captureHeap(outerStore, store);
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
  const state: SearchState = {
    kind: request.kind,
    declared,
    branches: [],
    steps: 0,
    nextTaskId: 0,
    successes: 0,
    taken: 0,
    depth,
    limits,
    summaries,
  };
  // A verification's body runs inside its own function: a call back to it is recursion.
  const root = {
    source: null,
    frame,
    origin: null,
    calls: request.kind === "verify" ? { call: { lambda: request.lambda }, outer: null } : calls,
  };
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
  });
  return state;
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

/** How a verification names its argument: the parameter `x'` of `(x: int)` is x. */
function argumentName(pattern: Pattern): string {
  return pattern.kind === "name" ? pattern.name.replace(/'$/, "") : "argument";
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
    successes: state.successes,
    taken: state.taken,
    depth: state.depth,
    limits: state.limits,
    summaries: state.summaries,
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
  return { current: branch.store.world.current };
}

function outerBindingInfo(store: Store, id: number): { readonly outerId?: number } {
  const outerId = store.outerVariables.get(id);
  return outerId === undefined ? {} : { outerId };
}

/**
 * `outerTurn` is whether the branch running this search may use the heap; a
 * search inherits it, so its work waits too while an earlier alternative of
 * the enclosing search is unfinished.
 */
function stepSearch(state: SearchState, outerTurn = true): StepEvent | null {
  const branch = nextBranch(state);
  if (branch === undefined) return null;
  const event = stepBranch(state, branch, outerTurn);
  if (branch.status === "succeeded" && branch.settled) branch.successAt = ++state.successes;
  if (branch.status === "succeeded" || branch.status === "failed" || branch.status === "error") {
    wakeNext(state, branch);
  }
  return event;
}

/**
 * Alternatives share one heap in turn, as VC's store rules thread it (Appendix
 * F): an alternative's reference operations wait until every alternative before
 * it has finished, and it then runs on the heap of the latest one that
 * succeeded. A failed alternative's writes are dropped with its branch.
 */
function earlierResolved(state: SearchState, branch: Branch): boolean {
  for (const other of state.branches) {
    if (other === branch) return true;
    if (other.status === "running" || other.status === "stuck") return false;
  }
  return true;
}

const EARLIER_ALTERNATIVE_WAIT =
  "waits for earlier alternatives to finish: a success hands its heap on to the next.";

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
 * A finished alternative may give the next unfinished one its turn, so work
 * there waiting on the heap tries again, including in a stuck branch.
 */
function wakeNext(state: SearchState, finished: Branch): void {
  const later = state.branches.slice(state.branches.indexOf(finished) + 1);
  const next = later.find((branch) => branch.status === "running" || branch.status === "stuck");
  if (next) wakeForHeap(next);
}

/** Retry work held back for the heap, here and in the searches this branch runs. */
function wakeForHeap(branch: Branch): boolean {
  let woke = branch.work.some((task) => task.waiting?.blocker.reason === "effect-order");
  for (const search of branch.searches.values()) {
    for (const child of search.state.branches) {
      if ((child.status === "running" || child.status === "stuck") && wakeForHeap(child)) {
        woke = true;
      }
    }
  }
  if (woke) {
    branch.revision++;
    if (branch.status === "stuck") {
      branch.status = "running";
      branch.diagnostic = null;
    }
  }
  return woke;
}

function stepBranch(state: SearchState, branch: Branch, outerTurn: boolean): StepEvent {
  const branchIndex = state.branches.indexOf(branch);
  // Two orders hold reference operations back: earlier alternatives of this
  // search (ownTurn), and earlier work in this branch (effectAllowed below).
  // Worlds are separate hypothetical calls, not alternatives in turn: none
  // waits for another, and none hands its heap on.
  const ownTurn = outerTurn && (state.kind === "verify" || earlierResolved(state, branch));
  if (ownTurn && !branch.settled) takeTurn(state, branch);

  if (branch.work.length === 0) {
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
  const passWaiting = (operation: Operation): void => {
    choiceAllowed = choiceAllowed && !mayChoose(branch.store, operation);
    effectAllowed = effectAllowed && !mayUseReferences(branch.store, operation);
  };
  for (const [index, current] of branch.work.entries()) {
    const previousWait = current.waiting;
    if (!needsAttempt(current, branch.revision)) {
      passWaiting(current.operation);
      continue;
    }

    const internal = isBookkeeping(branch.store, current.operation);
    const entry = branch.searches.get(current.id);
    let committed = false;
    let selectsBody = false;
    let decidedSearch: { decidedAt: number | null } | undefined;
    const firstNewCell = branch.store.nextId;
    let transition = executeOperation(branch.store, current.operation, {
      choiceAllowed,
      effectAllowed: effectAllowed && ownTurn,
      effectWait: effectAllowed ? EARLIER_ALTERNATIVE_WAIT : EARLIER_WORK_WAIT,
      verify: state.limits !== null,
      ...(branch.store.world === null
        ? {}
        : {
            inside: {
              calls: current.calls,
              summaries: state.summaries,
              domainPending: domainPending(branch, index, current.operation),
            },
          }),
    });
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
            summaries: state.summaries,
          }),
          items: [],
          ready: true,
        });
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
      const event = brokenBranch(search) === undefined ? stepSearch(search, ownTurn) : null;
      if (event) {
        current.waiting = null;
        branch.revision++;
        return requestOfWorld(state, branch, event.world, {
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
      // Successes a for has taken have already committed their writes.
      const carriesWrites = search.branches
        .slice(search.taken)
        .some(
          (inner) =>
            inner.status !== "failed" && inner.status !== "pruned" && inner.store.written.size > 0,
        );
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
      } else if (!ownTurn && carriesWrites) {
        // Its result could replace this branch's heap, which an earlier
        // alternative may still hand on, so it waits like any write.
        transition = {
          kind: "blocked",
          blocker: {
            reason: "effect-order",
            message: `${request.kind} ${EARLIER_ALTERNATIVE_WAIT}`,
            variables: [],
          },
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
            });
            break;
          case "one":
            transition = commitInto(search, branch.store, destination);
            break;
          case "all":
            transition = collectInto(search, branch.store, destination);
            break;
          case "check":
            transition = checkInto(search, branch.store, request, destination);
            break;
          case "verify":
            transition = verifiedInto(search);
            break;
          case "assume":
            transition = assumedInto(search, branch.store, request, destination);
            break;
          default:
            unreachable(request);
        }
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
            : { kind: "discharge", reason: transition.message };
      return requestOfWorld(state, branch, request, {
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
      passWaiting(current.operation);
      continue;
    }

    if (transition.kind === "failure") {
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
      const doomed = failureAhead(branch, index);
      if (doomed) {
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
        };
      });
      state.branches.splice(branchIndex, 1, ...children);
      return event;
    }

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
        // A for's continuation is the same for, still running its search.
        return operation.kind === "for-next" ? { ...task, id: current.id } : task;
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

  // A verification is hypothetical, and holds nothing of the program back:
  // one that cannot end, a world of it waiting on what the program never
  // supplies, leaves its branch as an ordinary run would.
  if (branch.work.every((task) => task.operation.kind === "verify")) {
    branch.status = "succeeded";
    return recordEvent(state, branch, {
      kind: "succeeded",
      operation: null,
      resumed: false,
      message: `Branch succeeds with ${formatValue(branch.store, branch.output)}.`,
    });
  }
  branch.status = "stuck";
  branch.diagnostic = "No runnable work remains; required computations are still blocked.";
  return recordEvent(state, branch, {
    kind: "stuck",
    operation: null,
    resumed: false,
    message: branch.diagnostic,
  });
}

/**
 * Record a step that may ask something of its world. The request rides on
 * the event through the searches around the step; the branch of a verify
 * search is the world, and acts on it.
 */
function requestOfWorld(
  state: SearchState,
  branch: Branch,
  request: WorldRequest | undefined,
  details: EventDetails,
): StepEvent {
  const event = recordEvent(state, branch, request ? { ...details, world: request } : details);
  if (request !== undefined && state.kind === "verify") actOnRequest(state, branch, event, request);
  return event;
}

/** Whether work of a call's parameter matches is still pending before its `opaque` rest. */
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
  return `No assumption settles whether ${questionText(world.current, request.question, true)}: the verification splits on it.`;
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
    abandon(branch, request.reason);
    return;
  }
  if (request.kind === "discharge") {
    pruneBranch(branch, `Discharged: ${request.reason}`);
    branch.dropped = "discharged";
    return;
  }
  const world = holder.current;
  if (world.assumed.length >= limits.assumptions) {
    abandon(branch, `Budget: more than ${limits.assumptions} assumptions on one path.`);
    return;
  }
  if (state.branches.length >= limits.worlds) {
    abandon(branch, `Budget: more than ${limits.worlds} worlds in one verification.`);
    return;
  }
  const { question } = request;
  const children = [true, false].map((answer, position): Branch => {
    const label = questionText(world, question, answer);
    const assumed = assume(world, question, answer);
    const next: WorldHolder = { current: assumed === "unsat" ? world : assumed };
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
    };
    if (assumed === "unsat") {
      // The authors' VUnsat: no argument takes this copy. Asking first leaves
      // this to what only assuming finds: the solver draws less from
      // disequalities when asked (`x ≠ y`, `y ≠ z` over 0..1 leave `x < z`
      // open) than when the comparison is added and its bounds sharpen them.
      pruneBranch(child, `Discharged: ${label} contradicts the assumptions.`);
      child.dropped = "discharged";
    } else if (ask(assumed, question) === "unknown") {
      // The solver kept nothing of the assumption (it holds a bounded number
      // of skolems), so the copy would ask again without end.
      abandon(child, `The solver cannot hold the assumption ${label}.`);
    }
    return child;
  });
  state.branches.splice(state.branches.indexOf(branch), 1, ...children);
}

/** Give up on a world: its verification's verdict is unknown, whatever the others find. */
function abandon(branch: Branch, reason: string): void {
  pruneBranch(branch, reason);
  branch.dropped = "abandoned";
}

/** Past its step budget a verification abandons the worlds it has not finished. */
function enforceLimits(search: SearchState): void {
  if (search.limits === null || search.steps < search.limits.steps) return;
  for (const world of search.branches) {
    if (world.status !== "running" && world.status !== "stuck") continue;
    abandon(world, `Budget: more than ${search.limits.steps} steps in one verification.`);
  }
}

/**
 * A verification ends when no world can run. It gives the program nothing:
 * what its worlds found is read from them (Machine.verifications). A stuck
 * world may only be waiting for a definition later in the program, so the
 * verification waits with it.
 */
function verifiedInto(state: SearchState): Extract<Transition, { kind: "progress" | "blocked" }> {
  if (state.branches.some((branch) => branch.status === "stuck")) {
    return {
      kind: "blocked",
      blocker: {
        reason: "search",
        variables: [],
        message: "verify waits: one of its worlds is blocked.",
      },
    };
  }
  const worlds = state.branches.filter((branch) => branch.dropped !== "discharged").length;
  return {
    kind: "progress",
    message: `Verification ends: ${worlds} ${worlds === 1 ? "world" : "worlds"}.`,
    operations: [],
  };
}

/** Whether a stuck branch waits on something no binding can supply, here or in a search it runs. */
function waitsForever(branch: Branch): boolean {
  return waitingWork(branch).some((work) => work.reason === "unsupported");
}

/**
 * A declared range, run on the unknown result of a call taken by
 * declaration. The call returned, so its body's own match of the result
 * against the range succeeded: the result is one the range accepts, and what
 * the range's checks ask of it holds here. Where the range has no result for
 * this world's result (it fails, or is stuck for good, as `n >= 0` on a
 * result that is not an integer), no finished run of the callee returned it,
 * and the world is discharged. A range with several results, or one that
 * still waits, is not modelled.
 */
function assumedInto(
  state: SearchState,
  store: Store,
  request: Extract<SearchRequest, { kind: "assume" }>,
  destination: Value,
): Extract<Transition, { kind: "progress" | "blocked" | "discharge" | "unmodelled" }> {
  // A range is written as a type, and its match is that type applied to the result.
  const { body } = request;
  const range = codeSnippet(body.kind === "apply" && body.typeCheck === true ? body.callee : body);
  const stuck = state.branches.filter((branch) => branch.status === "stuck");
  if (stuck.length > 0) {
    if (stuck.every(waitsForever)) {
      return {
        kind: "discharge",
        message: `the range ${range} cannot accept this result: its check never finishes on it.`,
      };
    }
    return {
      kind: "blocked",
      blocker: {
        reason: "search",
        variables: [],
        message: "A declared range waits: an inner branch is blocked.",
      },
    };
  }
  const successes = state.branches.filter((branch) => branch.status === "succeeded");
  const [winner, ...others] = successes;
  if (winner === undefined) {
    return { kind: "discharge", message: `the range ${range} rejects this result.` };
  }
  if (others.length > 0) {
    return {
      kind: "unmodelled",
      message: `Verify does not model a declared range with several results (${range}).`,
    };
  }
  const value = answerImporter(winner.store, store).importValue(winner.output);
  return {
    kind: "progress",
    message: `The range accepts the unknown result under this world's assumptions, giving ${formatValue(winner.store, winner.output)}.`,
    operations: [{ kind: "unify", left: destination, right: value }],
  };
}

/** One world of a verification, as it stands. */
export interface WorldOutcome {
  readonly id: string;
  readonly status: BranchStatus;
  readonly dropped: Branch["dropped"];
  readonly diagnostic: string | null;
  /** The path condition, in the order assumed. */
  readonly assumptions: readonly string[];
  /** An argument the path condition allows, as source; null when none was found. */
  readonly witness: string | null;
  /** What the world assumes, for drawing more witnesses from it; null outside a verification. */
  readonly world: World | null;
  /**
   * Whether the parameter's matches made a choice on the way here, as a
   * type `(n => (n | n))` does. The effect is checked for each alternative
   * on its own, so a call's count is the sum over the worlds of its argument.
   */
  readonly forked: boolean;
  /** The function terms whose declarations the world took for granted at a call. */
  readonly relies: readonly Lambda[];
  /**
   * Whether the world took the result of an unknown function behind a
   * function type for a known value though the type allows a tuple or a
   * function, which may hold unknowns (see trustsOpenResult).
   */
  readonly trustsOpenResult: boolean;
  /**
   * The function's `check<fx>`, once the world reached it: how many results
   * its body gave, and whether it could finish counting them. Null for a
   * world that stopped in the parameter's matches, which is not a call.
   */
  readonly check: {
    readonly finished: boolean;
    readonly results: number;
    /** Where each alternative without a result failed. */
    readonly failures: readonly (SourceRange | null)[];
    /** The alternative each result came from. */
    readonly successes: readonly (SourceRange | null)[];
    /**
     * Whether a result holds an unknown (or a function capturing one). A
     * caller that took the call by declaration would take it as a known value.
     */
    readonly open: boolean;
  } | null;
  /** The check inside the world that broke, with its message; null when none did. */
  readonly broken: { readonly message: string; readonly source: SourceRange | null } | null;
  /**
   * Whether the parameter's matches are done, so only the check is left. A
   * world stuck with a match still waiting, as `x: nat` waits on a tuple, is
   * an argument the parameter neither takes nor rejects: not the body's doing.
   */
  readonly matched: boolean;
  /** For a stuck world: the work that waits, and why. */
  readonly waiting: readonly Waiting[];
}

/** One piece of work a stuck world waits on. */
export interface Waiting {
  readonly message: string;
  readonly source: SourceRange | null;
  readonly reason: Blocker["reason"];
  /** The work is a call taken by declaration, or its range: verify's own waiting, not a run's. */
  readonly declared: boolean;
}

/** One verification a run started: the function term, and its worlds so far. */
export interface Verification {
  readonly lambda: Lambda;
  /** Whether it ended: every world finished, was discharged or was abandoned. */
  readonly ended: boolean;
  readonly worlds: readonly WorldOutcome[];
}

/**
 * A fork copies its branch's searches, verifications included. A copy that
 * found the same as one already reported is the same verification, known by
 * the request they share, and is reported once; copies that differ, as when
 * the branches bind a capture differently, are each reported.
 */
function verificationsIn(
  state: SearchState,
  seen: Map<SearchRequest, string[]> = new Map(),
): Verification[] {
  const found: Verification[] = [];
  for (const branch of state.branches) {
    for (const entry of branch.searches.values()) {
      if (entry.request.kind !== "verify") {
        found.push(...verificationsIn(entry.state, seen));
        continue;
      }
      const { lambda } = entry.request;
      const worlds = entry.state.branches.map((world) => worldOutcome(lambda, world));
      const summary = JSON.stringify(
        worlds.map((world) => [world.id, world.status, world.assumptions, world.check?.results]),
      );
      const reported = seen.get(entry.request) ?? [];
      if (reported.includes(summary)) continue;
      seen.set(entry.request, [...reported, summary]);
      found.push({ lambda, ended: entry.decidedAt !== null, worlds });
    }
  }
  return found;
}

function worldOutcome(lambda: Lambda, world: Branch): WorldOutcome {
  const obligation = checkedBody(lambda)?.check;
  const [checkTask, check] = [...world.searches].find(
    ([, entry]) =>
      entry.request.kind === "check" &&
      obligation?.kind === "check" &&
      entry.request.body === obligation.body,
  ) ?? [undefined, undefined];
  const inner = check?.state.branches ?? [];
  const broken = firstBroken(world);
  return {
    id: world.id,
    status: world.status,
    dropped: world.dropped,
    diagnostic: world.diagnostic,
    assumptions: world.store.world?.current.assumed ?? [],
    witness: world.store.world === null ? null : witness(world.store.world.current),
    world: world.store.world?.current ?? null,
    forked: world.choices.some((choice) => choice.assumption !== true),
    relies: [...(world.store.world?.current.relies ?? [])],
    trustsOpenResult:
      world.store.world !== null &&
      world.dropped !== "discharged" &&
      trustsOpenResult(world.store.world.current),
    check:
      check === undefined
        ? null
        : {
            finished: inner.every(
              (branch) => branch.status === "succeeded" || branch.status === "failed",
            ),
            results: inner.filter((branch) => branch.status === "succeeded").length,
            failures: inner
              .filter((branch) => branch.status === "failed")
              .map((branch) => branch.lastStep?.source ?? null),
            successes: inner
              .filter((branch) => branch.status === "succeeded")
              .map((branch) => branch.choices.at(-1)?.source ?? null),
            open: inner.some(
              (branch) =>
                branch.status === "succeeded" && reachesUnknown(branch.store, branch.output),
            ),
          },
    broken:
      broken === null
        ? null
        : {
            message: broken.diagnostic ?? "A check broke.",
            source: broken.lastStep?.source ?? null,
          },
    matched: world.work.every((task) => task.id === checkTask),
    waiting: world.status === "stuck" ? waitingWork(world) : [],
  };
}

/** The innermost branch with an error under a branch: where a check broke. */
function firstBroken(branch: Branch): Branch | null {
  for (const entry of branch.searches.values()) {
    for (const inner of entry.state.branches) {
      const found = firstBroken(inner);
      if (found !== null) return found;
    }
  }
  return branch.status === "error" ? branch : null;
}

/** The work a stuck branch waits on, down through the searches that wait with it. */
function waitingWork(branch: Branch): Waiting[] {
  const found: Waiting[] = [];
  for (const task of branch.work) {
    if (task.waiting === null) continue;
    const declared =
      task.operation.kind === "opaque" ||
      task.operation.kind === "assume" ||
      (task.operation.kind === "apply" && task.operation.late === true);
    const entry = branch.searches.get(task.id);
    const inner =
      task.waiting.blocker.reason === "search" && entry !== undefined
        ? entry.state.branches
            .filter((child) => child.status === "stuck")
            .flatMap((child) => waitingWork(child))
        : [];
    if (inner.length > 0) {
      found.push(...inner.map((work) => (declared ? { ...work, declared } : work)));
    } else {
      const { message, reason } = task.waiting.blocker;
      found.push({ message, source: task.source, reason, declared });
    }
  }
  return found;
}

/**
 * Before a fork, try the later work that cannot fork, call a function or start
 * a search on a scratch copy of the store. The fork would copy that work into
 * every alternative, and alternatives only add bindings, so if it fails here
 * it fails in each of them: the branch can fail now instead of exploring them.
 * Without this, `w = append(a, b)` keeps unfolding the recursive call before
 * reaching the check that rejects a list longer than w. The copy is discarded
 * either way, so a passing check leaves the order of work exactly as it was.
 */
function failureAhead(
  branch: Branch,
  forkIndex: number,
): { readonly message: string; readonly source: SourceRange | null } | null {
  // On a world of its own too: arithmetic on skolems may name a new one.
  const store = cloneStore(
    branch.store,
    branch.store.world === null ? null : { current: branch.store.world.current },
  );
  type Item = { readonly operation: Operation; readonly source: SourceRange | null };
  // A call whose callee is still unknown is kept: later work here may reveal a type.
  const unknownCallee = (operation: Operation): boolean =>
    operation.kind === "apply" && dereference(store, operation.callee).kind === "variable";
  const ahead = (operation: Operation, source: SourceRange | null): Item[] =>
    runsBeforeFork(store, operation) || unknownCallee(operation)
      ? [
          {
            operation,
            source:
              operation.kind === "evaluate" ? (operation.expression.source ?? source) : source,
          },
        ]
      : [];
  const pending = branch.work
    .slice(forkIndex + 1)
    .flatMap((task) => ahead(task.operation, task.source));
  // Leftmost first, as the scheduler does; blocked work is retried after progress.
  let progressed = true;
  while (progressed) {
    progressed = false;
    for (const [position, item] of pending.entries()) {
      // Until its callee is known to be a type, a kept call waits like blocked work.
      if (!runsBeforeFork(store, item.operation)) continue;
      const transition = executeOperation(store, item.operation, {
        choiceAllowed: false,
        effectAllowed: false,
      });
      if (transition.kind === "failure")
        return { message: transition.message, source: item.source };
      // A question for the world is no conclusion: the work stays, like blocked work.
      if (
        transition.kind === "blocked" ||
        transition.kind === "assume" ||
        transition.kind === "unmodelled" ||
        transition.kind === "discharge"
      ) {
        continue;
      }
      const next =
        transition.kind === "progress"
          ? transition.operations.flatMap((operation) => ahead(operation, item.source))
          : [];
      pending.splice(position, 1, ...next);
      progressed = true;
      break;
    }
  }
  return null;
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
      })),
    })),
  };
}

/** one cannot pass an unresolved earlier alternative. In particular, waiting
 * must yield to the enclosing computation, not run a possibly divergent fallback. */
function nextBranch(state: SearchState): Branch | undefined {
  if (
    state.kind === "all" ||
    state.kind === "check" ||
    state.kind === "verify" ||
    state.kind === "assume"
  ) {
    return state.branches.find((branch) => branch.status === "running");
  }
  // A for looks for one success at a time, like one, and its body runs before
  // the alternatives after that success start.
  const first = firstOpen(state);
  return first?.status === "running" ? first : undefined;
}

/**
 * The inner branch whose error the search must stop with, if any. all and
 * check need every alternative, so any error breaks them; one, if and for
 * only reach an error when every alternative before it has failed.
 */
function brokenBranch(state: SearchState): Branch | undefined {
  // A world with an error is a finding of the verification; the others still run.
  if (state.kind === "verify") return undefined;
  if (state.kind === "all" || state.kind === "check" || state.kind === "assume") {
    return state.branches.find((branch) => branch.status === "error");
  }
  const first = firstOpen(state);
  return first?.status === "error" ? first : undefined;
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
  },
): Extract<Transition, { kind: "progress" | "blocked" }> {
  const state = entry.state;
  const next = firstOpen(state);
  if (next === undefined) {
    const items = entry.items;
    return {
      kind: "progress",
      message:
        items.length === 0
          ? "Condition never holds, so for gives ()."
          : `Condition has no more successes, so for gives its ${items.length === 1 ? "item" : `${items.length} items`}.`,
      operations: [{ kind: "unify", left: destination, right: { kind: "tuple", items } }],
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
  const item = freshVariable(store, `$item${entry.items.length + 1}`, frame);
  entry.items.push(item);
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
      },
      {
        kind: "for-next",
        expression: context.expression,
        environment: context.environment,
        destination,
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
    default:
      return unreachable(effect);
  }
}

/**
 * Essential Verse's check<fx>{e}: e's results are collected as all collects
 * them, and the count must suit fx. No result is a failure (allowed by
 * decides and fails); one result is the check's value, with its writes; any
 * other count is an error, as a stuck check is in the authors' rewriter.
 */
function checkInto(
  state: SearchState,
  store: Store,
  request: Extract<SearchRequest, { kind: "check" }>,
  destination: Value,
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
    return {
      kind: "error",
      message: `${checked} gave ${gave}, but its results must ${checkNeeds(request.effect)}.`,
    };
  }
  const [winner] = successes;
  if (winner === undefined) {
    return { kind: "failure", message: `${checked} has no result, so it fails.` };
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

function createTask(
  state: SearchState,
  created: number,
  operation: Operation,
  parent: Pick<Task, "source" | "frame" | "origin" | "calls">,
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
    opensBody,
    waiting: null,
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
