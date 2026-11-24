/*
 * The machine's state, as plain data: a search, its branches, their work and
 * the events a step records. The machine (src/machine.ts) owns and mutates
 * it; the modules that read a run (src/verify.worlds.ts) import it from here,
 * so that neither depends on the other's code.
 */
import type { Expression } from "./ast.ts";
import type {
  Blocker,
  CallChain,
  Lambda,
  OperandChain,
  RoundChain,
  Operation,
  SearchKind,
  SearchRequest,
  SkolemId,
  Variable,
  VariableId,
} from "./runtime.ts";
import type { SourceRange } from "./source.ts";
import type { Store } from "./store.ts";
import type { Kind, Question } from "./world.state.ts";
import type { Cell } from "./cells.ts";
import type { Environment, SearchRequest as Request } from "./runtime.ts";

/** An error, such as a broken check, stops a branch without being a failure. */
export type BranchStatus = "running" | "succeeded" | "failed" | "stuck" | "error" | "pruned";

/** One piece of pending work of a branch. Exported for reading only (src/verify.worlds.ts). */
export interface Task {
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
  /** The for rounds this work belongs to, innermost first; null outside any for body. */
  readonly rounds: RoundChain | null;
  /** The operand steps this work belongs to, innermost first; null outside any. */
  readonly operands: OperandChain | null;
  waiting: { readonly revision: number; readonly blocker: Blocker } | null;
  /**
   * Whether the scheduler has attempted this work, or the work it replaced
   * as the same computation (a call taken by declaration that becomes its
   * range's assume, a for's continuation). Inside a verification, one of
   * verify's own approximations counts against later steps only once
   * reached (inDoubt in src/verify.doubt.ts): before that, every step came
   * from earlier work, as a run's would. Kept by copies.
   */
  attempted: boolean;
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
  /**
   * Set on a case split of a round of a for checked per item kind: the
   * copies differ by whether a call taken by declaration returned, a case
   * of the round, in the one shared world (src/each.ts).
   */
  readonly roundCase?: true;
}

/** One alternative of a search, with all its state. Exported for reading only. */
export interface Branch {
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
  /**
   * For an abandoned world: whether a budget ran out, where more of it could
   * still decide the world, or the world did something verify does not model.
   */
  abandonedFor: AbandonCause | null;
  /**
   * For a discharged world: what of a callee's declaration ruled it out
   * ("g's declared range"); null when its own assumptions contradict each other.
   */
  dischargedBy: string | null;
  /**
   * The variables of this branch's store that some work here has waited to
   * bind and could not, being those of the enclosing branch (the "rigid"
   * blocker). Kept after the wait ends, and by the branches forked from
   * this one: verify reads from it that its own check held a binding back
   * (WorldOutcome.bindsAcrossCheck), whatever the branch did next.
   */
  rigidWaits: readonly VariableId[];
  /**
   * Inside a verification: the branch took a step that changed something
   * while one of verify's own approximations was reached and unresolved,
   * in it or in a branch around it up to its world (rule D: inDoubt in
   * src/verify.doubt.ts), or a search it ran ended, or delivered a success
   * to a for, with such a branch in it. Kept, and by the branches forked
   * from this one: a world with such a branch in it says nothing
   * (WorldOutcome.unresolved).
   */
  tainted: boolean;
}

/** Why verify gave up on a world: one of its budgets ran out, or it does not model a step. */
export type AbandonCause = "budget" | "unmodelled";

/**
 * What a step inside a verification asks of its world: to split on a
 * question no assumption settles, or to be abandoned. The step itself changes
 * nothing; the request travels up to the world's branch, which acts on it.
 */
export type WorldRequest =
  | { readonly kind: "assume"; readonly question: Question }
  | { readonly kind: "abandon"; readonly reason: string }
  /**
   * The world cannot be: what it assumes rules out every run. With
   * `declaration`, only as far as that callee keeps what it declares.
   */
  | { readonly kind: "discharge"; readonly reason: string; readonly declaration?: string };

/** Verify mode's budgets, per verification; running out abandons the worlds still open. */
export interface VerifyLimits {
  /** Machine steps inside one verification. */
  readonly steps: number;
  /** Worlds one verification may hold, finished ones included. */
  readonly worlds: number;
  /** Assumptions on one world's path. */
  readonly assumptions: number;
  /**
   * Verify this function term only, for stepping one verification in the
   * debugger: the others are made as in an ordinary run. A world's steps do
   * not depend on which other functions are verified, only its report does.
   */
  readonly only?: Lambda;
  /**
   * Inline a recursive call instead of taking it by the function's own
   * declaration, as the reference rewriter does. Never used to verify: it
   * shows, in one guide example, why the declaration is needed (the
   * unfolding splits again at each level, until a budget ends it).
   */
  readonly unfoldRecursion?: boolean;
}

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
  /**
   * Variables whose value, read through the store, changed during this step:
   * the ones bound in it, and the ones already bound whose value reaches one of
   * those through aliases and tuple parts (after `x = 'u2`, the step `'u2 = 2`
   * changes x). `unknownAs` names the unknown it still reads as, or is null when
   * it has a value. Debugger metadata only, so Step can stop where a source
   * variable changes and skip the lowering's plumbing.
   */
  readonly changed: readonly {
    readonly id: number;
    readonly name: string;
    readonly unknownAs: string | null;
  }[];
  /** The branch's own first transition: the root's first step or an alternative starting. */
  readonly branchStart: boolean;
  /** The first transition of the body an if selected, so it can be seen pending first. */
  readonly bodyStart: boolean;
  /** The function call the executed task belongs to, like `fact(2)`; null outside calls. */
  readonly frame: string | null;
}

export interface SearchEntry {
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
   * A matched for's input items so far (MFor), one per success taken: the
   * unknowns its rounds match, which the argument must be the tuple of.
   */
  readonly inputs: Variable[];
  /** A for's rounds so far, by the numbers their work carries (Task.rounds). */
  readonly rounds: number[];
  /**
   * Whether the remaining condition alternatives run on this branch's current
   * heap. Taking a success clears it: they must first see its body's writes.
   */
  ready: boolean;
}

export interface SearchState {
  readonly kind: SearchKind;
  /** An if's condition variables, created in the root store; forks keep their ids. */
  readonly declared: ReadonlyMap<string, VariableId>;
  readonly branches: Branch[];
  steps: number;
  nextTaskId: number;
  /** Numbers the rounds of the fors run in this search (Task.rounds). */
  nextRound: number;
  /** Successes so far that had their turn with the heap, to order handoffs. */
  successes: number;
  /** A for's alternatives before this index are done: failed, or taken by the for. */
  taken: number;
  /** How many searches enclose this one; the program's own search is 0. */
  readonly depth: number;
  /** Verify mode's budgets; null in an ordinary run, where nothing is verified. */
  readonly limits: VerifyLimits | null;
  /**
   * Verify mode: the declared function terms the program's own run called
   * while something they capture was still unknown (noteEarlyCall). One set
   * for the whole machine, which owns it; null in an ordinary run.
   */
  readonly calledEarly: Set<Lambda> | null;
  /**
   * Whether the program mentions references (mentionsReferences): without
   * one, nothing waits for the heap's order, the purity gate. One value for
   * the whole machine.
   */
  readonly references: boolean;
  /**
   * For a verify search: the body of its function's `check<fx>`, the part of
   * the function the effect is checked for; null for any other search.
   */
  readonly obligation: Expression | null;
  /**
   * Inside a verification: whether this search runs the parameter's matches
   * of the function being verified, as the verify search itself does and
   * every search under it but the one of its obligation.
   */
  readonly matching: boolean;
  /**
   * For an each search (src/each.ts): the world's first skolem it made, its
   * items and what its bodies make. A question about one asks more of an
   * item than its kind, and abandons the world. Null for any other search.
   */
  readonly eachBase: SkolemId | null;
  /** For an each search: its rounds, and what a new round starts from; null for any other. */
  readonly each: EachState | null;
  /**
   * The branch whose last step made a choice in a run's sense (a fork, or
   * a call taken by declaration standing for a body that may fork), or
   * null. Read and reset by the step of an each search's task: a round's
   * choice is one of the for's own branch in a run (stepBranch).
   */
  forkedBranch: string | null;
}

/**
 * One round of an each search (src/each.ts): its item, a skolem of one
 * kind and, for an integer or a character, lying in a cell of the line.
 * A round that asks its item a comparison with a constant is split in two
 * rounds, one per side, and is then no longer run (`live` false).
 */
export interface Round {
  readonly kind: Kind;
  readonly item: SkolemId;
  /** For an integer or a character: the values the item may be. */
  readonly cell: Cell | null;
  live: boolean;
}

/** An each search's rounds, by the number its branches carry (their first choice). */
export interface EachState {
  readonly rounds: Round[];
  /**
   * How the for last ended stuck for good (eachInto): "stuck" where no run
   * gets past it, "may" where one may (an approximation of verify's own);
   * null where it has not ended so.
   */
  ended: "stuck" | "may" | null;
  /**
   * Whether, at its last ending, a round of a cell some item may lie in
   * ended with, or waits on, one of verify's own approximations (eachInto):
   * what the for's ending passes on (Branch.tainted).
   */
  taint: boolean;
  /** What a new round's branch starts from: the search's first store and its names. */
  readonly start: {
    readonly request: Extract<Request, { readonly kind: "each" }>;
    readonly store: Store;
    readonly output: Variable;
    readonly environment: Environment;
    readonly declared: ReadonlyMap<string, VariableId>;
    readonly root: Pick<Task, "source" | "frame" | "origin" | "calls" | "rounds" | "operands">;
  };
}
