import { useEffect, useReducer, useRef, useState } from "react";
import type { StepEvent } from "../machine.ts";
import type { ExampleId } from "./catalog.ts";
import type {
  Command,
  DebuggerState,
  HistoryState,
  WorkerRequest,
  WorkerResponse,
} from "./worker/protocol.ts";

const TRACE_LIMIT = 500;

interface ViewState {
  readonly current: DebuggerState | null;
  readonly trace: readonly StepEvent[];
  /** A past state being inspected; null follows the live machine. */
  readonly history: HistoryState | null;
  readonly busy: boolean;
  readonly error: string | null;
}

type Action =
  | { readonly kind: "loading" }
  | { readonly kind: "working" }
  | { readonly kind: "live" }
  | { readonly kind: "response"; readonly response: WorkerResponse }
  | { readonly kind: "error"; readonly message: string };

const initialState: ViewState = {
  current: null,
  trace: [],
  history: null,
  busy: true,
  error: null,
};

function reducer(state: ViewState, action: Action): ViewState {
  switch (action.kind) {
    case "loading":
      return initialState;
    case "working":
      return { ...state, busy: true };
    case "live":
      return { ...state, history: null };
    case "error":
      return { ...state, busy: false, error: action.message };
    case "response": {
      const response = action.response;
      if (response.kind === "error") return { ...state, busy: false, error: response.message };
      if (response.kind === "history") {
        return { ...state, history: response.history, busy: false, error: null };
      }
      // Execution always continues the live machine, so it ends any history view.
      return {
        current: response.state,
        trace: [...state.trace, ...response.state.events].slice(-TRACE_LIMIT),
        history: null,
        busy: false,
        error: null,
      };
    }
  }
}

/**
 * Run `source`, the program shown for `exampleId`; changing either starts a
 * fresh machine. `verifying` names a declared function (`FunctionVerdict.id`) whose
 * verification the machine also runs; changing it starts a fresh machine.
 */
export function useMachine(exampleId: ExampleId, source: string, verifying: number | null = null) {
  const [view, dispatch] = useReducer(reducer, initialState);
  const [resetVersion, setResetVersion] = useState(0);
  const workerRef = useRef<Worker | null>(null);
  const pending = useRef(true);
  const requestId = useRef(0);

  useEffect(() => {
    dispatch({ kind: "loading" });
    pending.current = true;
    const worker = new Worker(new URL("./worker/machine.worker.ts", import.meta.url), {
      type: "module",
    });
    workerRef.current = worker;
    let disposed = false;
    worker.onmessage = (event: MessageEvent<WorkerResponse>) => {
      if (disposed || event.data.requestId !== requestId.current) return;
      pending.current = false;
      dispatch({ kind: "response", response: event.data });
    };
    worker.onerror = (event) => {
      if (disposed) return;
      event.preventDefault();
      pending.current = false;
      dispatch({ kind: "error", message: "The execution worker stopped. Reset to try again." });
    };
    worker.onmessageerror = () => {
      if (!disposed) {
        pending.current = false;
        dispatch({
          kind: "error",
          message: "Could not read the execution state. Reset to try again.",
        });
      }
    };
    worker.postMessage({
      kind: "reset",
      exampleId,
      source,
      verifying,
      requestId: ++requestId.current,
    } satisfies WorkerRequest);
    return () => {
      disposed = true;
      worker.terminate();
      workerRef.current = null;
    };
  }, [exampleId, source, verifying, resetVersion]);

  function post(request: Command | { readonly kind: "inspect"; readonly step: number }): void {
    const worker = workerRef.current;
    // One request at a time: a newer request would make the older response stale,
    // and dropping an execution response would lose its trace events.
    if (worker === null || pending.current) return;
    pending.current = true;
    dispatch({ kind: "working" });
    worker.postMessage({ ...request, requestId: ++requestId.current } satisfies WorkerRequest);
  }

  function send(command: Command): void {
    post(command);
  }

  /** Show the state after `step` transitions; the live step returns to live view. */
  function inspect(step: number): void {
    if (step === view.current?.snapshot.steps) dispatch({ kind: "live" });
    else post({ kind: "inspect", step });
  }

  function reset(): void {
    // Termination makes Reset effective even while a worker is executing a long operation.
    requestId.current++;
    workerRef.current?.terminate();
    workerRef.current = null;
    pending.current = true;
    dispatch({ kind: "loading" });
    setResetVersion((version) => version + 1);
  }

  const matches = (state: HistoryState | null): boolean =>
    state?.exampleId === exampleId && state.source === source && state.verifying === verifying;
  const current = matches(view.current) ? view.current : null;
  const history = matches(view.history) ? view.history : null;
  return { ...view, current, history, busy: view.busy || current === null, send, inspect, reset };
}
