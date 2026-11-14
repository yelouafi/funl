import type { RunOptions, RunOutcome } from "./runProgram.ts";
import type { RunRequest, RunResponse } from "./run.worker.ts";

/**
 * One worker runs every example of the guide, one request at a time, so an
 * edited program that is slow to verify never blocks the page. A run that
 * takes longer than the watchdog allows ends the worker; the next run starts
 * a fresh one.
 */
const WATCHDOG_MS = 4_000;

interface Pending {
  readonly source: string;
  readonly options: RunOptions;
  readonly resolve: (outcome: RunOutcome) => void;
}

let worker: Worker | null = null;
let nextRequestId = 1;
let running: {
  readonly requestId: number;
  readonly pending: Pending;
  readonly timer: number;
} | null = null;
const queue: Pending[] = [];

const timedOut: RunOutcome = {
  status: "limited",
  answers: [],
  steps: 0,
  branches: [],
  diagnostics: [],
  inconclusive: [],
  verified: false,
  stuckOn: null,
  rejection: null,
};

function startNext(): void {
  if (running !== null) return;
  const pending = queue.shift();
  if (pending === undefined) return;
  worker ??= createWorker();
  const requestId = nextRequestId++;
  const timer = window.setTimeout(() => {
    worker?.terminate();
    worker = null;
    running = null;
    pending.resolve(timedOut);
    startNext();
  }, WATCHDOG_MS);
  running = { requestId, pending, timer };
  const request: RunRequest = { requestId, source: pending.source, options: pending.options };
  worker.postMessage(request);
}

function createWorker(): Worker {
  const created = new Worker(new URL("./run.worker.ts", import.meta.url), { type: "module" });
  created.onmessage = (event: MessageEvent<RunResponse>) => {
    if (running === null || event.data.requestId !== running.requestId) return;
    window.clearTimeout(running.timer);
    const { pending } = running;
    running = null;
    pending.resolve(event.data.outcome);
    startNext();
  };
  return created;
}

export function run(source: string, options: RunOptions = {}): Promise<RunOutcome> {
  return new Promise((resolve) => {
    queue.push({ source, options, resolve });
    startNext();
  });
}
