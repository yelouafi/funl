/// <reference lib="webworker" />

import { runProgram } from "./runProgram.ts";
import type { RunOptions, RunOutcome } from "./runProgram.ts";

declare const self: DedicatedWorkerGlobalScope;

export interface RunRequest {
  readonly requestId: number;
  readonly source: string;
  readonly options: RunOptions;
}
export interface RunResponse {
  readonly requestId: number;
  readonly outcome: RunOutcome;
}

self.onmessage = (event: MessageEvent<RunRequest>) => {
  const { requestId, source, options } = event.data;
  const response: RunResponse = { requestId, outcome: runProgram(source, options) };
  self.postMessage(response);
};
