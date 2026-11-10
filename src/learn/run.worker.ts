/// <reference lib="webworker" />

import { runProgram } from "./runProgram.ts";
import type { RunOutcome } from "./runProgram.ts";

declare const self: DedicatedWorkerGlobalScope;

export interface RunRequest {
  readonly requestId: number;
  readonly source: string;
}
export interface RunResponse {
  readonly requestId: number;
  readonly outcome: RunOutcome;
}

self.onmessage = (event: MessageEvent<RunRequest>) => {
  const { requestId, source } = event.data;
  const response: RunResponse = { requestId, outcome: runProgram(source) };
  self.postMessage(response);
};
