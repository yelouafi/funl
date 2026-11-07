/// <reference lib="webworker" />

import type { WorkerRequest, WorkerResponse } from "./protocol.ts";
import { DebuggerSession } from "./session.ts";

declare const self: DedicatedWorkerGlobalScope;

const session = new DebuggerSession();
self.onmessage = (event: MessageEvent<WorkerRequest>) => {
  const request = event.data;
  let response: WorkerResponse;
  try {
    response =
      request.kind === "inspect"
        ? {
            kind: "history",
            requestId: request.requestId,
            history: session.inspect(request.step),
          }
        : { kind: "state", requestId: request.requestId, state: session.execute(request) };
  } catch (error) {
    response = {
      kind: "error",
      requestId: request.requestId,
      message: error instanceof Error ? error.message : "Execution failed unexpectedly.",
    };
  }
  self.postMessage(response);
};
