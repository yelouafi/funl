import { examples, Machine } from "../src/index.ts";

for (const [name, program] of Object.entries(examples)) {
  const result = new Machine(program).run();
  console.log(`\n${name}: ${result.status}`);
  if (name === "constrainedSum") {
    for (const event of result.events) {
      if (event.kind !== "progress" || event.resumed || event.operation === "arithmetic") {
        const resumed = event.resumed ? " (resumed)" : "";
        console.log(
          `  ${event.step}. [${event.branchId}] ${event.kind}${resumed}: ${event.message}`,
        );
      }
    }
  }
  console.log(`  Results: ${result.answers.map((answer) => answer.text).join(" | ") || "none"}`);
}
