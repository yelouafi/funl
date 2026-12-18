#!/usr/bin/env bash
# From experiments/checked-core, pass the directory containing ModeChecks.vo.
set -euo pipefail
proofdir=${1:?expected the Coq build directory}
test -f "$proofdir/ModeChecks.vo"
sed -n '/^```ts$/,/^```$/p' REVIEW-24.md |
  sed '1d;$d' | proofdir="$proofdir" node --input-type=module-typescript
cp sweeps/ModeVisibility.v "$proofdir/"
cd "$proofdir"

# Compare refusals with the monitor. The accepted side of classify
# and the independent safety sweep use public, annotation-free execution.
sed -i 's/program (open bs)/monitored (open bs)/g' CmpBase.v
# Review24Checks.v in the normal build supersedes the old single cases.
sed -i '/^(\* Finding 1\./,/^(\* The conclusion of infer_sound/{ /^(\* The conclusion of infer_sound/!d; }' Probes24.v
coqc CmpBase.v
coqc CmpBodies.v
printf '%s\n' Cmp{0..7}.v Probes24.v | xargs -n 1 -P "${JOBS:-1}" coqc
coqc CmpTotal.v
coqc ModeVisibility.v
coqchk -bytecode-compiler yes -silent CmpTotal Probes24 ModeVisibility
