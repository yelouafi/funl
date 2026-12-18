#!/usr/bin/env bash
# Replay the review's original candidate pool and observations. Keep the
# original unit private even though the main examples now use a visible one.
set -euo pipefail
proofdir=${1:?expected an absolute Coq build directory}
test -f "$proofdir/Review26Checks.vo"
awk '/^```coq$/ { ++block; next } block == 2 && /^Example no_accepted/ { exit }
     block == 2 { print }' REVIEW-27.md |
  sed 's/\[unchanged; atMostOne/[Def Declared (modes unchanged) (body unchanged); atMostOne/' \
  > "$proofdir/Replay27.v"
cat sweeps/Outcomes27.v >> "$proofdir/Replay27.v"
(
  cd "$proofdir"
  coqc Replay27.v
  coqchk -bytecode-compiler yes -silent Replay27
)
